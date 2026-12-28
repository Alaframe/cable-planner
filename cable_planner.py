#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
Программа для прорисовки схем прокладки кабеля и ЩР
на планах площадок.

Возможности:
- Загрузка картинки (все форматы) и PDF, удаление фона
- Поворот изображения на 90°
- Масштаб по двум точкам + зум колёсиком
- Сетка в метрах
- Цветные плашки выбора типа кабеля/ЩР (iOS-стиль)
- Кабели, ЩР, «штаны» (треугольник), кабельный канал, точка питания
- Номера щитов, легенда, подсчёт (линии обрываются на ЩР)
- Отмена Ctrl+Z
- Экспорт PNG/PDF, сохранение проекта
"""

import sys
import json
import math
import base64
from pathlib import Path
from collections import defaultdict

from PySide6.QtWidgets import (
    QApplication, QMainWindow, QGraphicsView, QGraphicsScene,
    QGraphicsPixmapItem, QGraphicsLineItem, QGraphicsRectItem,
    QGraphicsEllipseItem, QGraphicsTextItem, QGraphicsItemGroup,
    QGraphicsPathItem, QGraphicsPolygonItem, QToolBar, QFileDialog,
    QMessageBox, QInputDialog, QLabel, QDoubleSpinBox, QDockWidget,
    QListWidget, QListWidgetItem, QVBoxLayout, QWidget, QHBoxLayout,
    QPushButton, QStatusBar, QButtonGroup, QFrame, QSizePolicy,
    QScrollArea, QMenu, QDialog, QDialogButtonBox, QSpinBox,
    QCheckBox, QFormLayout, QLineEdit, QComboBox
)
from PySide6.QtGui import (
    QPixmap, QPen, QBrush, QColor, QPainter, QFont, QImage, QPageSize,
    QPageLayout, QAction, QActionGroup, QPainterPath, QPolygonF, QKeySequence,
    QTransform, QUndoStack, QUndoCommand
)
from PySide6.QtCore import (
    Qt, QPointF, QRectF, QLineF, Signal, QSize, QMarginsF,
    QByteArray, QBuffer, QIODevice, QTimer
)
from PySide6.QtPrintSupport import QPrinter

try:
    import pymupdf as fitz
    HAS_PYMUPDF = True
except ImportError:
    try:
        import fitz
        HAS_PYMUPDF = True
    except ImportError:
        HAS_PYMUPDF = False

# Версия приложения (отображается в заголовке окна)
APP_VERSION = "1.6.1"  # Dark Pro + текст

# Порог «концы рядом» (px) для объединения сегментов кабеля
# Концы линий ближе этого порога (px) — одна линия; 5–7 px уже разные
JOIN_EPS = 6.0

# Автосохранение, мс (5 мин)
AUTOSAVE_INTERVAL_MS = 5 * 60 * 1000

PANEL_SIZE = 16
ENDCAP_SIZE = 16


def round_meters(m: float) -> int:
    """Округление метража до 5 м (38 → 40, 12 → 10)."""
    if m <= 0:
        return 0
    return max(5, int(round(m / 5.0) * 5))


CABLE_TYPES = {
    "125A":   {"name": "125А",     "full": "Кабель 125А",      "color": QColor(255, 220, 0), "pen_width": 4,   "key": "1"},
    "63A":    {"name": "63А",      "full": "Кабель 63А",       "color": QColor(255, 140, 0), "pen_width": 3.5, "key": "2"},
    "32A":    {"name": "32А",      "full": "Кабель 32А",       "color": QColor(0, 180, 0),   "pen_width": 3,   "key": "3"},
    "16A":    {"name": "16А-3ф",   "full": "Кабель 16А-3ф",    "color": QColor(0, 100, 255), "pen_width": 2.5, "key": "4"},
    "1ph32A": {"name": "1Ф32А",    "full": "Кабель 1Ф32А",     "color": QColor(148, 0, 211), "pen_width": 2.5, "key": "5"},
    "schuko": {"name": "Шуко",     "full": "Шуко",             "color": QColor(40, 40, 40),  "pen_width": 2,   "key": "6"},
    "channel": {"name": "КК",      "full": "Кабельный канал",  "color": QColor(255, 220, 0), "pen_width": 8,   "key": ""},
}

# Порядок типов в списке и в итоге
TYPE_ORDER = ["125A", "63A", "32A", "16A", "1ph32A", "schuko"]

# Клавиши 1–6 → тип
KEY_TO_TYPE = {v["key"]: k for k, v in CABLE_TYPES.items() if v.get("key")}


# ==================== Undo ====================

class AddItemCommand(QUndoCommand):
    def __init__(self, scene, item, description="Добавить"):
        super().__init__(description)
        self.scene = scene
        self.item = item

    def redo(self):
        if self.item.scene() is None:
            self.scene.addItem(self.item)

    def undo(self):
        if self.item.scene() is not None:
            self.scene.removeItem(self.item)


class RemoveItemsCommand(QUndoCommand):
    def __init__(self, scene, items, description="Удалить"):
        super().__init__(description)
        self.scene = scene
        self.items = list(items)

    def redo(self):
        for it in self.items:
            if isinstance(it, LegendItem):
                self.scene.legend_item = None
            if it.scene() is not None:
                self.scene.removeItem(it)

    def undo(self):
        for it in self.items:
            if it.scene() is None:
                self.scene.addItem(it)
                if isinstance(it, LegendItem):
                    self.scene.legend_item = it


# ==================== Элементы ====================

class CableLine(QGraphicsLineItem):
    def __init__(self, p1, p2, cable_type="32A", scale_px_per_m=1.0,
                 number=0, run_meters=0, show_label=False, parent=None):
        super().__init__(QLineF(p1, p2), parent)
        self.cable_type = cable_type
        self.scale_px_per_m = scale_px_per_m
        self.number = number or 0
        self.run_meters = run_meters or 0  # длина всей линии (прогона)
        self.show_label = show_label
        self.label_item = None
        self.setFlags(
            QGraphicsLineItem.GraphicsItemFlag.ItemIsSelectable |
            QGraphicsLineItem.GraphicsItemFlag.ItemIsMovable |
            QGraphicsLineItem.GraphicsItemFlag.ItemSendsGeometryChanges
        )
        self.update_style()
        self.setZValue(10)
        self._create_label()

    def _create_label(self):
        if self.label_item:
            try:
                if self.label_item.scene():
                    self.scene().removeItem(self.label_item)
            except RuntimeError:
                pass
            self.label_item = None
        if not self.show_label:
            return
        # на схеме длину шуко не пишем
        if self.cable_type == "schuko":
            return
        meters = round_meters(self.run_meters)
        if meters <= 0:
            return
        text = f"{meters}м"
        self.label_item = QGraphicsTextItem(text, self)
        font = QFont("Times New Roman", 9, QFont.Weight.Bold)
        self.label_item.setFont(font)
        self.label_item.setDefaultTextColor(QColor(0, 0, 0))
        self.label_item.setZValue(25)
        self.label_item.setHtml(
            f'<div style="background:rgba(255,255,255,220); padding:1px 3px;">'
            f'<b>{text}</b></div>'
        )
        self._position_label()

    def _position_label(self):
        if not self.label_item:
            return
        line = self.line()
        mx = (line.x1() + line.x2()) / 2
        my = (line.y1() + line.y2()) / 2
        br = self.label_item.boundingRect()
        self.label_item.setPos(mx - br.width() / 2, my - br.height() / 2)

    def set_run_info(self, number: int, run_meters: float, show_label: bool):
        self.number = int(number) if number else 0
        self.run_meters = run_meters or 0
        self.show_label = show_label
        self._create_label()

    def set_cable_type(self, cable_type: str):
        self.cable_type = cable_type
        self.update_style()

    def update_style(self):
        info = CABLE_TYPES.get(self.cable_type, CABLE_TYPES["32A"])
        pen = QPen(info["color"], info["pen_width"])
        pen.setCapStyle(Qt.PenCapStyle.RoundCap)
        pen.setJoinStyle(Qt.PenJoinStyle.RoundJoin)
        self.setPen(pen)

    def length_meters(self):
        line = self.line()
        px_len = math.hypot(line.dx(), line.dy())
        scale = self.scale_px_per_m
        # актуальный масштаб со сцены, если элемент уже добавлен
        try:
            sc = self.scene()
            if sc is not None and getattr(sc, "scale_px_per_m", 0) > 0:
                scale = sc.scale_px_per_m
                self.scale_px_per_m = scale
        except RuntimeError:
            pass
        if scale and scale > 0:
            return px_len / scale
        return 0.0

    def endpoints(self):
        line = self.line()
        pos = self.pos()
        return (QPointF(line.x1() + pos.x(), line.y1() + pos.y()),
                QPointF(line.x2() + pos.x(), line.y2() + pos.y()))

    def itemChange(self, change, value):
        if change == QGraphicsLineItem.GraphicsItemChange.ItemPositionHasChanged:
            self._position_label()
        return super().itemChange(change, value)

    def setLine(self, *args):
        super().setLine(*args)
        self._position_label()

    def to_dict(self):
        line = self.line()
        pos = self.pos()
        return {
            "type": "cable",
            "cable_type": self.cable_type,
            "number": self.number,
            "run_meters": self.run_meters,
            "show_label": self.show_label,
            "x1": line.x1() + pos.x(),
            "y1": line.y1() + pos.y(),
            "x2": line.x2() + pos.x(),
            "y2": line.y2() + pos.y(),
        }

    @classmethod
    def from_dict(cls, data, scale_px_per_m):
        p1 = QPointF(data["x1"], data["y1"])
        p2 = QPointF(data["x2"], data["y2"])
        return cls(
            p1, p2, data.get("cable_type", "32A"), scale_px_per_m,
            data.get("number", 0), data.get("run_meters", 0),
            data.get("show_label", False)
        )


class PanelRect(QGraphicsRectItem):
    """ЩР — квадрат. Проходной: заливка + буква «П»."""
    def __init__(self, rect, panel_type="32A", is_channel=False,
                 number="", is_pass_through=False, parent=None):
        super().__init__(rect, parent)
        self.panel_type = panel_type
        self.is_channel = is_channel
        self.number = number or ""
        self.is_pass_through = bool(is_pass_through)
        self.label_item = None
        self.setFlags(
            QGraphicsRectItem.GraphicsItemFlag.ItemIsSelectable |
            QGraphicsRectItem.GraphicsItemFlag.ItemIsMovable |
            QGraphicsRectItem.GraphicsItemFlag.ItemSendsGeometryChanges
        )
        self.update_style()
        self.setZValue(15)
        self._create_label()

    def _create_label(self):
        if self.is_channel:
            return
        if self.label_item:
            try:
                if self.label_item.scene():
                    self.scene().removeItem(self.label_item)
            except RuntimeError:
                pass
            self.label_item = None
        if self.is_pass_through:
            text = "П"
        else:
            text = self.number
        self.label_item = QGraphicsTextItem(text, self)
        font = QFont("Arial", 9, QFont.Weight.Bold)
        self.label_item.setFont(font)
        self.label_item.setDefaultTextColor(QColor(0, 0, 0))
        self.label_item.setZValue(20)
        self._position_label()

    def _position_label(self):
        if not self.label_item:
            return
        r = self.rect()
        br = self.label_item.boundingRect()
        self.label_item.setPos(
            r.x() + (r.width() - br.width()) / 2,
            r.y() + (r.height() - br.height()) / 2
        )

    def set_number(self, number: str):
        self.number = str(number) if number else ""
        if self.is_pass_through:
            return
        if self.label_item:
            self.label_item.setPlainText(self.number)
            self._position_label()
        else:
            self._create_label()

    def set_pass_through(self, value: bool):
        self.is_pass_through = bool(value)
        self.update_style()
        self._create_label()

    def set_panel_type(self, panel_type: str):
        self.panel_type = panel_type
        self.update_style()

    def update_style(self):
        if self.is_channel:
            info = CABLE_TYPES["channel"]
            color = info["color"]
            pen = QPen(QColor(color.red(), color.green(), color.blue(), 160), 2)
            brush = QBrush(QColor(color.red(), color.green(), color.blue(), 55))
        else:
            info = CABLE_TYPES.get(self.panel_type, CABLE_TYPES["32A"])
            color = info["color"]
            pen = QPen(color.darker(130), 1.5)
            if self.is_pass_through:
                # проходной — сплошная заливка
                brush = QBrush(QColor(color.red(), color.green(), color.blue(), 255))
            else:
                brush = QBrush(QColor(color.red(), color.green(), color.blue(), 160))
        self.setPen(pen)
        self.setBrush(brush)

    def itemChange(self, change, value):
        if change == QGraphicsRectItem.GraphicsItemChange.ItemPositionHasChanged:
            self._position_label()
        return super().itemChange(change, value)

    def center_point(self):
        r = self.rect()
        pos = self.pos()
        return QPointF(r.center().x() + pos.x(), r.center().y() + pos.y())

    def to_dict(self):
        r = self.rect()
        pos = self.pos()
        return {
            "type": "channel" if self.is_channel else "panel",
            "panel_type": self.panel_type,
            "number": self.number,
            "is_pass_through": self.is_pass_through,
            "x": r.x() + pos.x(),
            "y": r.y() + pos.y(),
            "w": r.width(),
            "h": r.height(),
        }

    @classmethod
    def from_dict(cls, data, scale_px_per_m=1.0):
        rect = QRectF(data["x"], data["y"], data["w"], data["h"])
        is_channel = data.get("type") == "channel"
        return cls(rect, data.get("panel_type", "32A"), is_channel,
                   data.get("number", ""), data.get("is_pass_through", False))


class PantsItem(QGraphicsPolygonItem):
    """«Штаны» — треугольник тех же цветов, что и ЩР"""
    def __init__(self, center: QPointF, panel_type="32A", size=24, parent=None):
        # равносторонний треугольник вершиной вверх
        h = size * 0.866
        pts = [
            QPointF(0, -h * 0.6),
            QPointF(-size / 2, h * 0.4),
            QPointF(size / 2, h * 0.4),
        ]
        super().__init__(QPolygonF(pts), parent)
        self.panel_type = panel_type
        self.size = size
        self.setPos(center)
        self.setFlags(
            QGraphicsPolygonItem.GraphicsItemFlag.ItemIsSelectable |
            QGraphicsPolygonItem.GraphicsItemFlag.ItemIsMovable |
            QGraphicsPolygonItem.GraphicsItemFlag.ItemSendsGeometryChanges
        )
        self.update_style()
        self.setZValue(15)

    def update_style(self):
        info = CABLE_TYPES.get(self.panel_type, CABLE_TYPES["32A"])
        color = info["color"]
        pen = QPen(color.darker(130), 1.5)
        brush = QBrush(QColor(color.red(), color.green(), color.blue(), 180))
        self.setPen(pen)
        self.setBrush(brush)

    def center_point(self):
        return self.pos()

    def to_dict(self):
        return {
            "type": "pants",
            "panel_type": self.panel_type,
            "x": self.pos().x(),
            "y": self.pos().y(),
            "size": self.size,
        }

    @classmethod
    def from_dict(cls, data):
        return cls(QPointF(data["x"], data["y"]),
                   data.get("panel_type", "32A"),
                   data.get("size", 24))


class EndCap(QGraphicsEllipseItem):
    """Полый круг — фишка на конце кабеля (если нет щита)."""
    def __init__(self, center: QPointF, size=ENDCAP_SIZE, cable_type="32A", parent=None):
        super().__init__(-size / 2, -size / 2, size, size, parent)
        self.cable_type = cable_type
        self.size = size
        self.setPos(center)
        self.setFlags(
            QGraphicsEllipseItem.GraphicsItemFlag.ItemIsSelectable |
            QGraphicsEllipseItem.GraphicsItemFlag.ItemIsMovable
        )
        self.setZValue(14)
        info = CABLE_TYPES.get(cable_type, CABLE_TYPES["32A"])
        color = info["color"]
        self.setBrush(QBrush(Qt.BrushStyle.NoBrush))
        self.setPen(QPen(color.darker(120), 2.5))

    def center_point(self):
        return self.pos()

    def to_dict(self):
        return {
            "type": "endcap",
            "cable_type": self.cable_type,
            "x": self.pos().x(),
            "y": self.pos().y(),
            "size": self.size,
        }

    @classmethod
    def from_dict(cls, data):
        return cls(
            QPointF(data["x"], data["y"]),
            data.get("size", ENDCAP_SIZE),
            data.get("cable_type", "32A"),
        )


class ChannelItem(QGraphicsRectItem):
    """КК — зебра 45°. Уличный: жёлто-чёрный; офисный: жёлто-серый."""
    STRIPE = 7

    def __init__(self, rect, kind="outdoor", parent=None):
        super().__init__(rect, parent)
        self.kind = kind if kind in ("outdoor", "office") else "outdoor"
        self.setFlags(
            QGraphicsRectItem.GraphicsItemFlag.ItemIsSelectable |
            QGraphicsRectItem.GraphicsItemFlag.ItemIsMovable |
            QGraphicsRectItem.GraphicsItemFlag.ItemSendsGeometryChanges
        )
        self.setZValue(8)
        self.setPen(QPen(QColor(60, 60, 60), 1))
        self.setBrush(QBrush(Qt.BrushStyle.NoBrush))

    def paint(self, painter, option, widget=None):
        r = self.rect()
        painter.save()
        painter.setClipRect(r)
        painter.fillRect(r, QColor(255, 220, 0))
        # полосы: уличный — чёрные, офисный — серые
        stripe_color = QColor(20, 20, 20) if self.kind == "outdoor" else QColor(140, 140, 140)
        painter.setPen(Qt.PenStyle.NoPen)
        painter.setBrush(stripe_color)
        step = self.STRIPE * 2
        x0 = int(r.left()) - int(r.height()) - step
        x1 = int(r.right()) + int(r.height()) + step
        for x in range(x0, x1, step):
            path = QPainterPath()
            path.moveTo(x, r.top())
            path.lineTo(x + self.STRIPE, r.top())
            path.lineTo(x + self.STRIPE + r.height(), r.bottom())
            path.lineTo(x + r.height(), r.bottom())
            path.closeSubpath()
            painter.drawPath(path)
        painter.setBrush(Qt.BrushStyle.NoBrush)
        painter.setPen(QPen(QColor(60, 60, 60), 1))
        painter.drawRect(r)
        painter.restore()
        if self.isSelected():
            painter.setPen(QPen(QColor(0, 120, 255), 1.5, Qt.PenStyle.DashLine))
            painter.setBrush(Qt.BrushStyle.NoBrush)
            painter.drawRect(r)

    def to_dict(self):
        r = self.rect()
        pos = self.pos()
        return {
            "type": "channel",
            "kind": self.kind,
            "x": r.x() + pos.x(),
            "y": r.y() + pos.y(),
            "w": r.width(),
            "h": r.height(),
        }

    @classmethod
    def from_dict(cls, data):
        return cls(QRectF(data["x"], data["y"], data["w"], data["h"]),
                   data.get("kind", "outdoor"))


class PowerPoint(QGraphicsItemGroup):
    """Круг с явной молнией — точка питания"""
    def __init__(self, center: QPointF, radius=12, parent=None):
        super().__init__(parent)
        self.radius = radius
        self.setFlags(
            QGraphicsItemGroup.GraphicsItemFlag.ItemIsSelectable |
            QGraphicsItemGroup.GraphicsItemFlag.ItemIsMovable
        )
        self.setZValue(18)

        circle = QGraphicsEllipseItem(-radius, -radius, radius * 2, radius * 2)
        circle.setBrush(QBrush(QColor(255, 210, 0)))
        circle.setPen(QPen(QColor(160, 80, 0), 2.5))
        self.addToGroup(circle)

        # крупная молния
        path = QPainterPath()
        s = radius * 0.75
        path.moveTo(s * 0.15, -s)
        path.lineTo(-s * 0.25, -s * 0.05)
        path.lineTo(s * 0.05, -s * 0.05)
        path.lineTo(-s * 0.15, s)
        path.lineTo(s * 0.35, s * 0.05)
        path.lineTo(s * 0.05, s * 0.05)
        path.closeSubpath()
        bolt = QGraphicsPathItem(path)
        bolt.setBrush(QBrush(QColor(20, 20, 20)))
        bolt.setPen(QPen(QColor(0, 0, 0), 1))
        self.addToGroup(bolt)

        self.setPos(center)

    def center_point(self):
        return self.pos()

    def to_dict(self):
        return {
            "type": "power",
            "x": self.pos().x(),
            "y": self.pos().y(),
            "r": self.radius,
        }

    @classmethod
    def from_dict(cls, data):
        return cls(QPointF(data["x"], data["y"]), data.get("r", 12))


class TextAnnotation(QGraphicsTextItem):
    """Произвольный текст на схеме (Times New Roman, размер, жирность)"""
    def __init__(self, text="Текст", pos=None, font_size=14, bold=False,
                 italic=False, color=None, parent=None):
        super().__init__(text, parent)
        self.font_size = font_size
        self.bold = bold
        self.italic = italic
        self.text_color = color or QColor(0, 0, 0)
        self.setFlags(
            QGraphicsTextItem.GraphicsItemFlag.ItemIsSelectable |
            QGraphicsTextItem.GraphicsItemFlag.ItemIsMovable |
            QGraphicsTextItem.GraphicsItemFlag.ItemIsFocusable
        )
        self.setZValue(40)
        self.setTextInteractionFlags(Qt.TextInteractionFlag.NoTextInteraction)
        self._apply_font()
        if pos is not None:
            self.setPos(pos)

    def _apply_font(self):
        weight = QFont.Weight.Bold if self.bold else QFont.Weight.Normal
        font = QFont("Times New Roman", self.font_size, weight)
        font.setItalic(self.italic)
        self.setFont(font)
        self.setDefaultTextColor(self.text_color)

    def apply_format(self, font_size=None, bold=None, italic=None, color=None, text=None):
        if font_size is not None:
            self.font_size = font_size
        if bold is not None:
            self.bold = bold
        if italic is not None:
            self.italic = italic
        if color is not None:
            self.text_color = color
        if text is not None:
            self.setPlainText(text)
        self._apply_font()

    def to_dict(self):
        return {
            "type": "text",
            "text": self.toPlainText(),
            "x": self.pos().x(),
            "y": self.pos().y(),
            "font_size": self.font_size,
            "bold": self.bold,
            "italic": self.italic,
            "color": self.text_color.name(),
        }

    @classmethod
    def from_dict(cls, data):
        return cls(
            data.get("text", ""),
            QPointF(data.get("x", 0), data.get("y", 0)),
            data.get("font_size", 14),
            data.get("bold", False),
            data.get("italic", False),
            QColor(data.get("color", "#000000")),
        )


class LegendItem(QGraphicsItemGroup):
    def __init__(self, present_keys=None, parent=None):
        super().__init__(parent)
        self.setFlags(
            QGraphicsItemGroup.GraphicsItemFlag.ItemIsSelectable |
            QGraphicsItemGroup.GraphicsItemFlag.ItemIsMovable
        )
        self.setZValue(50)
        self._present_keys = present_keys  # None = все
        self._build()

    def _build(self):
        for child in list(self.childItems()):
            self.removeFromGroup(child)
            if child.scene():
                child.scene().removeItem(child)
        rows = []
        for k, v in CABLE_TYPES.items():
            if self._present_keys is None or k in self._present_keys:
                rows.append((k, v))
        if self._present_keys is None or "pants" in self._present_keys:
            rows.append(("pants", {"name": "Штаны", "full": "Штаны (разветвление)", "color": QColor(0, 180, 0)}))
        if self._present_keys is None or "power" in self._present_keys:
            rows.append(("power", {"name": "Питание", "full": "Точка питания", "color": QColor(255, 210, 0)}))
        if not rows:
            rows = [("empty", {"name": "—", "full": "Нет элементов", "color": QColor(180, 180, 180)})]
        bg = QGraphicsRectItem(0, 0, 230, 28 + 20 * len(rows))
        bg.setBrush(QBrush(QColor(255, 255, 255, 235)))
        bg.setPen(QPen(QColor(80, 80, 80), 1.5))
        self.addToGroup(bg)
        title = QGraphicsTextItem("ЛЕГЕНДА")
        title.setFont(QFont("Arial", 10, QFont.Weight.Bold))
        title.setDefaultTextColor(QColor(0, 0, 0))
        title.setPos(8, 2)
        self.addToGroup(title)
        y = 26
        for key, info in rows:
            color = info["color"]
            if key == "pants":
                tri = QPolygonF([
                    QPointF(16, y),
                    QPointF(8, y + 12),
                    QPointF(24, y + 12),
                ])
                swatch = QGraphicsPolygonItem(tri)
                swatch.setBrush(QBrush(color))
                swatch.setPen(QPen(color.darker(120), 1))
                self.addToGroup(swatch)
            elif key == "channel":
                # зебра КК
                base = QGraphicsRectItem(8, y, 16, 12)
                base.setBrush(QBrush(QColor(255, 220, 0)))
                base.setPen(QPen(QColor(60, 60, 60), 1))
                self.addToGroup(base)
                for i in range(0, 16, 4):
                    stripe = QGraphicsRectItem(8 + i, y, 2, 12)
                    stripe.setBrush(QBrush(QColor(20, 20, 20)))
                    stripe.setPen(QPen(Qt.PenStyle.NoPen))
                    self.addToGroup(stripe)
            elif key == "power":
                circ = QGraphicsEllipseItem(8, y, 12, 12)
                circ.setBrush(QBrush(QColor(255, 210, 0)))
                circ.setPen(QPen(QColor(160, 80, 0), 1.5))
                self.addToGroup(circ)
                bolt = QGraphicsTextItem("⚡")
                bolt.setFont(QFont("Arial", 8, QFont.Weight.Bold))
                bolt.setDefaultTextColor(QColor(180, 60, 0))
                bolt.setPos(8, y - 2)
                self.addToGroup(bolt)
            else:
                swatch = QGraphicsRectItem(8, y, 16, 12)
                swatch.setBrush(QBrush(color))
                swatch.setPen(QPen(color.darker(120), 1))
                self.addToGroup(swatch)
            name = info.get("full") or info.get("name", key)
            label = QGraphicsTextItem(name)
            label.setFont(QFont("Arial", 8))
            label.setDefaultTextColor(QColor(0, 0, 0))
            label.setPos(30, y - 3)
            self.addToGroup(label)
            y += 20


class ScaleMarker(QGraphicsEllipseItem):
    def __init__(self, pos, parent=None):
        super().__init__(-5, -5, 10, 10, parent)
        self.setPos(pos)
        self.setBrush(QBrush(QColor(255, 0, 0, 180)))
        self.setPen(QPen(Qt.GlobalColor.red, 2))
        self.setZValue(100)


# ==================== Сцена / вид ====================

class PlannerScene(QGraphicsScene):
    def __init__(self, parent=None):
        super().__init__(parent)
        self.background_item = None
        self.scale_px_per_m = 10.0
        self.grid_step_m = 5.0
        self.show_grid = False  # вместо сетки — легенда
        self.scale_points = []
        self.legend_item = None
        # нумерация щитов отдельно по каждому типу (цвету)
        self.next_panel_numbers = {k: 1 for k in TYPE_ORDER if k != "schuko"}
        self.next_cable_number = 1
        self._bg_rotation = 0  # 0, 90, 180, 270
        self._saved_bg_pixmap = None  # для возврата фона после удаления

    def set_background(self, pixmap: QPixmap):
        if self.background_item:
            self.removeItem(self.background_item)
        self.background_item = QGraphicsPixmapItem(pixmap)
        self.background_item.setZValue(-100)
        self.addItem(self.background_item)
        self._bg_rotation = 0
        self._saved_bg_pixmap = QPixmap(pixmap)  # копия для восстановления
        self.setSceneRect(QRectF(pixmap.rect()).adjusted(-80, -80, 80, 80))

    def clear_background(self):
        if self.background_item:
            # сохраняем текущий pixmap перед удалением
            self._saved_bg_pixmap = QPixmap(self.background_item.pixmap())
            self.removeItem(self.background_item)
            self.background_item = None
            self.setSceneRect(QRectF(-200, -200, 1200, 900))

    def restore_background(self):
        if self._saved_bg_pixmap is None or self._saved_bg_pixmap.isNull():
            return False
        if self.background_item:
            self.removeItem(self.background_item)
        self.background_item = QGraphicsPixmapItem(self._saved_bg_pixmap)
        self.background_item.setZValue(-100)
        self.addItem(self.background_item)
        self.setSceneRect(QRectF(self._saved_bg_pixmap.rect()).adjusted(-80, -80, 80, 80))
        return True

    def get_next_cable_number(self):
        num = self.next_cable_number
        self.next_cable_number += 1
        return num

    def rotate_background(self, degrees=90):
        if not self.background_item:
            return False
        pix = self.background_item.pixmap()
        transform = QTransform().rotate(degrees)
        rotated = pix.transformed(transform, Qt.TransformationMode.SmoothTransformation)
        self.background_item.setPixmap(rotated)
        self._bg_rotation = (self._bg_rotation + degrees) % 360
        self.setSceneRect(QRectF(rotated.rect()).adjusted(-80, -80, 80, 80))
        return True

    def set_scale(self, px_per_m: float):
        self.scale_px_per_m = max(0.1, px_per_m)
        for item in self.items():
            if isinstance(item, CableLine):
                item.scale_px_per_m = self.scale_px_per_m

    def present_legend_keys(self):
        """Ключи типов, реально присутствующих на схеме (для легенды)."""
        keys = set()
        for item in self.items():
            if isinstance(item, CableLine):
                keys.add(item.cable_type)
            elif isinstance(item, PanelRect) and not item.is_channel:
                keys.add(item.panel_type)
            elif isinstance(item, ChannelItem):
                keys.add("channel")
            elif isinstance(item, PantsItem):
                keys.add(item.panel_type)
                keys.add("pants")
            elif isinstance(item, EndCap):
                keys.add(item.cable_type)
            elif isinstance(item, PowerPoint):
                keys.add("power")
        return keys

    def add_legend(self, pos=None):
        if self.legend_item:
            self.removeItem(self.legend_item)
        self.legend_item = LegendItem(self.present_legend_keys())
        if pos is None:
            r = self.sceneRect()
            pos = QPointF(r.right() - 220, r.top() + 20)
        self.legend_item.setPos(pos)
        self.addItem(self.legend_item)
        return self.legend_item

    def get_next_panel_number(self, panel_type="32A"):
        """Номер щита отдельно для каждого цвета. Шуко не нумеруется."""
        if panel_type == "schuko":
            return ""
        if panel_type not in self.next_panel_numbers:
            self.next_panel_numbers[panel_type] = 1
        num = self.next_panel_numbers[panel_type]
        self.next_panel_numbers[panel_type] = num + 1
        return str(num)

    def panel_centers(self):
        """Центры всех ЩР (обрывают подсчёт кабеля)"""
        pts = []
        for item in self.items():
            if isinstance(item, PanelRect) and not item.is_channel:
                pts.append(item.center_point())
        return pts

    def drawBackground(self, painter: QPainter, rect: QRectF):
        super().drawBackground(painter, rect)
        if not self.show_grid or self.scale_px_per_m <= 0:
            return
        step_px = self.grid_step_m * self.scale_px_per_m
        if step_px < 4:
            return
        painter.save()
        pen = QPen(QColor(100, 100, 100, 60))
        pen.setWidth(0)
        painter.setPen(pen)
        left = int(rect.left() / step_px) * step_px
        top = int(rect.top() / step_px) * step_px
        x = left
        while x < rect.right():
            painter.drawLine(QPointF(x, rect.top()), QPointF(x, rect.bottom()))
            x += step_px
        y = top
        while y < rect.bottom():
            painter.drawLine(QPointF(rect.left(), y), QPointF(rect.right(), y))
            y += step_px
        painter.setPen(QPen(QColor(70, 70, 70, 130)))
        painter.setFont(QFont("Arial", 8))
        x = left
        while x < rect.right():
            meters = x / self.scale_px_per_m
            if abs(meters) > 0.1:
                painter.drawText(QPointF(x + 2, rect.top() + 12), f"{meters:.0f}м")
            x += step_px * 2
        painter.restore()


class PlannerView(QGraphicsView):
    mouse_moved = Signal(QPointF)
    point_clicked = Signal(QPointF)
    item_added = Signal(object)  # для undo

    def __init__(self, scene, parent=None):
        super().__init__(scene, parent)
        self.main_window = None  # MainWindow (не parent — после шапки parent = контейнер)
        self.setRenderHint(QPainter.RenderHint.Antialiasing)
        self.setRenderHint(QPainter.RenderHint.SmoothPixmapTransform)
        self.setDragMode(QGraphicsView.DragMode.RubberBandDrag)
        self.setTransformationAnchor(QGraphicsView.ViewportAnchor.AnchorUnderMouse)
        self.setResizeAnchor(QGraphicsView.ViewportAnchor.AnchorUnderMouse)
        self.setBackgroundBrush(QBrush(QColor(18, 18, 20)))  # Dark Pro холст
        self.setContextMenuPolicy(Qt.ContextMenuPolicy.CustomContextMenu)
        self.customContextMenuRequested.connect(self._show_tool_menu)
        self.setFocusPolicy(Qt.FocusPolicy.StrongFocus)
        self.current_tool = "select"
        self.current_cable_type = "32A"
        self.drawing = False
        self.start_point = None
        self.temp_item = None
        self.scale_mode = False
        self._panning = False
        self._pan_last = None

    def mw(self):
        """Главное окно приложения (не путать с parent() = контейнер)."""
        if self.main_window is not None:
            return self.main_window
        w = self.parent()
        while w is not None:
            if hasattr(w, "refresh_cable_list"):
                self.main_window = w
                return w
            w = w.parent()
        return None

    def _show_tool_menu(self, pos):
        """ПКМ — меню всех верхних инструментов (без выбора цветов)"""
        parent = self.mw()
        menu = QMenu(self)
        menu.setStyleSheet("""
            QMenu {
                background: #2C2C2E;
                color: #F5F5F7;
                border: 1px solid #3A3A3C;
                border-radius: 10px;
                padding: 6px;
            }
            QMenu::item {
                padding: 8px 24px;
                border-radius: 6px;
                color: #F5F5F7;
            }
            QMenu::item:selected {
                background: #0A84FF;
                color: #FFFFFF;
            }
        """)
        tools = [
            ("select", "Выбор"),
            ("cable", "Кабель"),
            ("panel", "ЩР"),
            ("pants", "Штаны"),
            ("channel", "КК"),
            ("power", "Питание"),
            ("text", "Текст"),
        ]
        for key, label in tools:
            act = menu.addAction(label)
            act.setCheckable(True)
            if self.current_tool == key:
                act.setChecked(True)
            act.triggered.connect(lambda checked=False, k=key: self._menu_set_tool(k))

        menu.addSeparator()
        if parent is not None:
            if hasattr(parent, "start_scale_calibration"):
                menu.addAction("Масштаб", parent.start_scale_calibration)
            if hasattr(parent, "add_legend"):
                menu.addAction("Легенда", parent.add_legend)
            if hasattr(parent, "fit_view"):
                menu.addAction("По размеру", parent.fit_view)
            if hasattr(parent, "rotate_background"):
                menu.addAction("Поворот 90", parent.rotate_background)
            if hasattr(parent, "remove_background"):
                menu.addAction("Удалить фон", parent.remove_background)
            if hasattr(parent, "restore_background"):
                menu.addAction("Вернуть фон", parent.restore_background)
            if hasattr(parent, "_undo"):
                menu.addAction("↩ Отмена (Ctrl+Z)", parent._undo)

        menu.exec(self.mapToGlobal(pos))

    def _menu_set_tool(self, key):
        parent = self.mw()
        if parent is not None and hasattr(parent, "set_tool"):
            parent.set_tool(key)
            if hasattr(parent, "tool_actions") and key in parent.tool_actions:
                parent.tool_actions[key].setChecked(True)
        else:
            self.current_tool = key

    def statusBar_msg(self, text):
        parent = self.mw()
        if parent is not None and hasattr(parent, "statusBar"):
            parent.statusBar().showMessage(text, 3000)

    def wheelEvent(self, event):
        factor = 1.18 if event.angleDelta().y() > 0 else 1 / 1.18
        self.scale(factor, factor)

    def mousePressEvent(self, event):
        if event.button() == Qt.MouseButton.RightButton:
            return
        # Средняя кнопка — навигация (панорамирование)
        if event.button() == Qt.MouseButton.MiddleButton:
            self._panning = True
            self._pan_last = event.position().toPoint()
            self.setCursor(Qt.CursorShape.ClosedHandCursor)
            return

        if event.button() != Qt.MouseButton.LeftButton:
            super().mousePressEvent(event)
            return

        scene_pos = self.mapToScene(event.position().toPoint())
        if self.scale_mode:
            self.point_clicked.emit(scene_pos)
            return

        # Ctrl+ЛКМ — сразу режим выбора, объект можно двигать
        if event.modifiers() & Qt.KeyboardModifier.ControlModifier:
            item = self.scene().itemAt(scene_pos, self.transform())
            while item and item.parentItem():
                if isinstance(item, (CableLine, PanelRect, PantsItem, PowerPoint,
                                     TextAnnotation, LegendItem, ChannelItem, EndCap)):
                    break
                item = item.parentItem()
            if hasattr(self.mw(), "set_tool"):
                self.mw().set_tool("select")
            if hasattr(self.mw(), "tool_actions") and "select" in self.mw().tool_actions:
                self.mw().tool_actions["select"].setChecked(True)
            self.setDragMode(QGraphicsView.DragMode.RubberBandDrag)
            self.scene().clearSelection()
            if item and isinstance(item, (CableLine, PanelRect, PantsItem, PowerPoint,
                                          TextAnnotation, LegendItem, ChannelItem, EndCap)):
                item.setSelected(True)
            super().mousePressEvent(event)
            return

        if self.current_tool == "select":
            super().mousePressEvent(event)
            return

        # Кабель: можно начинать с зажатым Shift
        self.drawing = True
        self.start_point = scene_pos
        sc = self.scene()

        if self.current_tool == "cable":
            self.temp_item = CableLine(
                scene_pos, scene_pos, self.current_cable_type,
                sc.scale_px_per_m, number=0, show_label=False
            )
            sc.addItem(self.temp_item)
            self.setFocus()
        elif self.current_tool == "panel":
            el_scale = getattr(self.mw(), "element_scale", 1.0)
            base = PANEL_SIZE // 2 if self.current_cable_type == "schuko" else PANEL_SIZE
            size = base * el_scale
            rect = QRectF(scene_pos.x() - size / 2, scene_pos.y() - size / 2, size, size)
            if self.current_cable_type == "schuko":
                num = ""
                is_pass = False
            else:
                is_pass = bool(
                    getattr(self.mw(), "pass_through_cb", None)
                    and self.mw().pass_through_cb.isChecked()
                )
                num = "" if is_pass else sc.get_next_panel_number(self.current_cable_type)
            self.temp_item = PanelRect(rect, self.current_cable_type, False, num, is_pass)
            sc.addItem(self.temp_item)
            self.drawing = False
            self.item_added.emit(self.temp_item)
            self.temp_item = None
            if hasattr(self.mw(), "renumber_all_panels"):
                self.mw().renumber_all_panels()
            if hasattr(self.mw(), "refresh_cable_list"):
                self.mw().refresh_cable_list()
        elif self.current_tool == "pants":
            self.temp_item = PantsItem(scene_pos, self.current_cable_type, size=int(PANEL_SIZE * 1.05))
            sc.addItem(self.temp_item)
            self.drawing = False
            self.item_added.emit(self.temp_item)
            self.temp_item = None
            if hasattr(self.mw(), "refresh_cable_list"):
                self.mw().refresh_cable_list()
        elif self.current_tool == "channel":
            rect = QRectF(scene_pos.x(), scene_pos.y(), 2, 2)
            kind = "outdoor"
            mw = self.mw()
            if mw is not None and hasattr(mw, "kk_kind_combo"):
                kind = mw.kk_kind_combo.currentData() or "outdoor"
            self.temp_item = ChannelItem(rect, kind=kind)
            sc.addItem(self.temp_item)
        elif self.current_tool == "power":
            self.temp_item = PowerPoint(scene_pos, radius=10)
            sc.addItem(self.temp_item)
            self.drawing = False
            self.item_added.emit(self.temp_item)
            self.temp_item = None
            if hasattr(self.mw(), "refresh_cable_list"):
                self.mw().refresh_cable_list()
        elif self.current_tool == "text":
            self.drawing = False
            if hasattr(self.mw(), "place_text"):
                self.mw().place_text(scene_pos)

    def mouseMoveEvent(self, event):
        if self._panning and self._pan_last is not None:
            delta = event.position().toPoint() - self._pan_last
            self._pan_last = event.position().toPoint()
            self.horizontalScrollBar().setValue(self.horizontalScrollBar().value() - delta.x())
            self.verticalScrollBar().setValue(self.verticalScrollBar().value() - delta.y())
            return
        scene_pos = self.mapToScene(event.position().toPoint())
        self.mouse_moved.emit(scene_pos)
        if not self.drawing or self.temp_item is None:
            super().mouseMoveEvent(event)
            return
        if self.current_tool == "cable":
            line = self.temp_item.line()
            line.setP2(scene_pos)
            self.temp_item.setLine(line)
        elif self.current_tool == "channel":
            start = self.start_point
            x1 = min(start.x(), scene_pos.x())
            y1 = min(start.y(), scene_pos.y())
            x2 = max(start.x(), scene_pos.x())
            y2 = max(start.y(), scene_pos.y())
            self.temp_item.setRect(x1, y1, max(x2 - x1, 3), max(y2 - y1, 3))

    def mouseReleaseEvent(self, event):
        if event.button() == Qt.MouseButton.MiddleButton:
            self._panning = False
            self._pan_last = None
            self.unsetCursor()
            return
        if event.button() != Qt.MouseButton.LeftButton or not self.drawing:
            super().mouseReleaseEvent(event)
            return
        self.drawing = False
        if self.temp_item:
            if isinstance(self.temp_item, CableLine):
                if self.temp_item.length_meters() < 0.03:
                    self.scene().removeItem(self.temp_item)
                else:
                    self.item_added.emit(self.temp_item)
            elif isinstance(self.temp_item, ChannelItem):
                r = self.temp_item.rect()
                if r.width() < 4 and r.height() < 4:
                    self.scene().removeItem(self.temp_item)
                else:
                    self.item_added.emit(self.temp_item)
            self.temp_item = None
        self.start_point = None
        if hasattr(self.mw(), "refresh_cable_list"):
            self.mw().refresh_cable_list()

    def mouseDoubleClickEvent(self, event):
        if event.button() == Qt.MouseButton.LeftButton and self.current_tool == "select":
            scene_pos = self.mapToScene(event.position().toPoint())
            item = self.scene().itemAt(scene_pos, self.transform())
            target = None
            if isinstance(item, PanelRect) and not item.is_channel:
                target = item
            elif isinstance(item, QGraphicsTextItem) and isinstance(item.parentItem(), PanelRect):
                target = item.parentItem()
            elif isinstance(item, TextAnnotation):
                if hasattr(self.mw(), "edit_text"):
                    self.mw().edit_text(item)
                return
            if target:
                self.mw().edit_panel_number(target)
                return
        super().mouseDoubleClickEvent(event)

    def keyPressEvent(self, event):
        # Пробел во время рисования кабеля (с Shift) — поставить ЩР в конец линии
        if event.key() == Qt.Key.Key_Space and self.drawing and isinstance(self.temp_item, CableLine):
            sc = self.scene()
            line = self.temp_item.line()
            end = QPointF(line.x2(), line.y2())
            ctype = self.current_cable_type
            size = PANEL_SIZE // 2 if ctype == "schuko" else PANEL_SIZE
            rect = QRectF(end.x() - size / 2, end.y() - size / 2, size, size)
            num = "" if ctype == "schuko" else sc.get_next_panel_number(ctype)
            panel = PanelRect(rect, ctype, False, num)
            sc.addItem(panel)
            self.item_added.emit(panel)
            if self.temp_item.length_meters() >= 0.03:
                self.item_added.emit(self.temp_item)
            else:
                sc.removeItem(self.temp_item)
            self.temp_item = None
            self.drawing = False
            self.start_point = None
            if hasattr(self.mw(), "refresh_cable_list"):
                self.mw().refresh_cable_list()
            self.statusBar_msg("ЩР / Шуко поставлен (Пробел)")
            return
        # Выбор цвета клавишами 1–6
        text = event.text()
        if text in KEY_TO_TYPE:
            tkey = KEY_TO_TYPE[text]
            if hasattr(self.mw(), "_on_chip"):
                self.mw()._on_chip(tkey)
            else:
                self.current_cable_type = tkey
            return
        # Копировать / вырезать / вставить
        if event.matches(QKeySequence.StandardKey.Copy):
            if hasattr(self.mw(), "copy_selected"):
                self.mw().copy_selected()
            return
        if event.matches(QKeySequence.StandardKey.Cut):
            if hasattr(self.mw(), "cut_selected"):
                self.mw().cut_selected()
            return
        if event.matches(QKeySequence.StandardKey.Paste):
            if hasattr(self.mw(), "paste_clipboard"):
                self.mw().paste_clipboard()
            return
        if event.key() == Qt.Key.Key_Delete:
            selected = [it for it in self.scene().selectedItems()
                        if not isinstance(it, QGraphicsPixmapItem)]
            if selected and hasattr(self.mw(), "undo_stack"):
                cmd = RemoveItemsCommand(self.scene(), selected)
                self.mw().undo_stack.push(cmd)
                if hasattr(self.mw(), "renumber_all_panels"):
                    self.mw().renumber_all_panels()
                if hasattr(self.mw(), "refresh_cable_list"):
                    self.mw().refresh_cable_list()
            elif selected:
                for item in selected:
                    if isinstance(item, LegendItem):
                        self.scene().legend_item = None
                    self.scene().removeItem(item)
                if hasattr(self.mw(), "renumber_all_panels"):
                    self.mw().renumber_all_panels()
                if hasattr(self.mw(), "refresh_cable_list"):
                    self.mw().refresh_cable_list()
        elif event.key() == Qt.Key.Key_Escape:
            self.current_tool = "select"
            self.scale_mode = False
            self.setDragMode(QGraphicsView.DragMode.RubberBandDrag)
            if hasattr(self.mw(), "act_select"):
                self.mw().act_select.setChecked(True)
        elif event.key() in (Qt.Key.Key_Plus, Qt.Key.Key_Equal):
            self.scale(1.2, 1.2)
        elif event.key() == Qt.Key.Key_Minus:
            self.scale(1 / 1.2, 1 / 1.2)
        else:
            super().keyPressEvent(event)


# ==================== Плашки типов (iOS-стиль) ====================

class TypeChip(QPushButton):
    """Цветная плашка в рамке, стиль как у iPhone"""
    def __init__(self, key, info, parent=None):
        super().__init__(parent)
        self.type_key = key
        self.setText(info["name"])
        self.setCheckable(True)
        self.setMinimumHeight(34)
        self.setMinimumWidth(68)
        self.setCursor(Qt.CursorShape.PointingHandCursor)
        color = info["color"]
        brightness = (color.red() * 299 + color.green() * 587 + color.blue() * 114) / 1000
        text_color = "#000000" if brightness > 140 else "#ffffff"
        self.setStyleSheet(f"""
            QPushButton {{
                background-color: {color.name()};
                color: {text_color};
                border: 1.5px solid rgba(0,0,0,0.12);
                border-radius: 12px;
                font-weight: 600;
                font-size: 12px;
                font-family: -apple-system, "SF Pro Text", "Segoe UI", Arial, sans-serif;
                padding: 6px 12px;
                margin: 2px;
            }}
            QPushButton:checked {{
                border: 2.5px solid #0A84FF;
                background-color: {color.name()};
            }}
            QPushButton:hover {{
                border: 1.5px solid rgba(255,255,255,0.35);
            }}
            QPushButton:pressed {{
                opacity: 0.85;
            }}
        """)


# ==================== Диалог текста ====================

class TextFormatDialog(QDialog):
    """Форматирование текста как в Word: размер, жирность, курсив"""
    def __init__(self, parent=None, item=None):
        super().__init__(parent)
        self.setWindowTitle("Текст")
        self.setMinimumWidth(320)
        layout = QFormLayout(self)

        self.edit = QLineEdit()
        self.edit.setText(item.toPlainText() if item else "Текст")
        self.edit.setFont(QFont("Times New Roman", 12))
        layout.addRow("Текст:", self.edit)

        self.size_spin = QSpinBox()
        self.size_spin.setRange(6, 72)
        self.size_spin.setValue(item.font_size if item else 14)
        layout.addRow("Размер:", self.size_spin)

        self.bold_cb = QCheckBox("Жирный")
        self.bold_cb.setChecked(item.bold if item else False)
        layout.addRow("", self.bold_cb)

        self.italic_cb = QCheckBox("Курсив")
        self.italic_cb.setChecked(item.italic if item else False)
        layout.addRow("", self.italic_cb)

        hint = QLabel("Шрифт: Times New Roman")
        hint.setStyleSheet("color: #666;")
        layout.addRow(hint)

        buttons = QDialogButtonBox(
            QDialogButtonBox.StandardButton.Ok | QDialogButtonBox.StandardButton.Cancel
        )
        buttons.accepted.connect(self.accept)
        buttons.rejected.connect(self.reject)
        layout.addRow(buttons)

    def values(self):
        return {
            "text": self.edit.text() or "Текст",
            "font_size": self.size_spin.value(),
            "bold": self.bold_cb.isChecked(),
            "italic": self.italic_cb.isChecked(),
            "color": QColor(0, 0, 0),
        }


# ==================== Главное окно ====================

class MainWindow(QMainWindow):
    def __init__(self):
        super().__init__()
        self.setWindowTitle(f"Схемы кабелей и ЩР — Планировщик площадок  v{APP_VERSION}")
        self.resize(1500, 940)

        self.scene = PlannerScene()
        self.view = PlannerView(self.scene)
        self.view.main_window = self  # parent() = контейнер, не MainWindow
        self.element_scale = 1.0  # масштаб щитов/штанов/фишек (не линий)

        # центральная колонка: шапка мероприятия + холст
        central = QWidget()
        central_layout = QVBoxLayout(central)
        central_layout.setContentsMargins(0, 0, 0, 0)
        central_layout.setSpacing(0)

        # ── Шапка: название и дата ──
        header = QFrame()
        header.setStyleSheet(
            "QFrame { background: #2C2C2E; border-bottom: 1px solid #3A3A3C; }"
            "QLineEdit { border: 1px solid #3A3A3C; border-radius: 8px; padding: 6px 10px;"
            " background: #1C1C1E; color: #F5F5F7; font-size: 13px; }"
            "QLabel { color: #8E8E93; font-weight: 600; border: none; background: transparent; }"
            "QCheckBox { color: #F5F5F7; border: none; background: transparent; }"
            "QDoubleSpinBox { background: #1C1C1E; color: #F5F5F7; border: 1px solid #3A3A3C;"
            " border-radius: 8px; padding: 4px; }"
        )
        hrow = QHBoxLayout(header)
        hrow.setContentsMargins(12, 8, 12, 8)
        hrow.setSpacing(10)
        hrow.addWidget(QLabel("Мероприятие:"))
        self.event_name_edit = QLineEdit()
        self.event_name_edit.setPlaceholderText("Например: Гаражная распродажа")
        self.event_name_edit.setMinimumWidth(220)
        hrow.addWidget(self.event_name_edit, 2)
        hrow.addWidget(QLabel("Дата:"))
        self.event_date_edit = QLineEdit()
        self.event_date_edit.setPlaceholderText("2026.12.11")
        self.event_date_edit.setText(
            __import__("datetime").datetime.now().strftime("%Y.%m.%d")
        )
        self.event_date_edit.setMaximumWidth(120)
        hrow.addWidget(self.event_date_edit)
        hrow.addWidget(QLabel("Дней:"))
        self.days_spin = QDoubleSpinBox()
        self.days_spin.setRange(1, 30)
        self.days_spin.setDecimals(0)
        self.days_spin.setValue(1)
        self.days_spin.setMaximumWidth(60)
        self.days_spin.setToolTip("1 день → коэф. 1; 2 дня → 1.5; 3 → 2 …")
        hrow.addWidget(self.days_spin)
        hrow.addWidget(QLabel("Масштаб эл.:"))
        btn_scale_minus = QPushButton("−")
        btn_scale_minus.setFixedWidth(32)
        btn_scale_minus.clicked.connect(lambda: self.change_element_scale(0.9))
        hrow.addWidget(btn_scale_minus)
        self.scale_el_label = QLabel("100%")
        self.scale_el_label.setStyleSheet("color: #F5F5F7; font-weight: 600; min-width: 40px; border: none;")
        hrow.addWidget(self.scale_el_label)
        btn_scale_plus = QPushButton("+")
        btn_scale_plus.setFixedWidth(32)
        btn_scale_plus.clicked.connect(lambda: self.change_element_scale(1.1))
        hrow.addWidget(btn_scale_plus)
        self.pass_through_cb = QCheckBox("Проходной ЩР")
        self.pass_through_cb.setStyleSheet("color: #F5F5F7; border: none; background: transparent;")
        self.pass_through_cb.setToolTip("Новые щиты — проходные (заливка + «П»)")
        hrow.addWidget(self.pass_through_cb)
        central_layout.addWidget(header)
        central_layout.addWidget(self.view, 1)
        self.setCentralWidget(central)

        self.image_path = None
        self.project_path = None
        self.type_chips = {}
        self.undo_stack = QUndoStack(self)
        self._clipboard = []
        self._dirty = False

        self._apply_ios_style()
        self._create_toolbar()
        self._create_type_bar()
        self._create_docks()
        self._create_statusbar()
        self._connect_signals()

        act_undo = QAction("Отменить", self)
        act_undo.setShortcut(QKeySequence.StandardKey.Undo)
        act_undo.triggered.connect(self._undo)
        self.addAction(act_undo)
        act_redo = QAction("Повторить", self)
        act_redo.setShortcut(QKeySequence.StandardKey.Redo)
        act_redo.triggered.connect(self._redo)
        self.addAction(act_redo)

        # Пробел — глобально (чтобы работал даже без фокуса на view)
        from PySide6.QtGui import QShortcut
        self._space_shortcut = QShortcut(QKeySequence(Qt.Key.Key_Space), self)
        self._space_shortcut.setContext(Qt.ShortcutContext.ApplicationShortcut)
        self._space_shortcut.activated.connect(self._space_place_panel)

        self._autosave_timer = QTimer(self)
        self._autosave_timer.setInterval(AUTOSAVE_INTERVAL_MS)
        self._autosave_timer.timeout.connect(self._autosave)
        self._autosave_timer.start()

        self.statusBar().showMessage(
            "План → масштаб → рисуйте | 1–6 цвет | Ctrl+клик выбор | Ctrl+C/V копирование"
        )

    def closeEvent(self, event):
        if not self._dirty and self.undo_stack.count() == 0:
            event.accept()
            return
        box = QMessageBox(self)
        box.setWindowTitle("Выход")
        box.setText("Сохранить проект перед выходом?")
        box.setStyleSheet(
            "QMessageBox { background: #2C2C2E; }"
            "QLabel { color: #F5F5F7; background: transparent; }"
            "QPushButton { background: #3A3A3C; color: #F5F5F7; border: 1px solid #48484A;"
            " padding: 6px 14px; border-radius: 6px; min-width: 80px; }"
        )
        btn_yes = box.addButton("Сохранить", QMessageBox.ButtonRole.YesRole)
        btn_no = box.addButton("Не сохранять", QMessageBox.ButtonRole.NoRole)
        btn_cancel = box.addButton("Отмена", QMessageBox.ButtonRole.RejectRole)
        box.exec()
        clicked = box.clickedButton()
        if clicked is btn_cancel:
            event.ignore()
            return
        if clicked is btn_yes:
            self.save_project()
        event.accept()

    def mark_dirty(self):
        self._dirty = True

    def _autosave(self):
        if not self._dirty and self.undo_stack.count() == 0:
            return
        # автосохранение в файл проекта или во временный
        if self.project_path:
            path = self.project_path
        else:
            path = str(Path.home() / "cable_planner_autosave.cableproj")
        try:
            self._write_project(path, silent=True)
            self.statusBar().showMessage(f"Автосохранение: {path}", 4000)
        except Exception as e:
            self.statusBar().showMessage(f"Автосохранение не удалось: {e}", 5000)

    def _apply_ios_style(self):
        """Dark Pro — тёмная тема."""
        self.setStyleSheet("""
            QMainWindow {
                background-color: #1C1C1E;
                color: #F5F5F7;
            }
            QToolBar {
                background-color: #2C2C2E;
                border: none;
                border-bottom: 1px solid #3A3A3C;
                spacing: 6px;
                padding: 6px 10px;
                color: #F5F5F7;
            }
            QToolBar QToolButton {
                background-color: #3A3A3C;
                color: #F5F5F7;
                border: 1px solid #48484A;
                border-radius: 8px;
                padding: 6px 10px;
                margin: 1px;
                font-size: 12px;
                font-family: "Segoe UI", Arial, sans-serif;
            }
            QToolBar QToolButton:hover {
                background-color: #48484A;
                color: #FFFFFF;
            }
            QToolBar QToolButton:checked {
                background-color: #0A84FF;
                color: #FFFFFF;
                border-color: #0A84FF;
            }
            QStatusBar {
                background: #2C2C2E;
                border-top: 1px solid #3A3A3C;
                color: #F5F5F7;
            }
            QPushButton {
                background-color: #3A3A3C;
                color: #F5F5F7;
                border: 1px solid #48484A;
                border-radius: 8px;
                padding: 8px 14px;
                font-size: 12px;
                font-weight: 500;
            }
            QPushButton:hover {
                background-color: #48484A;
                color: #FFFFFF;
            }
            QPushButton:pressed {
                background-color: #0A84FF;
                color: #FFFFFF;
            }
            QPushButton::menu-indicator { width: 12px; }
            QLabel {
                font-family: "Segoe UI", Arial, sans-serif;
                color: #F5F5F7;
            }
            QDoubleSpinBox, QSpinBox, QComboBox, QLineEdit {
                border: 1px solid #3A3A3C;
                border-radius: 8px;
                padding: 4px 6px;
                background: #1C1C1E;
                color: #F5F5F7;
                selection-background-color: #0A84FF;
            }
            QComboBox::drop-down { border: none; width: 20px; }
            QComboBox QAbstractItemView {
                background: #2C2C2E;
                color: #F5F5F7;
                selection-background-color: #0A84FF;
                border: 1px solid #3A3A3C;
            }
            QMenu {
                background: #2C2C2E;
                color: #F5F5F7;
                border: 1px solid #3A3A3C;
                border-radius: 8px;
                padding: 4px;
            }
            QMenu::item {
                padding: 8px 24px;
                border-radius: 6px;
                color: #F5F5F7;
            }
            QMenu::item:selected {
                background: #0A84FF;
                color: #FFFFFF;
            }
            QMenu::separator {
                height: 1px;
                background: #3A3A3C;
                margin: 4px 8px;
            }
            QCheckBox {
                color: #F5F5F7;
                spacing: 6px;
            }
            QCheckBox::indicator {
                width: 16px; height: 16px;
                border: 1px solid #48484A;
                border-radius: 4px;
                background: #1C1C1E;
            }
            QCheckBox::indicator:checked {
                background: #0A84FF;
                border-color: #0A84FF;
            }
            QMessageBox {
                background: #2C2C2E;
            }
            QMessageBox QLabel {
                color: #F5F5F7;
                background: transparent;
            }
            QDialog {
                background: #2C2C2E;
                color: #F5F5F7;
            }
            QScrollBar:vertical {
                background: #1C1C1E; width: 10px; margin: 0;
            }
            QScrollBar::handle:vertical {
                background: #48484A; border-radius: 5px; min-height: 24px;
            }
            QScrollBar::add-line:vertical, QScrollBar::sub-line:vertical {
                height: 0;
            }
        """)

    def _create_toolbar(self):
        tb = QToolBar("Инструменты")
        tb.setIconSize(QSize(20, 20))
        tb.setMovable(False)
        self.addToolBar(tb)

        # ── Файл: открыть / сохранить как / фон ──
        file_btn = QPushButton("Файл")
        file_btn.setToolTip("Открыть, сохранить, фон, экспорт")
        file_menu = QMenu(file_btn)
        file_menu.addAction("Открыть план (картинка / PDF)", self.open_image)
        file_menu.addAction("Открыть проект (.cableproj)", self.load_project)
        file_menu.addSeparator()
        save_as = file_menu.addMenu("Сохранить как")
        save_as.addAction("Как проект (.cableproj)", self.save_project)
        save_as.addAction("Как картинку (PNG)", self.export_png)
        save_as.addAction("Как PDF", self.export_pdf)
        file_menu.addAction("Сохранить проект", self.save_project)
        file_menu.addSeparator()
        bg_menu = file_menu.addMenu("Фон")
        bg_menu.addAction("Загрузить", self.open_image)
        bg_menu.addAction("Повернуть 90", self.rotate_background)
        bg_menu.addAction("Масштаб (калибровка)", self.start_scale_calibration)
        bg_menu.addSeparator()
        bg_menu.addAction("Удалить", self.remove_background)
        bg_menu.addAction("Вернуть", self.restore_background)
        file_btn.setMenu(file_menu)
        tb.addWidget(file_btn)

        tb.addSeparator()
        self.tool_group = QActionGroup(self)

        tools = [
            ("select", "Выбор", "Выбор и перемещение"),
            ("cable", "Кабель", "Рисовать кабель"),
            ("panel", "ЩР", "Щит (с номером по цвету)"),
            ("pants", "Штаны", "Штаны — треугольник (разветвление)"),
            ("channel", "КК", "Кабельный канал"),
            ("power", "Питание", "Точка питания (только на схеме)"),
            ("text", "Текст", "Добавить текст (Times New Roman)"),
        ]
        self.tool_actions = {}
        for key, label, tip in tools:
            a = QAction(label, self)
            a.setCheckable(True)
            a.setToolTip(tip)
            a.triggered.connect(lambda checked, k=key: self.set_tool(k))
            self.tool_group.addAction(a)
            tb.addAction(a)
            self.tool_actions[key] = a
        self.tool_actions["select"].setChecked(True)
        self.act_select = self.tool_actions["select"]

        tb.addWidget(QLabel(" КК:"))
        self.kk_kind_combo = QComboBox()
        self.kk_kind_combo.addItem("Уличный", "outdoor")
        self.kk_kind_combo.addItem("Офисный", "office")
        self.kk_kind_combo.setCurrentIndex(0)
        self.kk_kind_combo.setToolTip("Уличный — жёлто-чёрный; офисный — жёлто-серый")
        tb.addWidget(self.kk_kind_combo)

        tb.addSeparator()
        act_scale = QAction("Масштаб", self)
        act_scale.setToolTip("Калибровка: две точки + длина в метрах")
        act_scale.triggered.connect(self.start_scale_calibration)
        tb.addAction(act_scale)

        act_legend = QAction("Легенда", self)
        act_legend.triggered.connect(self.add_legend)
        tb.addAction(act_legend)

        act_panel = QAction("Панель", self)
        act_panel.setToolTip("Показать / скрыть правый список")
        act_panel.setCheckable(True)
        act_panel.setChecked(True)
        act_panel.triggered.connect(self.toggle_dock_panel)
        self.act_panel = act_panel
        tb.addAction(act_panel)

        act_list = QAction("Список", self)
        act_list.setToolTip("Список оборудования (Excel)")
        act_list.triggered.connect(self.build_equipment_list)
        tb.addAction(act_list)

        act_smeta = QAction("Смета", self)
        act_smeta.setToolTip("Смета Excel по шаблону")
        act_smeta.triggered.connect(self.build_estimate)
        tb.addAction(act_smeta)

        act_clear = QAction("Очистить", self)
        act_clear.triggered.connect(self.clear_all)
        tb.addAction(act_clear)

        act_fit = QAction("По размеру", self)
        act_fit.triggered.connect(self.fit_view)
        tb.addAction(act_fit)

        act_zoom_in = QAction("+", self)
        act_zoom_in.setToolTip("Увеличить")
        act_zoom_in.triggered.connect(lambda: self.view.scale(1.25, 1.25))
        tb.addAction(act_zoom_in)

        act_zoom_out = QAction("-", self)
        act_zoom_out.setToolTip("Уменьшить")
        act_zoom_out.triggered.connect(lambda: self.view.scale(0.8, 0.8))
        tb.addAction(act_zoom_out)

        act_undo = QAction("Отмена", self)
        act_undo.setToolTip("Ctrl+Z")
        act_undo.triggered.connect(self._undo)
        tb.addAction(act_undo)

    def _create_type_bar(self):
        """Панель цветных плашек (Dark Pro)"""
        bar = QToolBar("Тип кабеля / ЩР")
        bar.setMovable(False)
        self.addToolBar(Qt.ToolBarArea.TopToolBarArea, bar)

        frame = QFrame()
        frame.setStyleSheet("""
            QFrame {
                background-color: #1C1C1E;
                border: 1px solid #3A3A3C;
                border-radius: 12px;
                padding: 4px 6px;
            }
        """)
        row = QHBoxLayout(frame)
        row.setContentsMargins(8, 4, 8, 4)
        row.setSpacing(6)

        lbl = QLabel("Тип (1-6)")
        lbl.setStyleSheet("border: none; color: #8E8E93; font-size: 12px; font-weight: 600; background: transparent;")
        row.addWidget(lbl)

        self.chip_group = QButtonGroup(self)
        self.chip_group.setExclusive(True)

        for key, info in CABLE_TYPES.items():
            if key == "channel":
                continue
            chip = TypeChip(key, info)
            # подпись с номером клавиши
            k = info.get("key", "")
            chip.setText(f"{k}:{info['name']}" if k else info["name"])
            chip.setToolTip(f"Клавиша {k}" if k else info["name"])
            chip.clicked.connect(lambda checked, k=key: self._on_chip(k))
            self.chip_group.addButton(chip)
            row.addWidget(chip)
            self.type_chips[key] = chip

        if "32A" in self.type_chips:
            self.type_chips["32A"].setChecked(True)
            self.view.current_cable_type = "32A"

        bar.addWidget(frame)

    def _on_chip(self, key):
        self.view.current_cable_type = key
        for k, chip in self.type_chips.items():
            chip.setChecked(k == key)
        # если есть выбранные элементы — сменить их ток/цвет
        selected = [
            it for it in self.scene.selectedItems()
            if isinstance(it, (CableLine, PanelRect, PantsItem, EndCap))
        ]
        if not selected:
            return
        for it in selected:
            if isinstance(it, CableLine):
                it.set_cable_type(key)
            elif isinstance(it, PanelRect) and not it.is_channel:
                if getattr(it, "_auto_schuko_end", False):
                    continue
                it.set_panel_type(key)
            elif isinstance(it, PantsItem):
                it.panel_type = key
                it.update_style()
            elif isinstance(it, EndCap):
                it.cable_type = key
                info = CABLE_TYPES.get(key, CABLE_TYPES["32A"])
                it.setPen(QPen(info["color"].darker(120), 2.5))
        self.renumber_all_panels()
        self.refresh_cable_list()
        self.statusBar().showMessage(f"Тип изменён на {CABLE_TYPES[key]['name']}")

    def project_basename(self) -> str:
        """Имя файла: 2026.12.11 Гаражная распродажа"""
        date = (self.event_date_edit.text() or "").strip() or "project"
        name = (self.event_name_edit.text() or "").strip() or "схема"
        # убрать недопустимые символы для имени файла
        safe = "".join(c if c.isalnum() or c in " ._-" else "_" for c in f"{date} {name}")
        return safe.strip() or "project"

    def change_element_scale(self, factor: float):
        """Масштаб щитов, штанов, фишек, точек питания (линии не трогаем)."""
        self.element_scale = max(0.4, min(2.5, self.element_scale * factor))
        self.scale_el_label.setText(f"{int(self.element_scale * 100)}%")
        for item in self.scene.items():
            if isinstance(item, PanelRect) and not item.is_channel:
                r = item.rect()
                cx, cy = r.center().x(), r.center().y()
                base = PANEL_SIZE // 2 if item.panel_type == "schuko" else PANEL_SIZE
                if getattr(item, "_auto_schuko_end", False):
                    base = PANEL_SIZE // 2
                s = base * self.element_scale
                item.setRect(cx - s / 2, cy - s / 2, s, s)
                item._position_label()
            elif isinstance(item, PantsItem):
                # пересоздать размер через scale transform
                item.setScale(self.element_scale)
            elif isinstance(item, PowerPoint):
                item.setScale(self.element_scale)
            elif isinstance(item, EndCap):
                item.setScale(self.element_scale)
        self.statusBar().showMessage(f"Масштаб элементов: {int(self.element_scale * 100)}%")

    def _space_place_panel(self):
        """Пробел: ЩР в конец рисуемого кабеля (работает глобально)."""
        view = self.view
        if not view.drawing or not isinstance(view.temp_item, CableLine):
            return
        sc = self.scene
        line = view.temp_item.line()
        end = QPointF(line.x2(), line.y2())
        ctype = view.current_cable_type
        size = (PANEL_SIZE // 2 if ctype == "schuko" else PANEL_SIZE) * self.element_scale
        rect = QRectF(end.x() - size / 2, end.y() - size / 2, size, size)
        num = "" if ctype == "schuko" else sc.get_next_panel_number(ctype)
        is_pass = self.pass_through_cb.isChecked() and ctype != "schuko"
        panel = PanelRect(rect, ctype, False, num, is_pass)
        sc.addItem(panel)
        view.item_added.emit(panel)
        if view.temp_item.length_meters() >= 0.03:
            view.item_added.emit(view.temp_item)
        else:
            sc.removeItem(view.temp_item)
        view.temp_item = None
        view.drawing = False
        view.start_point = None
        self.renumber_all_panels()
        self.refresh_cable_list()
        self.statusBar().showMessage("ЩР поставлен (Пробел)")

    def renumber_all_panels(self):
        """Отдельная нумерация по каждому типу ЩР после удалений/смен типа."""
        by_type = defaultdict(list)
        for item in self.scene.items():
            if not isinstance(item, PanelRect) or item.is_channel:
                continue
            if getattr(item, "_auto_schuko_end", False):
                continue
            if item.panel_type == "schuko":
                continue
            if item.is_pass_through:
                continue  # проходные без номера
            by_type[item.panel_type].append(item)
        for ptype, items in by_type.items():
            # сортируем по текущему номеру, затем по позиции
            def sort_key(it):
                try:
                    return (0, int(it.number))
                except (TypeError, ValueError):
                    return (1, it.center_point().x())
            items.sort(key=sort_key)
            for i, it in enumerate(items, 1):
                it.set_number(str(i))
            self.scene.next_panel_numbers[ptype] = len(items) + 1
        for ptype in TYPE_ORDER:
            if ptype == "schuko":
                continue
            if ptype not in by_type:
                self.scene.next_panel_numbers[ptype] = 1

    def _create_docks(self):
        """Правая панель: список и итог — можно свернуть/скрыть."""
        self.dock_panel = QDockWidget("Подсчёт", self)
        self.dock_panel.setObjectName("DockPodschet")
        self.dock_panel.setAllowedAreas(
            Qt.DockWidgetArea.LeftDockWidgetArea | Qt.DockWidgetArea.RightDockWidgetArea
        )
        self.dock_panel.setFeatures(
            QDockWidget.DockWidgetFeature.DockWidgetClosable |
            QDockWidget.DockWidgetFeature.DockWidgetMovable |
            QDockWidget.DockWidgetFeature.DockWidgetFloatable
        )

        widget = QWidget()
        widget.setStyleSheet(
            "QWidget { background-color: #1C1C1E; color: #F5F5F7; }"
            "QListWidget { background: #2C2C2E; border: 1px solid #3A3A3C;"
            " border-radius: 10px; padding: 4px; color: #F5F5F7; }"
            "QListWidget::item { padding: 6px 8px; border-radius: 6px; color: #F5F5F7; }"
            "QListWidget::item:selected { background: #0A84FF; color: #FFFFFF; }"
            "QLabel { color: #F5F5F7; }"
        )
        layout = QVBoxLayout(widget)
        layout.setContentsMargins(10, 10, 10, 10)
        layout.setSpacing(8)

        self.cable_list = QListWidget()
        self.cable_list.setMinimumWidth(260)
        layout.addWidget(self.cable_list, 1)

        self.summary_label = QLabel("Итого: нет данных")
        self.summary_label.setStyleSheet(
            "font-weight: bold; font-size: 12px; color: #F5F5F7;"
            "padding: 10px; background: #2C2C2E; border: 1px solid #3A3A3C;"
            "border-radius: 12px;"
        )
        self.summary_label.setWordWrap(True)
        layout.addWidget(self.summary_label)

        btn_row = QHBoxLayout()
        btn_refresh = QPushButton("Обновить")
        btn_refresh.clicked.connect(self.refresh_cable_list)
        btn_row.addWidget(btn_refresh)
        btn_delete = QPushButton("Удалить")
        btn_delete.clicked.connect(self.delete_selected_from_list)
        btn_row.addWidget(btn_delete)
        layout.addLayout(btn_row)

        btn_list = QPushButton("Список Excel")
        btn_list.clicked.connect(self.build_equipment_list)
        layout.addWidget(btn_list)

        btn_smeta = QPushButton("Смета")
        btn_smeta.setStyleSheet(
            "QPushButton { background: #FF7F50; color: #FFFFFF; font-weight: 700;"
            " border: none; border-radius: 8px; padding: 8px; }"
            "QPushButton:hover { background: #e86d40; }"
        )
        btn_smeta.clicked.connect(self.build_estimate)
        layout.addWidget(btn_smeta)

        hint = QLabel(
            "Закрыть панель — крестик справа.\n"
            "Вернуть: кнопка «Панель» вверху.\n"
            "Пробел — ЩР | Ctrl+клик — перенос"
        )
        hint.setStyleSheet("color: #8E8E93; font-size: 11px; border: none; background: transparent;")
        layout.addWidget(hint)

        self.dock_panel.setWidget(widget)
        self.addDockWidget(Qt.DockWidgetArea.RightDockWidgetArea, self.dock_panel)
        self.dock_panel.visibilityChanged.connect(self._on_dock_visibility)

    def _on_dock_visibility(self, visible: bool):
        if hasattr(self, "act_panel"):
            self.act_panel.setChecked(visible)

    def toggle_dock_panel(self):
        """Показать / скрыть правую панель подсчёта."""
        if self.dock_panel.isVisible():
            self.dock_panel.hide()
        else:
            self.dock_panel.show()
            self.dock_panel.raise_()
            self.refresh_cable_list()
        if hasattr(self, "act_panel"):
            self.act_panel.setChecked(self.dock_panel.isVisible())

    def _create_statusbar(self):
        self.coord_label = QLabel("X: 0  Y: 0")
        self.scale_label = QLabel("Масштаб: не задан")
        self.statusBar().addPermanentWidget(self.coord_label)
        self.statusBar().addPermanentWidget(self.scale_label)

    def _connect_signals(self):
        self.view.mouse_moved.connect(self.on_mouse_moved)
        self.view.point_clicked.connect(self.on_scale_point)
        self.view.item_added.connect(self._on_item_added)

    def _on_item_added(self, item):
        # элемент уже на сцене — регистрируем в undo
        cmd = AddItemCommand(self.scene, item)
        # redo ничего не делает повторно: item уже добавлен
        cmd.setObsolete(False)
        # вручную: стек должен уметь undo-удалить
        # Переопределяем: push вызовет redo — item уже есть, ok
        self.undo_stack.push(cmd)

    def _undo(self):
        if self.undo_stack.canUndo():
            self.undo_stack.undo()
            self.refresh_cable_list()
            self.statusBar().showMessage("Отмена")

    def _redo(self):
        if self.undo_stack.canRedo():
            self.undo_stack.redo()
            self.refresh_cable_list()
            self.statusBar().showMessage("Повтор")

    def set_tool(self, tool):
        self.view.current_tool = tool
        self.view.scale_mode = False
        if tool == "select":
            self.view.setDragMode(QGraphicsView.DragMode.RubberBandDrag)
        else:
            self.view.setDragMode(QGraphicsView.DragMode.NoDrag)
        names = {
            "select": "Выбор", "cable": "Кабель", "panel": "ЩР",
            "pants": "Штаны", "channel": "КК", "power": "Точка питания",
            "text": "Текст",
        }
        self.statusBar().showMessage(f"Инструмент: {names.get(tool, tool)}")

    def keyPressEvent(self, event):
        # Цвета с клавиатуры работают из любого места окна
        text = event.text()
        if text in KEY_TO_TYPE:
            self._on_chip(KEY_TO_TYPE[text])
            return
        super().keyPressEvent(event)

    def toggle_grid(self, checked):
        self.scene.show_grid = checked
        self.scene.update()

    def on_grid_step_changed(self, val):
        self.scene.grid_step_m = val
        self.scene.update()

    def clear_all(self):
        """Очистить схему (с подтверждением)."""
        box = QMessageBox(self)
        box.setWindowTitle("Очистить")
        box.setText("Удалить все элементы со схемы?")
        box.setStyleSheet(
            "QMessageBox { background: #2C2C2E; }"
            "QLabel { color: #F5F5F7; background: transparent; }"
            "QPushButton { background: #3A3A3C; color: #F5F5F7; border: 1px solid #48484A;"
            " padding: 6px 14px; border-radius: 6px; min-width: 80px; }"
        )
        btn_yes = box.addButton("Очистить", QMessageBox.ButtonRole.YesRole)
        btn_no = box.addButton("Отмена", QMessageBox.ButtonRole.RejectRole)
        box.exec()
        if box.clickedButton() is not btn_yes:
            return
        items = [
            it for it in self.scene.items()
            if not isinstance(it, QGraphicsPixmapItem)
        ]
        for it in items:
            self.scene.removeItem(it)
        self.scene.legend_item = None
        self.scene.next_panel_numbers = {k: 1 for k in TYPE_ORDER if k != "schuko"}
        self.scene.next_cable_number = 1
        self.refresh_cable_list()
        self.statusBar().showMessage("Схема очищена")

    def fit_view(self):
        """Подогнать вид под содержимое."""
        rect = self.scene.itemsBoundingRect()
        if rect.isNull() or rect.isEmpty():
            self.view.resetTransform()
            return
        self.view.fitInView(rect.adjusted(-40, -40, 40, 40), Qt.AspectRatioMode.KeepAspectRatio)
        self.statusBar().showMessage("Вид по размеру")

    def open_image(self):
        path, _ = QFileDialog.getOpenFileName(
            self, "Загрузить план", "",
            "Изображения и PDF ("
            "*.png *.jpg *.jpeg *.bmp *.webp *.tif *.tiff *.gif *.ico *.jp2 *.svg *.pdf"
            ");;Все изображения ("
            "*.png *.jpg *.jpeg *.bmp *.webp *.tif *.tiff *.gif *.ico *.jp2 *.svg"
            ");;PDF (*.pdf);;Все файлы (*)"
        )
        if not path:
            return
        if path.lower().endswith(".pdf"):
            pixmap = self._load_pdf_as_pixmap(path)
        else:
            pixmap = QPixmap(path)
        if pixmap is None or pixmap.isNull():
            QMessageBox.warning(self, "Ошибка", "Не удалось загрузить файл")
            return
        self.scene.set_background(pixmap)
        self.image_path = path
        self.fit_view()
        self.statusBar().showMessage(f"Загружен: {Path(path).name}")
        QMessageBox.information(
            self, "Масштаб",
            "Установите масштаб:\n1. «Масштаб»\n2. Две точки\n3. Реальное расстояние в метрах"
        )

    def remove_background(self):
        if not self.scene.background_item:
            self.statusBar().showMessage("Фон уже отсутствует")
            return
        reply = QMessageBox.question(
            self, "Удалить фон",
            "Удалить загруженную картинку / PDF?\n(Можно вернуть кнопкой «↩ Фон»)",
            QMessageBox.StandardButton.Yes | QMessageBox.StandardButton.No
        )
        if reply == QMessageBox.StandardButton.Yes:
            self.scene.clear_background()
            self.statusBar().showMessage("Фон удалён — «↩ Фон» чтобы вернуть")

    def restore_background(self):
        if self.scene.background_item:
            self.statusBar().showMessage("Фон уже на схеме")
            return
        if self.scene.restore_background():
            self.fit_view()
            self.statusBar().showMessage("Фон восстановлен")
        else:
            QMessageBox.information(
                self, "Фон",
                "Нет сохранённого фона.\nЗагрузите план кнопкой «Открыть»."
            )

    def rotate_background(self):
        if not self.scene.background_item:
            QMessageBox.information(self, "Поворот", "Сначала загрузите изображение")
            return
        if self.scene.rotate_background(90):
            # обновить сохранённую копию после поворота
            if self.scene.background_item:
                self.scene._saved_bg_pixmap = QPixmap(self.scene.background_item.pixmap())
            self.fit_view()
            self.statusBar().showMessage(
                f"Изображение повёрнуто (угол {self.scene._bg_rotation}°)"
            )

    def place_text(self, pos: QPointF):
        dlg = TextFormatDialog(self)
        if dlg.exec() != QDialog.DialogCode.Accepted:
            return
        opts = dlg.values()
        item = TextAnnotation(
            opts["text"], pos, opts["font_size"],
            opts["bold"], opts["italic"], opts["color"]
        )
        self.scene.addItem(item)
        self.undo_stack.push(AddItemCommand(self.scene, item, "Текст"))
        self.statusBar().showMessage("Текст добавлен")

    def edit_text(self, item: TextAnnotation):
        dlg = TextFormatDialog(self, item)
        if dlg.exec() != QDialog.DialogCode.Accepted:
            return
        opts = dlg.values()
        item.apply_format(
            opts["font_size"], opts["bold"], opts["italic"],
            opts["color"], opts["text"]
        )

    def _load_pdf_as_pixmap(self, path: str) -> QPixmap:
        if not HAS_PYMUPDF:
            QMessageBox.warning(self, "PDF", "pip install pymupdf")
            return QPixmap()
        try:
            doc = fitz.open(path)
            if doc.page_count < 1:
                return QPixmap()
            page = doc.load_page(0)
            mat = fitz.Matrix(2.0, 2.0)
            pix = page.get_pixmap(matrix=mat, alpha=False)
            img = QImage(pix.samples, pix.width, pix.height, pix.stride, QImage.Format.Format_RGB888)
            return QPixmap.fromImage(img)
        except Exception as e:
            QMessageBox.critical(self, "Ошибка PDF", str(e))
            return QPixmap()

    def start_scale_calibration(self):
        self.scene.scale_points.clear()
        for item in list(self.scene.items()):
            if isinstance(item, ScaleMarker):
                self.scene.removeItem(item)
        self.view.scale_mode = True
        self.view.setDragMode(QGraphicsView.DragMode.NoDrag)
        self.statusBar().showMessage("Кликните ПЕРВУЮ точку известного расстояния")

    def on_scale_point(self, pos: QPointF):
        self.scene.scale_points.append(pos)
        self.scene.addItem(ScaleMarker(pos))
        if len(self.scene.scale_points) == 1:
            self.statusBar().showMessage("Кликните ВТОРУЮ точку")
        elif len(self.scene.scale_points) >= 2:
            p1, p2 = self.scene.scale_points[:2]
            px_dist = math.hypot(p2.x() - p1.x(), p2.y() - p1.y())
            meters, ok = QInputDialog.getDouble(
                self, "Масштаб",
                f"На экране: {px_dist:.1f} px\nРеальное расстояние (м):",
                5.0, 0.1, 10000, 2
            )
            if ok and meters > 0:
                px_per_m = px_dist / meters
                self.scene.set_scale(px_per_m)
                self.scale_label.setText(f"Масштаб: {px_per_m:.2f} px/м ({meters} м)")
                self.statusBar().showMessage(f"Масштаб: {px_per_m:.2f} px/м")
            for item in list(self.scene.items()):
                if isinstance(item, ScaleMarker):
                    self.scene.removeItem(item)
            self.scene.scale_points.clear()
            self.view.scale_mode = False
            self.set_tool("select")
            self.tool_actions["select"].setChecked(True)

    def on_mouse_moved(self, pos: QPointF):
        if self.scene.scale_px_per_m > 0:
            mx = pos.x() / self.scene.scale_px_per_m
            my = pos.y() / self.scene.scale_px_per_m
            self.coord_label.setText(f"X: {mx:.1f} м  Y: {my:.1f} м")
        else:
            self.coord_label.setText(f"X: {pos.x():.0f}  Y: {pos.y():.0f}")

    def edit_panel_number(self, panel: PanelRect):
        text, ok = QInputDialog.getText(
            self, "Номер щита", "Номер / название:", text=panel.number or ""
        )
        if ok:
            panel.set_number(text.strip())
            self.refresh_cable_list()

    def add_legend(self):
        self.scene.add_legend()
        self.statusBar().showMessage("Легенда добавлена")

    # ---------- Подсчёт: линия обрывается на ЩР ----------

    def _point_near(self, a: QPointF, b: QPointF, eps=JOIN_EPS):
        return math.hypot(a.x() - b.x(), a.y() - b.y()) <= eps

    def _find_panel_at(self, pt: QPointF, panels, eps=JOIN_EPS):
        for panel in panels:
            if self._point_near(pt, panel.center_point(), eps):
                return panel
        return None

    def _build_cable_runs(self):
        """
        Прогоны кабеля: сегменты одного типа склеиваются, пока не упрутся в ЩР.
        Возвращает список dict: type, length, p1, p2, items, number
        """
        segments = []
        for item in self.scene.items():
            if isinstance(item, CableLine):
                p1, p2 = item.endpoints()
                segments.append({
                    "type": item.cable_type, "p1": p1, "p2": p2,
                    "len": item.length_meters(), "item": item
                })

        panels = [
            it for it in self.scene.items()
            if isinstance(it, PanelRect) and not it.is_channel
            and not getattr(it, "_auto_schuko_end", False)
        ]

        by_type = defaultdict(list)
        for seg in segments:
            by_type[seg["type"]].append(seg)

        runs = []
        for ctype, segs in by_type.items():
            used = [False] * len(segs)
            for i in range(len(segs)):
                if used[i]:
                    continue
                used[i] = True
                total = segs[i]["len"]
                run_items = [segs[i]["item"]]
                left, right = segs[i]["p1"], segs[i]["p2"]
                left_open = self._find_panel_at(left, panels) is None
                right_open = self._find_panel_at(right, panels) is None
                changed = True
                while changed:
                    changed = False
                    for j in range(len(segs)):
                        if used[j]:
                            continue
                        q1, q2, ln2 = segs[j]["p1"], segs[j]["p2"], segs[j]["len"]
                        if left_open and self._point_near(left, q1):
                            used[j] = True
                            total += ln2
                            run_items.append(segs[j]["item"])
                            left = q2
                            left_open = self._find_panel_at(left, panels) is None
                            changed = True
                        elif left_open and self._point_near(left, q2):
                            used[j] = True
                            total += ln2
                            run_items.append(segs[j]["item"])
                            left = q1
                            left_open = self._find_panel_at(left, panels) is None
                            changed = True
                        elif right_open and self._point_near(right, q1):
                            used[j] = True
                            total += ln2
                            run_items.append(segs[j]["item"])
                            right = q2
                            right_open = self._find_panel_at(right, panels) is None
                            changed = True
                        elif right_open and self._point_near(right, q2):
                            used[j] = True
                            total += ln2
                            run_items.append(segs[j]["item"])
                            right = q1
                            right_open = self._find_panel_at(right, panels) is None
                            changed = True
                if total > 0.05:
                    runs.append({
                        "type": ctype, "length": total,
                        "p1": left, "p2": right, "items": run_items,
                        "number": 0,
                    })
        # нумерация отдельно по каждому типу: 32А №1, 125А №1, …
        counters = defaultdict(int)
        # стабильный порядок: сначала TYPE_ORDER, внутри — по длине убыв.
        runs.sort(key=lambda r: (
            TYPE_ORDER.index(r["type"]) if r["type"] in TYPE_ORDER else 99,
            -r["length"]
        ))
        for run in runs:
            counters[run["type"]] += 1
            run["number"] = counters[run["type"]]
        return runs

    def renumber_cable_runs(self):
        """Метки только длины на прогонах (без нумерации)."""
        runs = self._build_cable_runs()
        for item in self.scene.items():
            if isinstance(item, CableLine):
                item.set_run_info(0, 0, False)
        for run in runs:
            items = run.get("items") or []
            if not items:
                continue
            best = max(items, key=lambda it: it.length_meters())
            for it in items:
                # show_label только на одном сегменте прогона
                it.set_run_info(run["number"], run["length"], it is best)

    def update_end_caps(self):
        """Фишка только в КОНЦЕ линии (не в начале). Шуко — маленький квадрат.
        Если там уже ЩР — фишка не ставится / убирается."""
        for item in list(self.scene.items()):
            if isinstance(item, EndCap):
                self.scene.removeItem(item)
            # авто-квадраты шуко на концах (без номера)
            if isinstance(item, PanelRect) and getattr(item, "_auto_schuko_end", False):
                self.scene.removeItem(item)

        panels = [
            it for it in self.scene.items()
            if isinstance(it, PanelRect) and not it.is_channel
            and not getattr(it, "_auto_schuko_end", False)
        ]
        panel_pts = [p.center_point() for p in panels]

        runs = self._build_cable_runs()

        def near_panel(pt):
            for p in panel_pts:
                if self._point_near(pt, p, JOIN_EPS + 4):
                    return True
            return False

        for run in runs:
            # только конец прогона (p2), не начало (p1)
            end_pt = run["p2"]
            if near_panel(end_pt):
                continue
            if run["type"] == "schuko":
                # маленький квадрат (½ щита)
                size = PANEL_SIZE // 2
                rect = QRectF(end_pt.x() - size / 2, end_pt.y() - size / 2, size, size)
                sq = PanelRect(rect, "schuko", False, "")
                sq._auto_schuko_end = True
                self.scene.addItem(sq)
            else:
                cap = EndCap(end_pt, ENDCAP_SIZE, run["type"])
                self.scene.addItem(cap)

    def _ordered_path_rows(self):
        """
        Строки списка в порядке трассы:
        Кабель 32А №1 30м → ■ ЩР …
        """
        panels = [
            it for it in self.scene.items()
            if isinstance(it, PanelRect) and not it.is_channel
            and not getattr(it, "_auto_schuko_end", False)
        ]
        runs = self._build_cable_runs()
        used_runs = [False] * len(runs)
        rows = []

        def panel_sort_key(p):
            try:
                return (0, int(p.number))
            except (TypeError, ValueError):
                return (1, str(p.number or ""))

        panels_sorted = sorted(panels, key=panel_sort_key)

        for panel in panels_sorted:
            center = panel.center_point()
            best_j = None
            best_len = -1
            for j, run in enumerate(runs):
                if used_runs[j]:
                    continue
                if (self._point_near(run["p1"], center) or
                        self._point_near(run["p2"], center)):
                    if run["length"] > best_len:
                        best_len = run["length"]
                        best_j = j
            if best_j is not None:
                run = runs[best_j]
                used_runs[best_j] = True
                info = CABLE_TYPES.get(run["type"], {})
                m = round_meters(run["length"])
                # шуко в списке: только суммарно, здесь пропускаем отдельные короткие
                if run["type"] == "schuko":
                    pass
                else:
                    rows.append((
                        "cable",
                        f"─ {info.get('full', run['type'])}: {m} м",
                        info.get("color", QColor(0, 0, 0)), None
                    ))
            info = CABLE_TYPES.get(panel.panel_type, {})
            if panel.panel_type == "schuko":
                rows.append((
                    "panel",
                    "■ Шуко",
                    info.get("color", QColor(0, 0, 0)), panel
                ))
            else:
                num = panel.number or "—"
                rows.append((
                    "panel",
                    f"■ ЩР №{num} ({info.get('name', '')})",
                    info.get("color", QColor(0, 0, 0)), panel
                ))

        leftover = [runs[j] for j in range(len(runs)) if not used_runs[j]]
        leftover.sort(key=lambda r: (
            TYPE_ORDER.index(r["type"]) if r["type"] in TYPE_ORDER else 99,
            r["number"]
        ))
        for run in leftover:
            if run["type"] == "schuko":
                continue
            info = CABLE_TYPES.get(run["type"], {})
            m = round_meters(run["length"])
            rows.append((
                "cable",
                f"─ {info.get('full', run['type'])}: {m} м",
                info.get("color", QColor(0, 0, 0)), None
            ))

        return rows, panels_sorted

    def refresh_cable_list(self):
        self.cable_list.clear()
        self.renumber_cable_runs()
        self.update_end_caps()
        self.mark_dirty()

        path_rows, panels_sorted = self._ordered_path_rows()
        runs = self._build_cable_runs()

        panel_counts = {k: 0 for k in TYPE_ORDER}
        pants_counts = {k: 0 for k in TYPE_ORDER}
        pants_items = []
        channel_items = []
        channel_len = 0.0
        schuko_len = 0.0

        for item in self.scene.items():
            if isinstance(item, PanelRect) and not item.is_channel:
                if getattr(item, "_auto_schuko_end", False):
                    continue  # авто-квадрат на конце — не розетка в подсчёте
                panel_counts[item.panel_type] = panel_counts.get(item.panel_type, 0) + 1
            elif isinstance(item, ChannelItem):
                r = item.rect()
                side = max(r.width(), r.height())
                length = side / max(self.scene.scale_px_per_m, 0.01)
                channel_len += length
                channel_items.append((item, length))
            elif isinstance(item, PantsItem):
                pants_counts[item.panel_type] = pants_counts.get(item.panel_type, 0) + 1
                pants_items.append(item)

        for run in runs:
            if run["type"] == "schuko":
                schuko_len += run["length"]

        for kind, text, color, scene_item in path_rows:
            lw = QListWidgetItem(text)
            lw.setForeground(QColor(245, 245, 247))
            lw.setData(Qt.ItemDataRole.UserRole, scene_item)
            self.cable_list.addItem(lw)

        # Шуко — только общая длина
        if schuko_len > 0.05:
            m = round_meters(schuko_len)
            lw = QListWidgetItem(f"─ Шуко (всего): {m} м")
            lw.setForeground(QColor(245, 245, 247))
            lw.setData(Qt.ItemDataRole.UserRole, None)
            self.cable_list.addItem(lw)

        for key in TYPE_ORDER:
            cnt = pants_counts.get(key, 0)
            if cnt <= 0:
                continue
            info = CABLE_TYPES.get(key, {})
            lw = QListWidgetItem(f"▲ Штаны {info.get('name', key)}: {cnt} шт")
            lw.setForeground(QColor(245, 245, 247))
            first = next((p for p in pants_items if p.panel_type == key), None)
            lw.setData(Qt.ItemDataRole.UserRole, first)
            self.cable_list.addItem(lw)

        for item, length in channel_items:
            lw = QListWidgetItem(f"▬ КК (канал): {round_meters(length)} м")
            lw.setForeground(QColor(245, 245, 247))
            lw.setData(Qt.ItemDataRole.UserRole, item)
            self.cable_list.addItem(lw)

        # Структура: отдельно кабели, щиты, шуко, штаны, КК
        lines = ["══ КАБЕЛИ ══"]
        total_cable = 0
        # группировка: тип + длина → количество кусков
        cable_groups = defaultdict(int)  # (type, meters) -> count
        for run in runs:
            if run["type"] == "schuko":
                continue
            m = round_meters(run["length"])
            if m <= 0:
                continue
            cable_groups[(run["type"], m)] += 1
            total_cable += m
        for (key, m), cnt in sorted(
            cable_groups.items(),
            key=lambda x: (TYPE_ORDER.index(x[0][0]) if x[0][0] in TYPE_ORDER else 99, -x[0][1])
        ):
            name = CABLE_TYPES.get(key, {}).get("full", key)
            if cnt > 1:
                lines.append(f"  {name} {m}м: {cnt} шт")
            else:
                lines.append(f"  {name}: {m} м")

        lines.append("")
        lines.append("══ ЩИТЫ ══")
        total_panels = 0
        for key in TYPE_ORDER:
            if key == "schuko":
                continue
            cnt = panel_counts.get(key, 0)
            if cnt > 0:
                lines.append(f"  ЩР {CABLE_TYPES[key]['name']}: {cnt} шт")
                total_panels += cnt
        if total_panels == 0:
            lines.append("  —")

        lines.append("")
        lines.append("══ ШУКО ══")
        schuko_panels = panel_counts.get("schuko", 0)
        if schuko_len > 0.05:
            lines.append(f"  Шуко (длина): {round_meters(schuko_len)} м")
            total_cable += round_meters(schuko_len)
        if schuko_panels:
            lines.append(f"  Шуко (розетки): {schuko_panels} шт")
        if schuko_len <= 0.05 and not schuko_panels:
            lines.append("  —")

        lines.append("")
        lines.append("══ ШТАНЫ ══")
        total_pants = 0
        for key in TYPE_ORDER:
            cnt = pants_counts.get(key, 0)
            if cnt > 0:
                lines.append(f"  Штаны {CABLE_TYPES[key]['name']}: {cnt} шт")
                total_pants += cnt
        if total_pants == 0:
            lines.append("  —")

        lines.append("")
        lines.append("══ КК ══")
        ch_round = round_meters(channel_len) if channel_len > 0.05 else 0
        if ch_round:
            lines.append(f"  Кабельный канал: {ch_round} м")
        else:
            lines.append("  —")

        lines.append("")
        lines.append(f"▸ Всего кабеля: {total_cable} м")
        lines.append(f"▸ Щитов: {total_panels} шт")
        if total_pants:
            lines.append(f"▸ Штанов: {total_pants} шт")
        self.summary_label.setText("\n".join(lines))
        # сохранить для сметы / списка
        self._last_runs = runs
        self._last_panel_counts = dict(panel_counts)
        self._last_pants_counts = dict(pants_counts)
        self._last_channel_len = channel_len
        self._last_schuko_len = schuko_len

    def delete_selected_from_list(self):
        row = self.cable_list.currentRow()
        if row < 0:
            return
        item = self.cable_list.item(row)
        scene_item = item.data(Qt.ItemDataRole.UserRole)
        if scene_item:
            cmd = RemoveItemsCommand(self.scene, [scene_item])
            self.undo_stack.push(cmd)
        self.refresh_cable_list()

    def _pale_hex(self, color: QColor) -> str:
        """Бледный фон для строки Excel по цвету кабеля."""
        r = min(255, int(color.red() * 0.35 + 220))
        g = min(255, int(color.green() * 0.35 + 220))
        b = min(255, int(color.blue() * 0.35 + 220))
        return f"{r:02X}{g:02X}{b:02X}"

    def build_equipment_list(self):
        """Список оборудования в Excel — по типам, бледные цвета, чёрный текст."""
        self.refresh_cable_list()
        runs = getattr(self, "_last_runs", [])
        panel_counts = getattr(self, "_last_panel_counts", {})
        pants_counts = getattr(self, "_last_pants_counts", {})
        channel_len = getattr(self, "_last_channel_len", 0)
        schuko_len = getattr(self, "_last_schuko_len", 0)

        default = str(Path.home() / f"{self.project_basename()} список.xlsx")
        path, _ = QFileDialog.getSaveFileName(
            self, "Сохранить список оборудования", default,
            "Excel (*.xlsx);;Все (*)"
        )
        if not path:
            return
        if not path.lower().endswith(".xlsx"):
            path += ".xlsx"
        try:
            from openpyxl import Workbook
            from openpyxl.styles import Font, PatternFill, Alignment, Border, Side
            wb = Workbook()
            ws = wb.active
            ws.title = "Список"
            black = Font(name="Arial", size=11, color="000000")
            bold = Font(name="Arial", size=11, color="000000", bold=True)
            thin = Border(
                left=Side(style="thin", color="CCCCCC"),
                right=Side(style="thin", color="CCCCCC"),
                top=Side(style="thin", color="CCCCCC"),
                bottom=Side(style="thin", color="CCCCCC"),
            )
            ws.append(["СПИСОК ОБОРУДОВАНИЯ"])
            ws["A1"].font = Font(name="Arial", size=14, bold=True, color="000000")
            ws.append([f"Мероприятие: {self.event_name_edit.text()}"])
            ws.append([f"Дата: {self.event_date_edit.text()}"])
            ws.append([f"Дней: {int(self.days_spin.value())}"])
            ws.append([])
            ws.append(["Оборудование", "Кол-во", "Ед."])
            for c in ws[6]:
                c.font = bold
                c.fill = PatternFill("solid", fgColor="EEEEEE")

            def add_row(name, qty, unit, fill_hex):
                if not qty or qty <= 0:
                    return
                ws.append([name, qty, unit])
                r = ws.max_row
                fill = PatternFill("solid", fgColor=fill_hex)
                for col in range(1, 4):
                    cell = ws.cell(r, col)
                    cell.font = black
                    cell.fill = fill
                    cell.border = thin

            # Кабели отдельно по типам
            meters_by = defaultdict(float)
            for run in runs:
                meters_by[run["type"]] += run["length"]
            for key in TYPE_ORDER:
                m = round_meters(meters_by.get(key, 0))
                if m <= 0:
                    continue
                info = CABLE_TYPES[key]
                add_row(info["full"], m, "м", self._pale_hex(info["color"]))

            # Щиты
            for key in TYPE_ORDER:
                if key == "schuko":
                    continue
                cnt = panel_counts.get(key, 0)
                if cnt:
                    info = CABLE_TYPES[key]
                    add_row(f"ЩР {info['name']}", cnt, "шт", self._pale_hex(info["color"]))

            # Шуко розетки
            sc = panel_counts.get("schuko", 0)
            if sc:
                add_row("Переходник SCHUKO", sc, "шт", "E8E8E8")

            # Штаны
            for key in TYPE_ORDER:
                cnt = pants_counts.get(key, 0)
                if cnt:
                    info = CABLE_TYPES.get(key, {})
                    add_row(f"Штаны {info.get('name', key)}", cnt, "шт",
                            self._pale_hex(info.get("color", QColor(200, 200, 200))))

            # КК — белый фон
            ch = round_meters(channel_len)
            if ch:
                add_row("КК (кабельный канал)", ch, "м", "FFFFFF")

            ws.column_dimensions["A"].width = 40
            ws.column_dimensions["B"].width = 12
            ws.column_dimensions["C"].width = 8
            wb.save(path)
            self._msg_info("Список", f"Список оборудования сохранён:\n{path}")
        except Exception as e:
            self._msg_error("Ошибка", str(e))

    def period_coeff(self) -> float:
        """1 день → 1; 2 → 1.5; 3 → 2; …"""
        days = max(1, int(self.days_spin.value()))
        return 0.5 * (days + 1)

    def _msg_info(self, title, text):
        box = QMessageBox(self)
        box.setIcon(QMessageBox.Icon.Information)
        box.setWindowTitle(title)
        box.setText(text)
        box.setStyleSheet(
            "QMessageBox { background: #2C2C2E; }"
            "QLabel { color: #F5F5F7; background: transparent; }"
            "QPushButton { background: #3A3A3C; color: #F5F5F7; border: 1px solid #48484A;"
            " padding: 6px 14px; border-radius: 6px; }"
        )
        box.addButton("ОК", QMessageBox.ButtonRole.AcceptRole)
        box.exec()

    def _msg_error(self, title, text):
        box = QMessageBox(self)
        box.setIcon(QMessageBox.Icon.Critical)
        box.setWindowTitle(title)
        box.setText(text)
        box.setStyleSheet(
            "QMessageBox { background: #2C2C2E; }"
            "QLabel { color: #F5F5F7; background: transparent; }"
            "QPushButton { background: #3A3A3C; color: #F5F5F7; border: 1px solid #48484A;"
            " padding: 6px 14px; border-radius: 6px; }"
        )
        box.addButton("ОК", QMessageBox.ButtonRole.AcceptRole)
        box.exec()

    def build_estimate(self):
        """Смета как в шаблоне: оборудование + услуги + логистика, коэф. по дням."""
        self.refresh_cable_list()
        runs = getattr(self, "_last_runs", [])
        panel_counts = getattr(self, "_last_panel_counts", {})
        pants_counts = getattr(self, "_last_pants_counts", {})
        channel_len = getattr(self, "_last_channel_len", 0)
        days = max(1, int(self.days_spin.value()))
        coeff = self.period_coeff()  # оборудование

        # названия и цены как в референсе
        CABLE_NAME = {
            "125A": ("Кабель КГтп 1*95 с фишками Power Lock (м)", 45),
            "63A": ("Кабель КГтп 5х25 с фишками (3Р+N+E)(м)", 70),
            "32A": ("Кабель КГтп 5х10 с фишками (3Р+N+E)(м)", 45),
            "16A": ("Кабель КГтп 5х6 с фишками (3Р+N+E)(м)", 25),
            "1ph32A": ("Кабель КГтп 5х2,5 с фишками (3Р+N+E)(м)", 17),
            "schuko": ("Кабель КГ 3х2,5, разъем SCHUKO (м)", 10),
        }
        PANEL_NAME = {
            "125A": ("ЩР мобильный 125А(шт)", 6500),
            "63A": ("ЩР мобильный 63А(шт)", 3500),
            "32A": ("ЩР мобильный 32А(шт)", 1000),
            "16A": ("ЩР мобильный 32А(шт)", 1000),
            "1ph32A": ("ЩР мобильный 32А(шт)", 1000),
        }

        equip = []  # name, qty, price
        meters_by = defaultdict(float)
        for run in runs:
            meters_by[run["type"]] += run["length"]
        for key in TYPE_ORDER:
            m = round_meters(meters_by.get(key, 0))
            if m <= 0:
                continue
            name, price = CABLE_NAME.get(key, (CABLE_TYPES[key]["full"], 20))
            equip.append((name, m, price))
        for key in TYPE_ORDER:
            if key == "schuko":
                continue
            cnt = panel_counts.get(key, 0)
            if cnt <= 0:
                continue
            name, price = PANEL_NAME.get(key, (f"ЩР {key}", 1000))
            equip.append((name, cnt, price))
        sc = panel_counts.get("schuko", 0)
        if sc:
            equip.append(("Переходник 16А 380V — SCHUKO", sc, 350))
        ch = round_meters(channel_len)
        if ch:
            # уличный по умолчанию 300, офисный 250 — считаем уличный если есть outdoor
            outdoor = any(
                isinstance(it, ChannelItem) and getattr(it, "kind", "outdoor") == "outdoor"
                for it in self.scene.items()
            )
            if outdoor:
                equip.append(("Кабель-канал (уличный) (шт)", max(1, ch // 1), 300))
            else:
                equip.append(("Кабель-канал (офисный) (м)", ch, 250))
        fire_n = panel_counts.get("125A", 0) + panel_counts.get("63A", 0)
        if fire_n:
            equip.append(("Огнетушитель", fire_n, 300))

        # услуги: дежурный каждый день; монтаж/демонтаж коэф 2
        services = [
            ("Техник", 6500, 1, 2),          # монтаж+демонтаж
            ("Дежурный", 8000, 1, days),     # каждый день
            ("Грузчик", 3000, 1, 2),
        ]
        logistics = [
            ("Доставка", 5000, 1, 2),
        ]

        default = str(Path.home() / f"{self.project_basename()} смета.xlsx")
        path, _ = QFileDialog.getSaveFileName(
            self, "Сохранить смету", default, "Excel (*.xlsx);;Все (*)"
        )
        if not path:
            return
        if not path.lower().endswith(".xlsx"):
            path += ".xlsx"
        try:
            from openpyxl import Workbook
            from openpyxl.styles import Font, PatternFill, Alignment, Border, Side
            wb = Workbook()
            ws = wb.active
            ws.title = "Смета"
            blue = PatternFill("solid", fgColor="1F4E79")
            light = PatternFill("solid", fgColor="D6EAF8")
            yellow = PatternFill("solid", fgColor="FFF2CC")
            coral = PatternFill("solid", fgColor="FF7F50")
            white_f = Font(bold=True, color="FFFFFF", name="Arial", size=11)
            bold = Font(bold=True, name="Arial", size=11, color="000000")
            normal = Font(name="Arial", size=10, color="000000")
            thin = Border(
                left=Side(style="thin", color="B0B0B0"),
                right=Side(style="thin", color="B0B0B0"),
                top=Side(style="thin", color="B0B0B0"),
                bottom=Side(style="thin", color="B0B0B0"),
            )

            ws.merge_cells("A1:G1")
            ws["A1"] = "СПЕЦИФИКАЦИЯ ОБОРУДОВАНИЯ"
            ws["A1"].font = white_f
            ws["A1"].fill = blue
            ws["A1"].alignment = Alignment(horizontal="center")
            ws["A2"] = "МЕРОПРИЯТИЕ:"
            ws["B2"] = self.event_name_edit.text()
            ws["A3"] = "ДАТА ПРОВЕДЕНИЯ МЕРОПРИЯТИЯ:"
            ws["B3"] = self.event_date_edit.text()
            ws["A4"] = "КОЛИЧЕСТВО ДНЕЙ (СМЕН):"
            ws["B4"] = days
            ws["A5"] = "КОЭФФИЦИЕНТ ОБОРУДОВАНИЯ:"
            ws["B5"] = coeff
            for r in range(2, 6):
                ws.cell(r, 1).font = bold
                ws.cell(r, 2).font = normal

            headers = ["№", "Оборудование", "Кол-во", "Стоимость, руб.",
                       "Итого за 1 день, руб.", "Коэфф-т", "Итого за весь период, руб."]
            hr = 7
            for col, h in enumerate(headers, 1):
                cell = ws.cell(hr, col, h)
                cell.font = white_f
                cell.fill = blue
                cell.border = thin
                cell.alignment = Alignment(horizontal="center", wrap_text=True)

            total_eq = 0
            for i, (name, qty, price) in enumerate(equip, 1):
                day_sum = qty * price
                period = day_sum * coeff
                total_eq += period
                vals = [i, name, qty, price, day_sum, coeff, period]
                r = hr + i
                for col, v in enumerate(vals, 1):
                    cell = ws.cell(r, col, v)
                    cell.font = normal
                    cell.border = thin
                    if i % 2 == 0:
                        cell.fill = light
            tr = hr + len(equip) + 1
            ws.cell(tr, 1, "Подитог за оборудование, руб.").font = bold
            ws.cell(tr, 1).fill = yellow
            ws.cell(tr, 7, total_eq).font = bold
            ws.cell(tr, 7).fill = yellow

            # Услуги
            sr = tr + 2
            ws.cell(sr, 1, "№").font = white_f
            ws.cell(sr, 1).fill = blue
            svc_h = ["№", "Услуги", "Стоимость, руб.", "Кол-во",
                     "Итого за 1 день, руб.", "Кол-во смен", "Итого за весь период, руб."]
            for col, h in enumerate(svc_h, 1):
                cell = ws.cell(sr, col, h)
                cell.font = white_f
                cell.fill = blue
                cell.border = thin
            total_svc = 0
            for i, (name, price, qty, shifts) in enumerate(services, 1):
                day_sum = price * qty
                period = day_sum * shifts
                total_svc += period
                r = sr + i
                for col, v in enumerate([i, name, price, qty, day_sum, shifts, period], 1):
                    cell = ws.cell(r, col, v)
                    cell.font = normal
                    cell.border = thin
            tr2 = sr + len(services) + 1
            ws.cell(tr2, 1, "Подитог за услуги, руб.").font = bold
            ws.cell(tr2, 1).fill = yellow
            ws.cell(tr2, 7, total_svc).font = bold
            ws.cell(tr2, 7).fill = yellow

            # Логистика
            lr = tr2 + 2
            for col, h in enumerate(
                ["№", "Логистика", "Стоимость, руб.", "Кол-во",
                 "Итого за 1 день, руб.", "Кол-во смен", "Итого за весь период, руб."], 1
            ):
                cell = ws.cell(lr, col, h)
                cell.font = white_f
                cell.fill = blue
                cell.border = thin
            total_log = 0
            for i, (name, price, qty, shifts) in enumerate(logistics, 1):
                day_sum = price * qty
                period = day_sum * shifts
                total_log += period
                r = lr + i
                for col, v in enumerate([i, name, price, qty, day_sum, shifts, period], 1):
                    cell = ws.cell(r, col, v)
                    cell.font = normal
                    cell.border = thin
            tr3 = lr + len(logistics) + 1
            ws.cell(tr3, 1, "Подитог за логистику, руб.").font = bold
            ws.cell(tr3, 1).fill = yellow
            ws.cell(tr3, 7, total_log).font = bold
            ws.cell(tr3, 7).fill = yellow

            grand = total_eq + total_svc + total_log
            usn = grand * (1 / 0.88)  # как в примере ~13.6% к наценке УСН
            gr = tr3 + 2
            ws.cell(gr, 1, "ИТОГО ЗА КОМПЛЕКС УСЛУГ, руб.:").font = bold
            ws.cell(gr, 7, grand).font = bold
            ws.cell(gr + 1, 1, "ИТОГО ЗА КОМПЛЕКС УСЛУГ, УСН руб.:").font = white_f
            ws.cell(gr + 1, 1).fill = coral
            ws.cell(gr + 1, 7, round(usn, 2)).font = white_f
            ws.cell(gr + 1, 7).fill = coral

            ws.column_dimensions["A"].width = 6
            ws.column_dimensions["B"].width = 48
            for col in "CDEFG":
                ws.column_dimensions[col].width = 14
            wb.save(path)
            self._msg_info("Смета", f"Смета сохранена:\n{path}\n\nИтого: {grand:.0f} руб.")
        except Exception as e:
            self._msg_error("Ошибка сметы", str(e))

    def _collect_project_data(self):
        data = {
            "version": 6,
            "app_version": APP_VERSION,
            "event_name": self.event_name_edit.text(),
            "event_date": self.event_date_edit.text(),
            "element_scale": self.element_scale,
            "image_path": self.image_path,
            "bg_rotation": self.scene._bg_rotation,
            "scale_px_per_m": self.scene.scale_px_per_m,
            "grid_step_m": self.scene.grid_step_m,
            "next_panel_numbers": self.scene.next_panel_numbers,
            "next_cable_number": self.scene.next_cable_number,
            "items": []
        }
        bg = None
        if self.scene.background_item:
            bg = self.scene.background_item.pixmap()
        elif self.scene._saved_bg_pixmap and not self.scene._saved_bg_pixmap.isNull():
            bg = self.scene._saved_bg_pixmap
        if bg and not bg.isNull():
            try:
                data["image_b64"] = self._pixmap_to_b64(bg)
            except Exception:
                pass
        for item in self.scene.items():
            if isinstance(item, (CableLine, PanelRect, PowerPoint, PantsItem,
                                 TextAnnotation, ChannelItem, EndCap)):
                data["items"].append(item.to_dict())
            elif isinstance(item, LegendItem):
                data["legend_pos"] = {"x": item.pos().x(), "y": item.pos().y()}
        return data

    def _write_project(self, path, silent=False):
        if not path.lower().endswith(".cableproj"):
            path += ".cableproj"
        data = self._collect_project_data()
        with open(path, "w", encoding="utf-8") as f:
            json.dump(data, f, ensure_ascii=False, indent=2)
        self.project_path = path
        self._dirty = False
        if not silent:
            self.statusBar().showMessage(f"Сохранено: {path}")
            QMessageBox.information(self, "Проект", f"Сохранено:\n{path}")

    def save_project(self):
        start = self.project_path or str(Path.home() / f"{self.project_basename()}.cableproj")
        path, _ = QFileDialog.getSaveFileName(
            self, "Сохранить проект", start, "Проект (*.cableproj)"
        )
        if not path:
            return
        try:
            self._write_project(path, silent=False)
        except Exception as e:
            QMessageBox.critical(self, "Ошибка сохранения", str(e))

    def copy_selected(self):
        selected = [
            it for it in self.scene.selectedItems()
            if isinstance(it, (CableLine, PanelRect, PantsItem, PowerPoint,
                               TextAnnotation, ChannelItem))
        ]
        if not selected:
            self.statusBar().showMessage("Нечего копировать")
            return
        self._clipboard = [it.to_dict() for it in selected]
        self.statusBar().showMessage(f"Скопировано: {len(self._clipboard)}")

    def cut_selected(self):
        self.copy_selected()
        selected = [
            it for it in self.scene.selectedItems()
            if isinstance(it, (CableLine, PanelRect, PantsItem, PowerPoint,
                               TextAnnotation, ChannelItem, EndCap))
        ]
        if selected:
            cmd = RemoveItemsCommand(self.scene, selected, "Вырезать")
            self.undo_stack.push(cmd)
            self.refresh_cable_list()

    def paste_clipboard(self):
        if not self._clipboard:
            self.statusBar().showMessage("Буфер пуст")
            return
        offset = 20.0
        added = []
        for d in self._clipboard:
            d = dict(d)
            t = d.get("type")
            if t == "cable":
                d["x1"] = d.get("x1", 0) + offset
                d["y1"] = d.get("y1", 0) + offset
                d["x2"] = d.get("x2", 0) + offset
                d["y2"] = d.get("y2", 0) + offset
                d["number"] = 0
                d["show_label"] = False
                item = CableLine.from_dict(d, self.scene.scale_px_per_m)
            elif t == "panel":
                d["x"] = d.get("x", 0) + offset
                d["y"] = d.get("y", 0) + offset
                item = PanelRect.from_dict(d)
            elif t == "channel":
                d["x"] = d.get("x", 0) + offset
                d["y"] = d.get("y", 0) + offset
                item = ChannelItem.from_dict(d)
            elif t == "pants":
                d["x"] = d.get("x", 0) + offset
                d["y"] = d.get("y", 0) + offset
                item = PantsItem.from_dict(d)
            elif t == "power":
                d["x"] = d.get("x", 0) + offset
                d["y"] = d.get("y", 0) + offset
                item = PowerPoint.from_dict(d)
            elif t == "text":
                d["x"] = d.get("x", 0) + offset
                d["y"] = d.get("y", 0) + offset
                item = TextAnnotation.from_dict(d)
            else:
                continue
            self.scene.addItem(item)
            added.append(item)
        for item in added:
            self.undo_stack.push(AddItemCommand(self.scene, item, "Вставить"))
        self.refresh_cable_list()
        self.statusBar().showMessage(f"Вставлено: {len(added)}")

    def load_project(self):
        path, _ = QFileDialog.getOpenFileName(
            self, "Загрузить проект", "",
            "Проект (*.cableproj *.json);;Все файлы (*)"
        )
        if not path:
            return
        try:
            with open(path, "r", encoding="utf-8") as f:
                data = json.load(f)
        except Exception as e:
            QMessageBox.critical(self, "Ошибка", str(e))
            return
        for item in list(self.scene.items()):
            self.scene.removeItem(item)
        self.scene.legend_item = None
        self.undo_stack.clear()

        loaded_bg = False
        # сначала встроенный фон
        if data.get("image_b64"):
            pixmap = self._b64_to_pixmap(data["image_b64"])
            if not pixmap.isNull():
                self.scene.set_background(pixmap)
                loaded_bg = True
        if not loaded_bg:
            img_path = data.get("image_path")
            if img_path and Path(img_path).exists():
                if img_path.lower().endswith(".pdf"):
                    pixmap = self._load_pdf_as_pixmap(img_path)
                else:
                    pixmap = QPixmap(img_path)
                if not pixmap.isNull():
                    self.scene.set_background(pixmap)
                    self.image_path = img_path
                    loaded_bg = True
                    rot = data.get("bg_rotation", 0)
                    while rot > 0:
                        self.scene.rotate_background(90)
                        rot -= 90
        if not loaded_bg:
            QMessageBox.warning(self, "Внимание", "План не найден — загрузите заново.")

        self.scene.set_scale(data.get("scale_px_per_m", 10.0))
        self.scene.grid_step_m = data.get("grid_step_m", 5.0)
        if hasattr(self, "grid_spin"):
            self.grid_spin.setValue(self.scene.grid_step_m)
        saved_nums = data.get("next_panel_numbers")
        if isinstance(saved_nums, dict):
            self.scene.next_panel_numbers = {
                k: 1 for k in TYPE_ORDER if k != "schuko"
            }
            self.scene.next_panel_numbers.update(saved_nums)
        else:
            # старый формат: одно число
            n = data.get("next_panel_number", 1)
            self.scene.next_panel_numbers = {
                k: n for k in TYPE_ORDER if k != "schuko"
            }
        self.scene.next_cable_number = data.get("next_cable_number", 1)
        if data.get("event_name"):
            self.event_name_edit.setText(data["event_name"])
        if data.get("event_date"):
            self.event_date_edit.setText(data["event_date"])
        if data.get("element_scale"):
            self.element_scale = float(data["element_scale"])
            self.scale_el_label.setText(f"{int(self.element_scale * 100)}%")
        self.scale_label.setText(f"Масштаб: {self.scene.scale_px_per_m:.2f} px/м")
        for d in data.get("items", []):
            t = d.get("type")
            if t == "cable":
                if d.get("cable_type") == "1ph":
                    d["cable_type"] = "1ph32A"
                self.scene.addItem(CableLine.from_dict(d, self.scene.scale_px_per_m))
            elif t == "panel":
                self.scene.addItem(PanelRect.from_dict(d))
            elif t == "channel":
                self.scene.addItem(ChannelItem.from_dict(d))
            elif t == "endcap":
                # пересоздаются в refresh
                pass
            elif t == "schuko":
                pass
            elif t == "pants":
                self.scene.addItem(PantsItem.from_dict(d))
            elif t == "power":
                self.scene.addItem(PowerPoint.from_dict(d))
            elif t == "text":
                self.scene.addItem(TextAnnotation.from_dict(d))
        if "legend_pos" in data:
            self.scene.add_legend(QPointF(data["legend_pos"]["x"], data["legend_pos"]["y"]))
        self.fit_view()
        self.refresh_cable_list()
        self.project_path = path
        self.statusBar().showMessage(f"Загружен: {path}")
        QMessageBox.information(self, "Проект", f"Загружен:\n{path}")

    def export_png(self):
        path, _ = QFileDialog.getSaveFileName(
            self, "Экспорт PNG",
            str(Path.home() / f"{self.project_basename()}.png"),
            "PNG (*.png)"
        )
        if not path:
            return
        if not path.lower().endswith(".png"):
            path += ".png"
        try:
            rect = self.scene.sceneRect()
            if rect.width() < 1 or rect.height() < 1:
                QMessageBox.warning(self, "PNG", "Сцена пуста")
                return
            scale = 2.0
            w = max(1, int(rect.width() * scale))
            h = max(1, int(rect.height() * scale))
            image = QImage(w, h, QImage.Format.Format_ARGB32)
            image.fill(Qt.GlobalColor.white)
            painter = QPainter(image)
            painter.setRenderHint(QPainter.RenderHint.Antialiasing)
            painter.scale(scale, scale)
            self.scene.render(painter, QRectF(0, 0, rect.width(), rect.height()), rect)
            painter.end()
            if image.save(path, "PNG", 95):
                self.statusBar().showMessage(f"PNG: {path}")
                QMessageBox.information(self, "PNG", f"Сохранено:\n{path}")
            else:
                QMessageBox.warning(self, "Ошибка", f"Не удалось записать файл:\n{path}")
        except Exception as e:
            QMessageBox.critical(self, "Ошибка PNG", str(e))

    def export_pdf(self):
        path, _ = QFileDialog.getSaveFileName(
            self, "Экспорт PDF (Acrobat)",
            str(Path.home() / f"{self.project_basename()}.pdf"),
            "PDF (*.pdf)"
        )
        if not path:
            return
        if not path.lower().endswith(".pdf"):
            path += ".pdf"
        try:
            rect = self.scene.sceneRect()
            if rect.width() < 1 or rect.height() < 1:
                QMessageBox.warning(self, "PDF", "Сцена пуста")
                return
            printer = QPrinter(QPrinter.PrinterMode.HighResolution)
            printer.setOutputFormat(QPrinter.OutputFormat.PdfFormat)
            printer.setOutputFileName(path)
            printer.setPageSize(QPageSize(QPageSize.PageSizeId.A3))
            try:
                printer.setPageOrientation(QPageLayout.Orientation.Landscape)
            except Exception:
                pass
            # margins: units = QPageLayout.Unit (не QPrinter.Unit)
            try:
                printer.setPageMargins(
                    QMarginsF(10, 10, 10, 10),
                    QPageLayout.Unit.Millimeter
                )
            except Exception:
                try:
                    printer.setPageMargins(QMarginsF(10, 10, 10, 10))
                except Exception:
                    pass
            painter = QPainter(printer)
            if not painter.isActive():
                QMessageBox.critical(self, "PDF", "Не удалось создать PDF (painter inactive)")
                return
            painter.setRenderHint(QPainter.RenderHint.Antialiasing)
            try:
                page_rect = printer.pageRect(QPageLayout.Unit.DevicePixel)
            except Exception:
                page_rect = printer.pageRect(QPrinter.Unit.DevicePixel)
            scale = min(page_rect.width() / max(rect.width(), 1),
                        page_rect.height() / max(rect.height(), 1)) * 0.95
            painter.translate(
                (page_rect.width() - rect.width() * scale) / 2,
                (page_rect.height() - rect.height() * scale) / 2
            )
            painter.scale(scale, scale)
            self.scene.render(painter, QRectF(rect), rect)
            painter.end()
            self.statusBar().showMessage(f"PDF: {path}")
            QMessageBox.information(self, "PDF", f"Сохранено:\n{path}")
        except Exception as e:
            QMessageBox.critical(self, "Ошибка PDF", str(e))


def main():
    app = QApplication(sys.argv)
    app.setStyle("Fusion")
    win = MainWindow()
    win.show()
    sys.exit(app.exec())


if __name__ == "__main__":
    main()
