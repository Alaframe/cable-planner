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
import time
import json
import math
import base64
from pathlib import Path
from collections import defaultdict

from PySide6.QtWidgets import (
    QGraphicsItem,
    QApplication, QMainWindow, QGraphicsView, QGraphicsScene,
    QGraphicsPixmapItem, QGraphicsLineItem, QGraphicsRectItem,
    QGraphicsEllipseItem, QGraphicsTextItem, QGraphicsItemGroup,
    QGraphicsPathItem, QGraphicsPolygonItem, QToolBar, QFileDialog,
    QMessageBox, QInputDialog, QLabel, QDoubleSpinBox, QDockWidget,
    QListWidget, QListWidgetItem, QVBoxLayout, QWidget, QHBoxLayout,
    QPushButton, QStatusBar, QButtonGroup, QFrame, QSizePolicy,
    QScrollArea, QMenu, QDialog, QDialogButtonBox, QSpinBox,
    QCheckBox, QFormLayout, QLineEdit, QComboBox, QToolButton, QGraphicsSimpleTextItem, QAbstractButton, QAbstractSpinBox
)
from PySide6.QtGui import (
    QPixmap, QPen, QBrush, QColor, QPainter, QFont, QImage, QPageSize,
    QPageLayout, QAction, QActionGroup, QPainterPath, QPolygonF, QKeySequence,
    QTransform, QUndoStack, QUndoCommand, QPalette
)
from PySide6.QtCore import (
    Qt, QPointF, QRectF, QLineF, Signal, QSize, QMarginsF,
    QByteArray, QBuffer, QIODevice, QTimer, QEvent, QTranslator, QLibraryInfo, QObject, QSettings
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
APP_VERSION = "2.2.0"

# Порог «концы рядом» (px) для объединения сегментов кабеля
# Концы линий ближе этого порога (px) — одна линия; 5–7 px уже разные
JOIN_EPS = 6.0

# Автосохранение, мс (5 мин)
AUTOSAVE_INTERVAL_MS = 5 * 60 * 1000

PANEL_SIZE = 16
ENDCAP_SIZE = 16


def reserve_text(m: int) -> str:
    """Метраж с запасом 7–10 % (округление вверх)."""
    low, high = -(-m * 107 // 100), -(-m * 110 // 100)
    return f"({low} м)" if low == high else f"({low}–{high} м)"


def round_meters(m: float) -> int:
    """Метраж по факту, до целого метра."""
    if m <= 0:
        return 0
    return max(1, int(m + 0.5))


CABLE_TYPES = {
    "125A":   {"name": "125А",   "full": "Кабель 125А",   "color": QColor(255, 220, 0), "list_color": "#FFE5A0", "pen_width": 4,   "key": "1"},
    "63A":    {"name": "63А",    "full": "Кабель 63А",    "color": QColor(255, 140, 0), "list_color": "#B10202", "pen_width": 3.5, "key": "2"},
    "32A":    {"name": "32А",    "full": "Кабель 32А",    "color": QColor(0, 180, 0), "list_color": "#11734B", "pen_width": 3,   "key": "3"},
    "16A":    {"name": "16А-3ф", "full": "Кабель 16А-3ф", "color": QColor(0, 100, 255), "list_color": "#0A53A8", "pen_width": 2.5, "key": "4"},
    "schuko": {"name": "Шуко",   "full": "Шуко",          "color": QColor(40, 40, 40), "pen_width": 2,  "key": "5"},
    "1ph32A": {"name": "1Ф32А",  "full": "Кабель 1Ф32А",  "color": QColor(148, 0, 211), "pen_width": 2.5, "key": "6"},
    "400A":   {"name": "400А",   "full": "Кабель 400А",   "color": QColor("#30D5C8"), "pen_width": 5,   "key": "7"},
    "channel": {"name": "КК",      "full": "Кабельный канал",  "color": QColor(255, 220, 0), "pen_width": 8,   "key": ""},
}

# Порядок типов в списке и в итоге
TYPE_ORDER = ["400A", "125A", "63A", "32A", "16A", "schuko", "1ph32A"]

PANEL_TITLES = {"16A": "Переходник 16А 380V — SCHUKO", "schuko": "Розетки шуко"}

# Клавиши 1–7 → тип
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
    numbering = False   # показывать номера линий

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
        parts = []
        if CableLine.numbering and self.number:
            parts.append(f"№{self.number}")
        meters = round_meters(self.run_meters)
        if meters > 0 and self.cable_type != "schuko":   # длину шуко не пишем
            parts.append(f"{meters}м")
        if not parts:
            return
        text = " ".join(parts)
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
        fill = CABLE_TYPES.get(self.panel_type, CABLE_TYPES["32A"])["color"]
        dark = fill.lightness() < 90
        self.label_item.setDefaultTextColor(QColor("#FFFFFF") if dark else QColor("#000000"))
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
        self._create_label()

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
        self.setAcceptHoverEvents(True)
        self._edges = ""

    def edges_at(self, pos: QPointF) -> str:
        """Какие стороны под курсором: l, r, t, b (пусто — середина, двигаем целиком)."""
        r = self.rect()
        gx, gy = min(14.0, r.width() / 3), min(14.0, r.height() / 3)
        return (("l" if pos.x() - r.left() < gx else "r" if r.right() - pos.x() < gx else "") +
                ("t" if pos.y() - r.top() < gy else "b" if r.bottom() - pos.y() < gy else ""))

    def hoverMoveEvent(self, event):
        e = self.edges_at(event.pos())
        if not e:
            cursor = Qt.CursorShape.SizeAllCursor
        elif e in ("l", "r"):
            cursor = Qt.CursorShape.SizeHorCursor
        elif e in ("t", "b"):
            cursor = Qt.CursorShape.SizeVerCursor
        else:
            cursor = (Qt.CursorShape.SizeFDiagCursor if e in ("lt", "rb")
                      else Qt.CursorShape.SizeBDiagCursor)
        self.setCursor(cursor)

    def mousePressEvent(self, event):
        self._edges = self.edges_at(event.pos()) if event.button() == Qt.MouseButton.LeftButton else ""
        if self._edges:
            self.setSelected(True)
        else:
            super().mousePressEvent(event)

    def mouseMoveEvent(self, event):
        if not self._edges:
            super().mouseMoveEvent(event)
            return
        r, pos = QRectF(self.rect()), event.pos()
        if "l" in self._edges:
            r.setLeft(min(pos.x(), r.right() - 8))
        if "r" in self._edges:
            r.setRight(max(pos.x(), r.left() + 8))
        if "t" in self._edges:
            r.setTop(min(pos.y(), r.bottom() - 8))
        if "b" in self._edges:
            r.setBottom(max(pos.y(), r.top() + 8))
        self.setRect(r)

    def mouseReleaseEvent(self, event):
        if not self._edges:
            super().mouseReleaseEvent(event)
        self._edges = ""
        views = self.scene().views() if self.scene() else []
        if views and views[0].mw() is not None:
            views[0].mw().refresh_cable_list()   # пересчитать метраж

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


def bolt_path(cx: float, cy: float, s: float) -> QPainterPath:
    """Молния, центр которой точно совпадает с (cx, cy); s — половина высоты."""
    pts = [(0.15, -1), (-0.30, 0.10), (0.0, 0.10), (-0.15, 1), (0.30, -0.10), (0.0, -0.10)]
    path = QPainterPath()
    path.addPolygon(QPolygonF([QPointF(x * s, y * s) for x, y in pts]))
    path.closeSubpath()
    c = path.boundingRect().center()
    path.translate(cx - c.x(), cy - c.y())
    return path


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
        circle.setPen(QPen(QColor(160, 80, 0), radius * 0.25))
        self.addToGroup(circle)

        # крупная молния
        path = bolt_path(0, 0, radius * 0.8)
        bolt = QGraphicsPathItem(path)
        bolt.setBrush(QBrush(QColor(20, 20, 20)))
        bolt.setPen(QPen(Qt.PenStyle.NoPen))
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


class CalloutItem(QGraphicsPathItem):
    """Выносная стрелка: остриё в точке tip, подпись в точке tail."""
    def __init__(self, tip: QPointF, tail: QPointF, text="", color=None, font_size=14, parent=None):
        super().__init__(parent)
        self.tip, self.tail = QPointF(tip), QPointF(tail)
        self.text, self.font_size = text, font_size
        self.color = QColor(color) if color else QColor("#000000")
        self.label = QGraphicsSimpleTextItem(self)
        self.label.setAcceptedMouseButtons(Qt.MouseButton.NoButton)
        self.setFlags(QGraphicsItem.GraphicsItemFlag.ItemIsSelectable |
                      QGraphicsItem.GraphicsItemFlag.ItemIsMovable)
        self.setZValue(60)
        self.rebuild()

    def rebuild(self):
        self.setPen(QPen(self.color, 2, Qt.PenStyle.SolidLine,
                         Qt.PenCapStyle.RoundCap, Qt.PenJoinStyle.RoundJoin))
        self.setBrush(QBrush(self.color))
        path = QPainterPath(self.tail)
        path.lineTo(self.tip)
        angle = math.atan2(self.tail.y() - self.tip.y(), self.tail.x() - self.tip.x())
        head = [self.tip] + [QPointF(self.tip.x() + 14 * math.cos(angle + d),
                                     self.tip.y() + 14 * math.sin(angle + d))
                             for d in (0.4, -0.4)]
        path.addPolygon(QPolygonF(head + [self.tip]))
        font = QFont("Times New Roman")
        font.setPixelSize(int(self.font_size * 1.35))
        font.setBold(True)
        self.label.setFont(font)
        self.label.setText(self.text)
        self.label.setBrush(QBrush(self.color))
        box = self.label.boundingRect()
        x = self.tail.x() + 4 if self.tail.x() >= self.tip.x() else self.tail.x() - box.width() - 4
        self.label.setPos(x, self.tail.y() - box.height() / 2)
        self.setPath(path)

    def to_dict(self):
        a, b = self.mapToScene(self.tip), self.mapToScene(self.tail)
        return {"type": "callout", "x1": a.x(), "y1": a.y(), "x2": b.x(), "y2": b.y(),
                "text": self.text, "color": self.color.name(), "font_size": self.font_size}

    @classmethod
    def from_dict(cls, d):
        return cls(QPointF(d["x1"], d["y1"]), QPointF(d["x2"], d["y2"]),
                   d.get("text", ""), d.get("color"), d.get("font_size", 14))


class ImageItem(QGraphicsPixmapItem):
    """Картинка на плане: двигать мышью, тянуть за правый нижний угол — размер."""
    def __init__(self, pixmap: QPixmap, parent=None):
        super().__init__(pixmap, parent)
        self._resizing = False
        self.setTransformationMode(Qt.TransformationMode.SmoothTransformation)
        self.setFlags(QGraphicsItem.GraphicsItemFlag.ItemIsSelectable |
                      QGraphicsItem.GraphicsItemFlag.ItemIsMovable)
        self.setZValue(-5)   # над планом, под кабелями

    def mousePressEvent(self, event):
        grip = 18 / max(self.scale(), 0.01)
        corner = event.pos() - self.boundingRect().bottomRight()
        self._resizing = abs(corner.x()) < grip and abs(corner.y()) < grip
        if not self._resizing:
            super().mousePressEvent(event)

    def mouseMoveEvent(self, event):
        if self._resizing:
            width = event.scenePos().x() - self.scenePos().x()
            self.setScale(max(20.0, width) / max(1, self.pixmap().width()))
        else:
            super().mouseMoveEvent(event)

    def mouseReleaseEvent(self, event):
        if not self._resizing:
            super().mouseReleaseEvent(event)
        self._resizing = False

    def to_dict(self):
        data = QByteArray()
        buf = QBuffer(data)
        buf.open(QIODevice.OpenModeFlag.WriteOnly)
        self.pixmap().save(buf, "PNG")
        return {"type": "image", "x": self.pos().x(), "y": self.pos().y(), "scale": self.scale(),
                "data": bytes(data.toBase64()).decode("ascii")}

    @classmethod
    def from_dict(cls, d):
        pix = QPixmap()
        pix.loadFromData(QByteArray.fromBase64(d["data"].encode("ascii")))
        item = cls(pix)
        item.setScale(d.get("scale", 1.0))
        item.setPos(d.get("x", 0), d.get("y", 0))
        return item


class TileDrag(QObject):
    """Перетаскивание плиток: за курсором едет копия, перестановка — при отпускании."""
    def __init__(self, drop, parent=None):
        super().__init__(parent)
        self.drop = drop
        self.start, self.dragging, self.ghost = None, False, None

    def eventFilter(self, obj, event):
        t = event.type()
        if t == QEvent.Type.MouseButtonPress and event.button() == Qt.MouseButton.LeftButton:
            self.start, self.dragging = event.globalPosition().toPoint(), False
            self.pressed_at = time.monotonic()
        elif t == QEvent.Type.MouseMove and self.start is not None:
            pos = event.globalPosition().toPoint()
            if not self.dragging and (pos - self.start).manhattanLength() > QApplication.startDragDistance():
                self.dragging = True
                self.ghost = QLabel(obj.window())
                self.ghost.setAttribute(Qt.WidgetAttribute.WA_TransparentForMouseEvents)
                self.ghost.setPixmap(obj.grab())
                self.ghost.adjustSize()
                obj.setDown(False)
                self.ghost.show()
                self.ghost.raise_()
            if self.dragging:
                self.ghost.move(obj.window().mapFromGlobal(pos) - self.ghost.rect().center())
                return True
        elif t == QEvent.Type.MouseButtonRelease and self.start is not None:
            self.start = None
            if self.dragging:
                self.dragging = False
                obj.setDown(False)
                self.ghost.deleteLater()
                self.ghost = None
                pos = event.globalPosition().toPoint()
                QTimer.singleShot(0, lambda: self.drop(obj, pos))
                return True   # перетаскивание — не клик
            menu = getattr(obj, "hold_menu", None)
            if menu is not None and time.monotonic() - self.pressed_at >= 0.45:
                obj.setDown(False)
                menu.exec(obj.mapToGlobal(obj.rect().bottomLeft()))
                return True
        return False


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
                bolt = QGraphicsPathItem(bolt_path(14, y + 6, 4.8))
                bolt.setBrush(QBrush(QColor(20, 20, 20)))
                bolt.setPen(QPen(Qt.PenStyle.NoPen))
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
        self.setBackgroundBrush(QBrush(QColor(245, 245, 247)))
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
        self.cursor_scene_pos = None
        self.frame_callback = None   # не None -> пользователь обводит рамку
        self._frame_item = None
        self._frame_start = None

    def start_frame(self, callback):
        self.cancel_frame()
        self.frame_callback = callback
        self.setDragMode(QGraphicsView.DragMode.NoDrag)
        self.viewport().setCursor(Qt.CursorShape.CrossCursor)

    def cancel_frame(self):
        if self._frame_item is not None:
            self.scene().removeItem(self._frame_item)
        self._frame_item = self._frame_start = self.frame_callback = None
        self.viewport().unsetCursor()
        if self.current_tool == "select":
            self.setDragMode(QGraphicsView.DragMode.RubberBandDrag)

    def place_panel(self, pos: QPointF):
        """Ставит ЩР (или розетку шуко) в точку pos."""
        mw, sc, ctype = self.mw(), self.scene(), self.current_cable_type
        schuko = ctype == "schuko"
        size = (PANEL_SIZE // 2 if schuko else PANEL_SIZE) * mw.element_scale
        rect = QRectF(pos.x() - size / 2, pos.y() - size / 2, size, size)
        is_pass = not schuko and mw.pass_through
        num = "" if schuko or is_pass else sc.get_next_panel_number(ctype)
        panel = PanelRect(rect, ctype, False, num, is_pass)
        sc.addItem(panel)
        self.item_added.emit(panel)

    def start_segment(self, pos: QPointF):
        self.temp_item = CableLine(pos, pos, self.current_cable_type,
                                   self.scene().scale_px_per_m, number=0, show_label=False)
        self.scene().addItem(self.temp_item)
        self.drawing = True
        self.start_point = pos
        self.setFocus()

    def commit_segment(self, pos: QPointF, with_panel=False):
        """Заканчивает отрезок в pos и сразу начинает следующий."""
        line = self.temp_item.line()
        if QLineF(line.p1(), pos).length() >= 6:
            line.setP2(pos)
            self.temp_item.setLine(line)
            self.item_added.emit(self.temp_item)
        else:
            if not with_panel:
                return            # повторный клик в ту же точку
            self.scene().removeItem(self.temp_item)
        self.temp_item = None
        if with_panel:
            self.place_panel(pos)
        self.mw().renumber_all_panels()
        self.mw().refresh_cable_list()
        self.start_segment(pos)

    def cancel_line(self):
        """Esc: прервать построение, уже поставленные отрезки остаются."""
        if isinstance(self.temp_item, CableLine):
            self.scene().removeItem(self.temp_item)
            self.temp_item = None
            self.drawing = False
            self.start_point = None

    def space_pressed(self):
        pos = self.cursor_scene_pos
        if pos is None:
            return
        if self.drawing and isinstance(self.temp_item, CableLine):
            self.commit_segment(pos, with_panel=True)
        else:
            self.place_panel(pos)
            self.mw().renumber_all_panels()
            self.mw().refresh_cable_list()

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
        tools = [
            ("select", "Выбор"),
            ("cable", "Кабель"),
            ("panel", "ЩР"),
            ("pants", "Штаны"),
            ("channel", "КК"),
            ("power", "Питание"),
            ("callout", "Стрелка с текстом"),
            ("text", "Текст"),
        ]
        for key, label in tools:
            act = menu.addAction(label)
            act.setCheckable(True)
            if self.current_tool == key:
                act.setChecked(True)
            act.triggered.connect(lambda checked=False, k=key: self._menu_set_tool(k))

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
        self.cursor_scene_pos = scene_pos
        if self.frame_callback:
            self._frame_start = scene_pos
            pen = QPen(QColor(0, 122, 255), 2, Qt.PenStyle.DashLine)
            pen.setCosmetic(True)
            self._frame_item = self.scene().addRect(QRectF(scene_pos, scene_pos), pen)
            self._frame_item.setZValue(200)
            return
        if self.scale_mode:
            self.point_clicked.emit(scene_pos)
            return

        # Ctrl+ЛКМ — сразу режим выбора, объект можно двигать
        if event.modifiers() & Qt.KeyboardModifier.ControlModifier:
            item = self.scene().itemAt(scene_pos, self.transform())
            while item and item.parentItem():
                if isinstance(item, (CableLine, PanelRect, PantsItem, PowerPoint,
                                     TextAnnotation, LegendItem, ChannelItem, EndCap, CalloutItem, ImageItem)):
                    break
                item = item.parentItem()
            if hasattr(self.mw(), "set_tool"):
                self.mw().set_tool("select")
            if hasattr(self.mw(), "tool_actions") and "select" in self.mw().tool_actions:
                self.mw().tool_actions["select"].setChecked(True)
            self.setDragMode(QGraphicsView.DragMode.RubberBandDrag)
            self.scene().clearSelection()
            if item and isinstance(item, (CableLine, PanelRect, PantsItem, PowerPoint,
                                          TextAnnotation, LegendItem, ChannelItem, EndCap, CalloutItem, ImageItem)):
                item.setSelected(True)
            super().mousePressEvent(event)
            return

        # Shift + ЛКМ — рисовать кабель при любом инструменте
        # идёт построение линии: клик задаёт конец отрезка, от него тянется следующий
        if (event.button() == Qt.MouseButton.LeftButton and self.drawing
                and isinstance(self.temp_item, CableLine)):
            self.commit_segment(scene_pos)
            return
        shift = bool(event.modifiers() & Qt.KeyboardModifier.ShiftModifier)
        tool = "cable" if shift else self.current_tool
        if tool == "select":
            super().mousePressEvent(event)
            return

        if tool == "channel":
            under = self.scene().itemAt(scene_pos, self.transform())
            if isinstance(under, ChannelItem) and under.edges_at(under.mapFromScene(scene_pos)):
                super().mousePressEvent(event)
                return

        self.drawing = True
        self.start_point = scene_pos
        sc = self.scene()

        if tool == "callout":
            self.drawing = True
            self.temp_item = CalloutItem(scene_pos, scene_pos)
            sc.addItem(self.temp_item)

        elif tool == "cable":
            self.temp_item = CableLine(
                scene_pos, scene_pos, self.current_cable_type,
                sc.scale_px_per_m, number=0, show_label=False
            )
            sc.addItem(self.temp_item)
            self.setFocus()
        elif tool == "panel":
            self.drawing = False
            self.place_panel(scene_pos)
            self.mw().renumber_all_panels()
            self.mw().refresh_cable_list()
        elif tool == "pants":
            self.temp_item = PantsItem(scene_pos, self.current_cable_type, size=int(PANEL_SIZE * 1.05))
            sc.addItem(self.temp_item)
            self.drawing = False
            self.item_added.emit(self.temp_item)
            self.temp_item = None
            if hasattr(self.mw(), "refresh_cable_list"):
                self.mw().refresh_cable_list()
        elif tool == "channel":
            rect = QRectF(scene_pos.x(), scene_pos.y(), 2, 2)
            kind = getattr(self.mw(), "kk_kind", "outdoor")
            self.temp_item = ChannelItem(rect, kind=kind)
            sc.addItem(self.temp_item)
        elif tool == "power":
            self.temp_item = PowerPoint(scene_pos, radius=10)
            sc.addItem(self.temp_item)
            self.drawing = False
            self.item_added.emit(self.temp_item)
            self.temp_item = None
            if hasattr(self.mw(), "refresh_cable_list"):
                self.mw().refresh_cable_list()
        elif tool == "text":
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
        self.cursor_scene_pos = scene_pos
        if self._frame_item is not None:
            self._frame_item.setRect(QRectF(self._frame_start, scene_pos).normalized())
            return
        if not self.drawing or self.temp_item is None:
            super().mouseMoveEvent(event)
            return
        if isinstance(self.temp_item, CalloutItem):
            self.temp_item.tail = QPointF(scene_pos)
            self.temp_item.rebuild()
            return
        if isinstance(self.temp_item, CableLine):
            line = self.temp_item.line()
            line.setP2(scene_pos)
            self.temp_item.setLine(line)
        elif isinstance(self.temp_item, ChannelItem):
            rect = QRectF(self.start_point, scene_pos).normalized()
            if rect.width() >= rect.height() and rect.height() < 12:
                rect.setTop(self.start_point.y() - 6)
                rect.setHeight(12)
            elif rect.width() < 12:
                rect.setLeft(self.start_point.x() - 6)
                rect.setWidth(12)
            self.temp_item.setRect(rect)

    def mouseReleaseEvent(self, event):
        if event.button() == Qt.MouseButton.MiddleButton:
            self._panning = False
            self._pan_last = None
            self.unsetCursor()
            return
        if event.button() == Qt.MouseButton.LeftButton and self._frame_item is not None:
            rect, done = self._frame_item.rect(), self.frame_callback
            self.cancel_frame()
            if rect.width() > 5 and rect.height() > 5:
                done(rect)
            return
        if (event.button() == Qt.MouseButton.LeftButton and self.drawing
                and isinstance(self.temp_item, CalloutItem)):
            item, self.temp_item, self.drawing = self.temp_item, None, False
            self.mw().finish_callout(item)
            return
        if event.button() != Qt.MouseButton.LeftButton or not self.drawing:
            super().mouseReleaseEvent(event)
            return
        if isinstance(self.temp_item, CableLine):
            # протянули с зажатой кнопкой — отрезок готов; просто клик — ждём конец
            self.commit_segment(self.mapToScene(event.position().toPoint()))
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
                if max(r.width(), r.height()) <= 12:   # просто клик
                    self.scene().removeItem(self.temp_item)
                else:
                    self.item_added.emit(self.temp_item)
            self.temp_item = None
        self.start_point = None
        if hasattr(self.mw(), "refresh_cable_list"):
            self.mw().refresh_cable_list()

    def mouseDoubleClickEvent(self, event):
        if self.drawing and isinstance(self.temp_item, CableLine):
            self.mousePressEvent(event)   # быстрые клики не теряются
            return
        if event.button() == Qt.MouseButton.LeftButton and self.current_tool == "select":
            scene_pos = self.mapToScene(event.position().toPoint())
            item = self.scene().itemAt(scene_pos, self.transform())
            target = None
            if isinstance(item, PanelRect) and not item.is_channel:
                target = item
            elif isinstance(item, QGraphicsTextItem) and isinstance(item.parentItem(), PanelRect):
                target = item.parentItem()
            elif isinstance(item, CalloutItem) or (item and isinstance(item.parentItem(), CalloutItem)):
                self.mw().edit_callout(item if isinstance(item, CalloutItem) else item.parentItem())
                return
            elif isinstance(item, TextAnnotation):
                if hasattr(self.mw(), "edit_text"):
                    self.mw().edit_text(item)
                return
            if target:
                self.mw().edit_panel_number(target)
                return
        super().mouseDoubleClickEvent(event)

    def keyPressEvent(self, event):
        # Выбор цвета клавишами 1–7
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
                        if it is not self.scene().background_item]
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
            self.cancel_frame()
            self.cancel_line()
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
        r, g, b = color.red(), color.green(), color.blue()
        if key == "schuko":
            r, g, b = 110, 110, 118   # чёрный не виден на тёмном фоне
        light = (r * 299 + g * 587 + b * 114) / 1000 > 140
        text = "#000000" if light else "#FFFFFF"

        def glass(top, bottom):
            return (f"qlineargradient(x1:0, y1:0, x2:0, y2:1, stop:0 rgba({r},{g},{b},{top}),"
                    f" stop:1 rgba({r},{g},{b},{bottom}))")

        self.setStyleSheet(f"""
            QPushButton {{ background: {glass(235, 165)}; color: {text};
                border: 1px solid rgba(255,255,255,70); border-radius: 15px;
                font-weight: 600; padding: 6px 14px; margin: 1px; min-height: 18px; }}
            QPushButton:hover {{ background: {glass(255, 200)}; }}
            QPushButton:checked {{ border: 2px solid #FFFFFF; background: {glass(255, 225)}; }}
        """)


# ==================== Диалог текста ====================

TEXT_COLORS = (
    ("Чёрный", "#000000"), ("Красный", "#E00000"), ("Оранжевый", "#FF8C00"),
    ("Жёлтый", "#FFC000"), ("Зелёный", "#00A000"), ("Синий", "#0066FF"),
    ("Фиолетовый", "#8000C0"), ("Серый", "#808080"), ("Белый", "#FFFFFF"),
)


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

        self.color = QColor(item.text_color) if item else QColor("#000000")
        swatches = QHBoxLayout()
        self.color_group = QButtonGroup(self)
        for title, code in TEXT_COLORS:
            b = QPushButton()
            b.setCheckable(True)
            b.setToolTip(title)
            b.setFixedSize(28, 28)
            b.setStyleSheet(
                f"QPushButton {{ background: {code}; border: 1px solid #999999;"
                f" border-radius: 6px; padding: 0; }}"
                f"QPushButton:hover {{ background: {code}; }}"
                f"QPushButton:checked {{ border: 3px solid #007AFF; }}")
            b.setChecked(QColor(code) == self.color)
            b.clicked.connect(lambda _=False, c=code: setattr(self, "color", QColor(c)))
            self.color_group.addButton(b)
            swatches.addWidget(b)
        swatches.addStretch()
        layout.addRow("Цвет:", swatches)

        hint = QLabel("Шрифт: Times New Roman")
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
            "color": self.color,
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
        hrow = QHBoxLayout(header)
        hrow.setContentsMargins(12, 8, 12, 8)
        hrow.setSpacing(10)
        hrow.addWidget(QLabel("Мероприятие:"))
        self.event_name_edit = QLineEdit()
        self.event_name_edit.setPlaceholderText("Например: Гаражная распродажа")
        self.event_name_edit.setMinimumWidth(220)
        hrow.addWidget(self.event_name_edit, 2)
        hrow.addWidget(QLabel("Место:"))
        self.event_place_edit = QLineEdit()
        hrow.addWidget(self.event_place_edit, 1)
        hrow.addWidget(QLabel("Заказчик:"))
        self.customer_edit = QLineEdit()
        hrow.addWidget(self.customer_edit, 1)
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
        hrow.addWidget(self.scale_el_label)
        btn_scale_plus = QPushButton("+")
        btn_scale_plus.setFixedWidth(32)
        btn_scale_plus.clicked.connect(lambda: self.change_element_scale(1.1))
        hrow.addWidget(btn_scale_plus)
        central_layout.addWidget(header)
        central_layout.addWidget(self.view, 1)
        self.setCentralWidget(central)

        self.image_path = None
        self.project_path = None
        self.type_chips = {}
        self.undo_stack = QUndoStack(self)
        self._clipboard = []
        self._dirty = False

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

        # Пробел — ЩР под курсором; в полях ввода работает как обычный пробел
        QApplication.instance().installEventFilter(self)

        self._autosave_timer = QTimer(self)
        self._autosave_timer.setInterval(AUTOSAVE_INTERVAL_MS)
        self._autosave_timer.timeout.connect(self._autosave)
        self._autosave_timer.start()

        self.statusBar().showMessage(
            "План → масштаб → рисуйте | 1–7 цвет | Ctrl+клик выбор | Ctrl+C/V копирование"
        )

    def closeEvent(self, event):
        if not self._dirty and self.undo_stack.count() == 0:
            event.accept()
            return
        box = QMessageBox(self)
        box.setWindowTitle("Выход")
        box.setText("Сохранить проект перед выходом?")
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

    def _create_toolbar(self):
        tb = QToolBar("Инструменты")
        self.main_toolbar = tb
        tb.setIconSize(QSize(20, 20))
        tb.setMovable(False)
        self.addToolBar(tb)

        # ── Файл: открыть / сохранить как / фон ──
        file_btn = QPushButton("Файл")
        file_btn.setToolTip("Открыть, сохранить, фон, экспорт")
        file_menu = QMenu(file_btn)
        file_menu.addAction("Открыть план (картинка / PDF)", self.open_image)
        file_menu.addAction("Открыть проект (.cableproj)", self.load_project)
        file_menu.addAction("Вставить картинку из буфера (Ctrl+V)", self.paste_image_menu)
        file_menu.addSeparator()
        save_as = file_menu.addMenu("Сохранить как")
        save_as.addAction("Как проект (.cableproj)", self.save_project)
        save_as.addAction("Как картинку (PNG)", self.export_png)
        save_as.addAction("Как PDF", self.export_pdf)
        file_menu.addAction("Сохранить проект", self.save_project)
        file_menu.addSeparator()
        bg_menu = file_menu.addMenu("Фон")
        bg_menu.addAction("Загрузить", self.open_image)
        bg_menu.addAction("Повернуть 90°", self.rotate_background)
        bg_menu.addAction("Масштаб (калибровка)", self.start_scale_calibration)
        bg_menu.addSeparator()
        bg_menu.addAction("Удалить", self.remove_background)
        bg_menu.addAction("Вернуть", self.restore_background)
        file_btn.clicked.connect(
            lambda: file_menu.exec(file_btn.mapToGlobal(file_btn.rect().bottomLeft())))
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
            ("callout", "Стрелка", "Выносная стрелка с текстом: тяните от объекта к подписи"),
            ("text", "Т", "Добавить текст (Times New Roman)"),
        ]
        self.tool_actions = {}
        for key, label, tip in tools:
            a = QAction(label, self)
            a.setCheckable(True)
            a.setToolTip(tip)
            a.triggered.connect(lambda checked, k=key: self.set_tool(k))
            self.tool_group.addAction(a)
            if key not in ("channel", "panel"):
                tb.addAction(a)
            self.tool_actions[key] = a
        self.tool_actions["select"].setChecked(True)
        self.act_select = self.tool_actions["select"]

        # КК — выпадающая кнопка с выбором типа
        self.kk_kind = "outdoor"
        self.kk_button = QToolButton()
        self.kk_button.setCheckable(True)
        kk_menu = QMenu(self.kk_button)
        for kind, title in (("outdoor", "Уличный"), ("office", "Офисный")):
            kk_menu.addAction(title, lambda k=kind: self.choose_channel(k))
        self.kk_button.hold_menu = kk_menu
        self.kk_button.clicked.connect(lambda: self.choose_channel("outdoor"))
        self.kk_button.setToolTip("Клик — уличный КК; нажать и удерживать — выбор")
        self.kk_button.setText("КК")
        self.tool_actions["channel"].toggled.connect(self.kk_button.setChecked)
        self.kk_action = tb.insertWidget(self.tool_actions["power"], self.kk_button)

        # ЩР — клик: обычный; удерживать: выбор
        self.pass_through = False
        self.panel_button = QToolButton()
        self.panel_button.setCheckable(True)
        self.panel_button.setText("ЩР")
        self.panel_button.setToolTip("Клик — ЩР; нажать и удерживать — проходной")
        panel_menu = QMenu(self.panel_button)
        panel_menu.addAction("ЩР", lambda: self.set_panel_kind(False))
        panel_menu.addAction("Проходной ЩР", lambda: self.set_panel_kind(True))
        self.panel_button.hold_menu = panel_menu
        self.panel_button.clicked.connect(lambda: self.set_panel_kind(False))
        self.tool_actions["panel"].toggled.connect(self.panel_button.setChecked)
        pants = self.tool_actions["pants"]
        self.panel_action = tb.insertWidget(pants, self.panel_button)
        tb.widgetForAction(self.tool_actions["text"]).setObjectName("bigT")

        tb.addSeparator()
        act_scale = QAction("Масштаб", self)
        act_scale.setToolTip("Калибровка: две точки + длина в метрах")
        act_scale.triggered.connect(self.start_scale_calibration)
        tb.addAction(act_scale)

        act_legend = QAction("Легенда", self)
        act_legend.triggered.connect(self.add_legend)
        tb.addAction(act_legend)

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

        act_zoom_in = QAction("＋", self)
        act_zoom_in.setToolTip("Увеличить")
        act_zoom_in.triggered.connect(lambda: self.view.scale(1.25, 1.25))
        tb.addAction(act_zoom_in)

        act_zoom_out = QAction("－", self)
        act_zoom_out.setToolTip("Уменьшить")
        act_zoom_out.triggered.connect(lambda: self.view.scale(0.8, 0.8))
        tb.addAction(act_zoom_out)

        act_undo = QAction("Отмена", self)
        act_undo.setToolTip("Ctrl+Z")
        act_undo.triggered.connect(self._undo)
        tb.addAction(act_undo)

    def choose_channel(self, kind: str):
        self.kk_kind = kind
        self.kk_button.setText("КК" if kind == "outdoor" else "КК офис")
        self.tool_actions["channel"].setChecked(True)
        self.kk_button.setChecked(True)
        self.set_tool("channel")

    def _create_type_bar(self):
        """Панель цветных плашек в рамках (iOS)"""
        bar = QToolBar("Тип кабеля / ЩР")
        bar.setMovable(False)
        self.addToolBarBreak()  # цвета отдельной строкой, чтобы кнопки не прятались
        self.addToolBar(Qt.ToolBarArea.TopToolBarArea, bar)

        frame = QFrame()
        row = QHBoxLayout(frame)
        row.setContentsMargins(8, 4, 8, 4)
        row.setSpacing(6)
        self.chip_row = row

        lbl = QLabel("Тип (1–7)")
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
        if isinstance(self.view.temp_item, CableLine):
            self.view.temp_item.set_cable_type(key)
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

    def eventFilter(self, obj, event):
        if (event.type() == QEvent.Type.KeyPress and event.key() == Qt.Key.Key_Space
                and not event.isAutoRepeat()
                and QApplication.activeModalWidget() is None
                and (self.view.drawing or self.view.viewport().underMouse())):
            self.view.space_pressed()
            return True
        if (event.type() == QEvent.Type.KeyPress
                and event.modifiers() == Qt.KeyboardModifier.ControlModifier
                and (event.key() == Qt.Key.Key_A or event.nativeVirtualKey() == 0x41)
                and QApplication.activeModalWidget() is None
                and not isinstance(QApplication.focusWidget(), (QLineEdit, QAbstractSpinBox))):
            self.select_all()
            return True
        if (event.type() == QEvent.Type.KeyPress and event.key() == Qt.Key.Key_Escape
                and self.view.drawing):
            self.view.cancel_line()
            return True
        if (event.type() == QEvent.Type.MouseButtonPress and isinstance(obj, QAbstractButton)
                and not isinstance(obj, TypeChip)):
            self.view.cancel_line()
        if (event.type() == QEvent.Type.KeyPress
                and event.modifiers() == Qt.KeyboardModifier.ControlModifier
                and (event.key() == Qt.Key.Key_V or event.nativeVirtualKey() == 0x56)
                and QApplication.activeModalWidget() is None
                and not isinstance(QApplication.focusWidget(), (QLineEdit, QAbstractSpinBox))):
            self.paste_clipboard()
            return True
        return super().eventFilter(obj, event)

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
        self.cable_list = QListWidget()
        self.cable_list.hide()
        self.summary_label = QLabel("")
        self.summary_label.setObjectName("summary")
        self.summary_label.setTextFormat(Qt.TextFormat.RichText)
        self.summary_label.setWordWrap(True)
        self.summary_label.setAlignment(Qt.AlignmentFlag.AlignTop)
        scroll = QScrollArea()
        scroll.setWidgetResizable(True)
        scroll.setWidget(self.summary_label)
        self.summary_dock = QDockWidget("Оборудование", self)
        self.summary_dock.setWidget(scroll)
        self.summary_dock.setMinimumWidth(230)
        self.addDockWidget(Qt.DockWidgetArea.RightDockWidgetArea, self.summary_dock)
        toggle = self.summary_dock.toggleViewAction()
        toggle.setText("Сводка")
        toggle.setToolTip("Показать / скрыть список оборудования справа (F2)")
        toggle.setShortcut(QKeySequence("F2"))
        self.main_toolbar.addAction(toggle)
        self.act_numbering = QAction("Нумерация", self)
        self.act_numbering.setCheckable(True)
        self.act_numbering.setToolTip("Показывать / скрывать номера линий")
        self.act_numbering.toggled.connect(self.set_numbering)
        self.main_toolbar.addAction(self.act_numbering)
        self._make_tiles_movable()
        self.refresh_cable_list()
        self._dirty = False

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

    def finish_callout(self, item):
        """Стрелка протянута — спросить подпись."""
        if QLineF(item.tip, item.tail).length() < 12 or not self.edit_callout(item, new=True):
            self.scene.removeItem(item)
            return
        self.view.item_added.emit(item)

    def edit_callout(self, item, new=False) -> bool:
        dlg = TextFormatDialog(self)
        dlg.edit.setText(item.text or "Текст")
        dlg.edit.selectAll()
        dlg.color = QColor(item.color)
        for b, (_, code) in zip(dlg.color_group.buttons(), TEXT_COLORS):
            b.setChecked(QColor(code) == item.color)
        if not dlg.exec():
            return False
        opts = dlg.values()
        item.text, item.color, item.font_size = opts["text"], opts["color"], opts["font_size"]
        item.rebuild()
        if not new:
            self._dirty = True
        return True

    def set_numbering(self, on: bool):
        CableLine.numbering = on
        self.refresh_cable_list()

    def select_all(self):
        self.set_tool("select")
        self.tool_actions["select"].setChecked(True)
        for it in self.scene.items():
            if it.flags() & QGraphicsItem.GraphicsItemFlag.ItemIsSelectable:
                it.setSelected(True)

    def set_panel_kind(self, passing: bool):
        self.pass_through = passing
        self.panel_button.setText("Проходной ЩР" if passing else "ЩР")
        self.tool_actions["panel"].setChecked(True)
        self.panel_button.setChecked(True)
        self.set_tool("panel")

    def _make_tiles_movable(self):
        """Плитки верхней панели и цвета можно менять местами; порядок запоминается."""
        self._settings = QSettings("PowerUp", "CablePlanner")
        tb, row = self.main_toolbar, self.chip_row
        names = {a: (a.text() or "") for a in tb.actions()}
        names[self.kk_action], names[self.panel_action] = "КК", "ЩР"
        names[next(a for a in tb.actions() if not a.isSeparator())] = "Файл"
        for a, name in names.items():
            a.setObjectName(name)

        def tools():
            return ["|" if a.isSeparator() else a.objectName() for a in tb.actions()]

        def chips():
            return sorted(self.type_chips, key=lambda k: row.indexOf(self.type_chips[k]))

        def save():
            self._settings.setValue("tools2", tools())
            self._settings.setValue("chips", chips())

        def arrange(order):
            pool = {}
            for a in tb.actions():
                pool.setdefault("|" if a.isSeparator() else a.objectName(), []).append(a)
            for a in tb.actions():
                tb.removeAction(a)
            for name in order:
                tb.addAction(pool[name].pop(0))
            hook()

        def hook():
            # после перестановки Qt создаёт кнопки заново — вернуть перетаскивание и стиль «Т»
            for a in tb.actions():
                w = tb.widgetForAction(a)
                if isinstance(w, QAbstractButton):
                    w.installEventFilter(self._tool_drag)
                    if a is self.tool_actions["text"]:
                        w.setObjectName("bigT")
                        w.style().unpolish(w)
                        w.style().polish(w)

        def drop_tool(button, pos):
            source = next(a for a in tb.actions() if tb.widgetForAction(a) is button)
            x = tb.mapFromGlobal(pos).x()
            before = None          # правее всех — в самый конец
            for a in tb.actions():
                w = tb.widgetForAction(a)
                if a is source or a.isSeparator() or w is None or not w.isVisible():
                    continue
                if x < w.geometry().center().x():
                    before = a
                    break
            tb.removeAction(source)
            tb.insertAction(before, source)
            hook()
            save()

        def drop_chip(button, pos):
            x = button.parentWidget().mapFromGlobal(pos).x()
            others = [self.type_chips[k] for k in chips() if self.type_chips[k] is not button]
            index = sum(1 for o in others if o.geometry().center().x() < x)
            row.removeWidget(button)
            row.insertWidget(1 + index, button)   # 0 — подпись «Тип»
            save()

        self._tool_drag = TileDrag(drop_tool, self)
        self._chip_drag = TileDrag(drop_chip, self)

        # восстановить сохранённый порядок
        saved = list(self._settings.value("tools2") or [])
        if sorted(saved) == sorted(tools()):
            arrange(saved)
        for i, key in enumerate(self._settings.value("chips") or []):
            if key in self.type_chips:
                row.insertWidget(1 + i, self.type_chips[key])

        hook()
        for chip in self.type_chips.values():
            chip.installEventFilter(self._chip_drag)

    def set_tool(self, tool):
        self.view.cancel_line()
        self.view.current_tool = tool
        self.view.scale_mode = False
        if tool == "select":
            self.view.setDragMode(QGraphicsView.DragMode.RubberBandDrag)
        else:
            self.view.setDragMode(QGraphicsView.DragMode.NoDrag)
        names = {
            "select": "Выбор", "cable": "Кабель", "panel": "ЩР",
            "pants": "Штаны", "channel": "КК", "power": "Точка питания",
            "text": "Текст", "callout": "Стрелка с текстом",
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
            "Удалить загруженную картинку / PDF?\n(Можно вернуть кнопкой «Фон»)",
            QMessageBox.StandardButton.Yes | QMessageBox.StandardButton.No
        )
        if reply == QMessageBox.StandardButton.Yes:
            self.scene.clear_background()
            self.statusBar().showMessage("Фон удалён — «Фон» чтобы вернуть")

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
        panel_pts += [it.center_point() for it in self.scene.items()
                      if isinstance(it, PantsItem)]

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
                        f"{info.get('full', run['type'])}: {m} м",
                        info.get("color", QColor(0, 0, 0)), None
                    ))
            info = CABLE_TYPES.get(panel.panel_type, {})
            if panel.panel_type == "schuko":
                rows.append((
                    "panel",
                    "Шуко",
                    info.get("color", QColor(0, 0, 0)), panel
                ))
            else:
                num = panel.number or "—"
                rows.append((
                    "panel",
                    f"ЩР №{num} ({info.get('name', '')})",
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
                f"{info.get('full', run['type'])}: {m} м",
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
            lw.setForeground(QColor(0, 0, 0))
            lw.setData(Qt.ItemDataRole.UserRole, scene_item)
            self.cable_list.addItem(lw)

        # Шуко — только общая длина
        if schuko_len > 0.05:
            m = round_meters(schuko_len)
            lw = QListWidgetItem(f"Шуко (всего): {m} м")
            lw.setForeground(QColor(0, 0, 0))
            lw.setData(Qt.ItemDataRole.UserRole, None)
            self.cable_list.addItem(lw)

        for key in TYPE_ORDER:
            cnt = pants_counts.get(key, 0)
            if cnt <= 0:
                continue
            info = CABLE_TYPES.get(key, {})
            lw = QListWidgetItem(f"Штаны {info.get('name', key)}: {cnt} шт")
            lw.setForeground(QColor(0, 0, 0))
            first = next((p for p in pants_items if p.panel_type == key), None)
            lw.setData(Qt.ItemDataRole.UserRole, first)
            self.cable_list.addItem(lw)

        for item, length in channel_items:
            lw = QListWidgetItem(f"КК (канал): {round_meters(length)} м")
            lw.setForeground(QColor(0, 0, 0))
            lw.setData(Qt.ItemDataRole.UserRole, item)
            self.cable_list.addItem(lw)

        # сводка справа: цвет, название, количество
        meters = defaultdict(float)
        for run in runs:
            meters[run["type"]] += run["length"]
        rows = []

        def add(color, text):
            if color.lightness() < 60:        # чёрный шуко не виден на тёмном фоне
                color = QColor("#8E8E93")
            rows.append(f'<p><span style="color:{color.name()}; font-size:18px;">■</span> '
                        f'{text}</p>')

        for key in TYPE_ORDER:
            info = CABLE_TYPES[key]
            m = round_meters(meters.get(key, 0))
            if m:
                add(info["color"], f'{info["full"]}: <b>{m} м</b> {reserve_text(m)}')
            if panel_counts.get(key):
                title = PANEL_TITLES.get(key, f'ЩР {info["name"]}')
                add(info["color"], f'{title}: <b>{panel_counts[key]} шт</b>')
            if pants_counts.get(key):
                add(info["color"], f'Штаны {info["name"]}: <b>{pants_counts[key]} шт</b>')
        pink = QColor("#FF4FA3")
        for kind, title, color in (("outdoor", "КК уличный", pink),
                                   ("office", "КК офисный", pink)):
            m = round_meters(sum(ln for it, ln in channel_items if it.kind == kind))
            if m:
                add(color, f'{title}: <b>{m} м</b> {reserve_text(m)}')
        self.summary_label.setText("".join(rows) or "Пока ничего не нарисовано")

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

    def _fill_hex(self, color: QColor) -> str:
        return color.name()[1:].upper()

    def _list_hex(self, key: str) -> str:
        """Заливка строки списка Excel: цвета из таблицы склада, иначе как на схеме."""
        info = CABLE_TYPES.get(key, CABLE_TYPES["32A"])
        return self._fill_hex(QColor(info.get("list_color") or info["color"]))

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
            ws.append(["Оборудование", "Кол-во (запас 7–10%)", "Ед."])
            for c in ws[6]:
                c.font = bold
                c.fill = PatternFill("solid", fgColor="EEEEEE")

            def add_row(name, qty, unit, fill_hex):
                if not qty or qty <= 0:
                    return
                ws.append([name, qty, unit])
                r = ws.max_row
                fill = PatternFill("solid", fgColor=fill_hex)
                if unit == "м":
                    ws.cell(r, 2).number_format = f'0" {reserve_text(qty)}"'
                c = QColor("#" + fill_hex)
                light = c.red() * 0.299 + c.green() * 0.587 + c.blue() * 0.114 > 110
                for col in range(1, 4):
                    cell = ws.cell(r, col)
                    cell.font = black if light else Font(name="Arial", size=11, color="FFFFFF")
                    cell.fill = fill
                    cell.border = thin

            meters_by = defaultdict(float)
            for run in runs:
                meters_by[run["type"]] += run["length"]

            # по амперам: кабель, следом щиты того же номинала
            for key in [k for k in TYPE_ORDER if k != "schuko"]:
                info = CABLE_TYPES[key]
                add_row(info["full"], round_meters(meters_by.get(key, 0)), "м", self._list_hex(key))
                add_row(PANEL_TITLES.get(key, f"ЩР {info['name']}"), panel_counts.get(key, 0),
                        "шт", self._list_hex(key))
                add_row(f"Штаны {info['name']}", pants_counts.get(key, 0), "шт", self._list_hex(key))

            # шуко
            dark = self._fill_hex(CABLE_TYPES["schuko"]["color"])
            add_row("Шуко", round_meters(meters_by.get("schuko", 0)), "м", dark)
            add_row("Переходник SCHUKO", panel_counts.get("schuko", 0), "шт", dark)
            add_row(f"Штаны {CABLE_TYPES['schuko']['name']}", pants_counts.get("schuko", 0), "шт", dark)

            add_row("КК (кабельный канал)", round_meters(channel_len), "м", "FFDC00")
            # огнетушитель — к каждому щиту от 63А
            add_row("Огнетушитель", sum(panel_counts.get(k, 0) for k in ("400A", "125A", "63A")),
                    "шт", "E00000")

            ws.column_dimensions["A"].width = 40
            ws.column_dimensions["B"].width = 22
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
        box.addButton("ОК", QMessageBox.ButtonRole.AcceptRole)
        box.exec()

    def _msg_error(self, title, text):
        box = QMessageBox(self)
        box.setIcon(QMessageBox.Icon.Critical)
        box.setWindowTitle(title)
        box.setText(text)
        box.addButton("ОК", QMessageBox.ButtonRole.AcceptRole)
        box.exec()

    def _estimate_quantities(self) -> dict:
        """Строка шаблона сметы -> количество по схеме."""
        self.refresh_cable_list()
        meters = defaultdict(float)
        for run in getattr(self, "_last_runs", []):
            meters[run["type"]] += run["length"]
        panels = getattr(self, "_last_panel_counts", {})
        channel = defaultdict(float)
        for it in self.scene.items():
            if isinstance(it, ChannelItem):
                side = max(it.rect().width(), it.rect().height())
                kind = getattr(it, "kind", "outdoor")
                channel[kind] += side / max(self.scene.scale_px_per_m, 0.01)

        qty = {row: 0 for row in range(26, 43)}
        # тип кабеля -> строка шаблона (1Ф32А идёт в строку 5х6)
        for key, row in (("400A", 26), ("125A", 28), ("63A", 30), ("32A", 32),
                         ("1ph32A", 32), ("16A", 34), ("schuko", 36)):
            qty[row] += round_meters(meters.get(key, 0))
        qty[27] = panels.get("400A", 0)
        qty[29] = panels.get("125A", 0)
        qty[31] = panels.get("63A", 0)
        qty[33] = sum(panels.get(k, 0) for k in ("32A", "1ph32A"))
        qty[35] = panels.get("16A", 0) + panels.get("schuko", 0)  # переходник SCHUKO
        qty[38] = round_meters(channel.get("outdoor", 0))
        qty[39] = round_meters(channel.get("office", 0))
        return qty

    def _write_estimate(self, path: str):
        """Заполняет шаблон smeta_template.xlsx; оформление и формулы из шаблона."""
        from openpyxl import load_workbook
        wb = load_workbook(Path(__file__).with_name("smeta_template.xlsx"))
        ws = wb.active
        days = max(1, int(self.days_spin.value()))

        ws["E20"] = self.event_name_edit.text()
        ws["E21"] = self.event_place_edit.text()
        ws["E22"] = self.event_date_edit.text()
        ws["E23"] = days
        ws["E24"] = self.customer_edit.text()
        quantities = self._estimate_quantities()
        for row, qty in quantities.items():
            ws.cell(row, 4, qty)                      # D: кол-во
            ws.cell(row, 7, self.period_coeff())      # G: коэффициент
        ws["G47"] = days                              # дежурный — каждый день
        # убрать всё, чего нет на схеме
        self._trim_estimate(ws, {r for r, q in quantities.items() if not q})
        wb.save(path)

    def _trim_estimate(self, ws, drop: set):
        """Удаляет строки шаблона и заново расставляет номера и формулы."""
        def new(row):
            return row - sum(1 for d in drop if d < row)

        merged = [m.bounds for m in ws.merged_cells.ranges if m.min_row >= 26]
        for m in [m for m in ws.merged_cells.ranges if m.min_row >= 26]:
            ws.merged_cells.remove(m)
        heights = {r: ws.row_dimensions[r].height for r in range(26, 58)}
        for row in sorted(drop, reverse=True):
            ws.delete_rows(row)
        for r in range(26, 58):
            ws.row_dimensions[r].height = None
        for r, height in heights.items():
            if r not in drop:
                ws.row_dimensions[new(r)].height = height
        for c1, r1, c2, r2 in merged:
            if r1 not in drop:
                ws.merge_cells(start_row=new(r1), end_row=new(r2),
                               start_column=c1, end_column=c2)

        # (строки раздела в шаблоне, строка подытога)
        sections = ((range(26, 43), 43), (range(46, 49), 49), (range(52, 53), 53))
        for rows, total in sections:
            kept = [new(r) for r in rows if r not in drop]
            for number, r in enumerate(kept, 1):
                ws.cell(r, 1, number)
                price, count = ("E", "D") if rows.start == 26 else ("D", "E")
                ws.cell(r, 6, f"={price}{r}*{count}{r}")
                ws.cell(r, 8, f"={price}{r}*{count}{r}*G{r}")
            ws.cell(new(total), 8,
                    f"=SUM(H{kept[0]}:H{kept[-1]})" if kept else 0)
        ws.cell(new(55), 8, f"=H{new(43)}+H{new(49)}+H{new(53)}")
        ws.cell(new(57), 8, f"=H{new(55)}/0.88")

    def build_estimate(self):
        """Смета по шаблону заказчика."""
        default = str(Path.home() / f"{self.project_basename()} смета.xlsx")
        path, _ = QFileDialog.getSaveFileName(
            self, "Сохранить смету", default, "Excel (*.xlsx);;Все (*)"
        )
        if not path:
            return
        if not path.lower().endswith(".xlsx"):
            path += ".xlsx"
        try:
            self._write_estimate(path)
            self._msg_info("Смета", f"Смета сохранена:\n{path}")
        except Exception as e:
            self._msg_error("Ошибка сметы", str(e))

    def clear_all(self):
        reply = QMessageBox.question(
            self, "Очистить",
            "Удалить все нарисованные элементы?",
            QMessageBox.StandardButton.Yes | QMessageBox.StandardButton.No
        )
        if reply == QMessageBox.StandardButton.Yes:
            to_remove = []
            for item in list(self.scene.items()):
                if item is not self.scene.background_item and item.parentItem() is None:
                    to_remove.append(item)
            if to_remove:
                cmd = RemoveItemsCommand(self.scene, to_remove)
                self.undo_stack.push(cmd)
            self.scene.legend_item = None
            self.scene.next_panel_numbers = {k: 1 for k in TYPE_ORDER if k != "schuko"}
            self.refresh_cable_list()

    def fit_view(self):
        self.view.fitInView(self.scene.sceneRect(), Qt.AspectRatioMode.KeepAspectRatio)

    def _pixmap_to_b64(self, pixmap: QPixmap) -> str:
        ba = QByteArray()
        buf = QBuffer(ba)
        buf.open(QIODevice.OpenModeFlag.WriteOnly)
        pixmap.save(buf, "PNG")
        buf.close()
        return base64.b64encode(bytes(ba.data())).decode("ascii")

    def _b64_to_pixmap(self, b64: str) -> QPixmap:
        try:
            raw = base64.b64decode(b64)
            pix = QPixmap()
            pix.loadFromData(raw, "PNG")
            return pix
        except Exception:
            return QPixmap()

    def _collect_project_data(self):
        data = {
            "version": 6,
            "app_version": APP_VERSION,
            "event_name": self.event_name_edit.text(),
            "event_date": self.event_date_edit.text(),
            "event_place": self.event_place_edit.text(),
            "customer": self.customer_edit.text(),
            "element_scale": self.element_scale,
            "numbering": CableLine.numbering,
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
                                 TextAnnotation, ChannelItem, CalloutItem, ImageItem, EndCap)):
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
                               TextAnnotation, ChannelItem, CalloutItem, ImageItem))
        ]
        if not selected:
            self.statusBar().showMessage("Нечего копировать")
            return
        self._clipboard = [it.to_dict() for it in selected]
        QApplication.clipboard().setText("Cable Planner")  # иначе вставится старая картинка
        self.statusBar().showMessage(f"Скопировано: {len(self._clipboard)}")

    def cut_selected(self):
        self.copy_selected()
        selected = [
            it for it in self.scene.selectedItems()
            if isinstance(it, (CableLine, PanelRect, PantsItem, PowerPoint,
                               TextAnnotation, ChannelItem, CalloutItem, ImageItem, EndCap))
        ]
        if selected:
            cmd = RemoveItemsCommand(self.scene, selected, "Вырезать")
            self.undo_stack.push(cmd)
            self.refresh_cable_list()

    def paste_image(self) -> bool:
        """Вставляет картинку из буфера обмена Windows (или скопированный файл)."""
        clip = QApplication.clipboard()
        images = []
        mime = clip.mimeData()
        if mime is not None and mime.hasUrls():
            images = [QPixmap(u.toLocalFile()) for u in mime.urls() if u.isLocalFile()]
        if not any(not p.isNull() for p in images) and not clip.image().isNull():
            images = [QPixmap.fromImage(clip.image())]
        images = [p for p in images if not p.isNull()]
        if not images:
            return False
        view = self.view
        area = view.mapToScene(view.viewport().rect()).boundingRect()
        pos = view.cursor_scene_pos if view.viewport().underMouse() else area.center()
        for pix in images:
            item = ImageItem(pix)
            item.setScale(min(1.0, area.width() * 0.4 / pix.width(),
                              area.height() * 0.4 / pix.height()))
            item.setPos(pos - QPointF(pix.width(), pix.height()) * item.scale() / 2)
            self.scene.addItem(item)
            view.item_added.emit(item)
        self.statusBar().showMessage("Картинка вставлена. Размер — за правый нижний угол")
        return True

    def paste_image_menu(self):
        if not self.paste_image():
            self._msg_info("Буфер обмена", "В буфере обмена нет картинки")

    def paste_clipboard(self):
        if self.paste_image():
            return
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
            elif t == "image":
                d["x"] += offset
                d["y"] += offset
                item = ImageItem.from_dict(d)
            elif t == "callout":
                for k in ("x1", "y1", "x2", "y2"):
                    d[k] += offset
                item = CalloutItem.from_dict(d)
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
        self.act_numbering.setChecked(bool(data.get("numbering", False)))
        self.event_place_edit.setText(data.get("event_place", ""))
        self.customer_edit.setText(data.get("customer", ""))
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
            elif t == "callout":
                self.scene.addItem(CalloutItem.from_dict(d))
            elif t == "image":
                self.scene.addItem(ImageItem.from_dict(d))
        if "legend_pos" in data:
            self.scene.add_legend(QPointF(data["legend_pos"]["x"], data["legend_pos"]["y"]))
        self.fit_view()
        self.refresh_cable_list()
        self.project_path = path
        self.statusBar().showMessage(f"Загружен: {path}")
        QMessageBox.information(self, "Проект", f"Загружен:\n{path}")

    def _choose_area(self, save):
        """Спрашивает «весь план / рамка» и вызывает save(rect)."""
        box = QMessageBox(self)
        box.setWindowTitle("Что сохранить?")
        box.setText("Сохранить весь план или выделенную рамку?")
        whole = box.addButton("Весь план", QMessageBox.ButtonRole.AcceptRole)
        frame = box.addButton("Указать рамку", QMessageBox.ButtonRole.ActionRole)
        box.addButton("Отмена", QMessageBox.ButtonRole.RejectRole)
        box.exec()
        if box.clickedButton() is whole:
            rect = self.scene.itemsBoundingRect()
            if rect.isEmpty():
                QMessageBox.warning(self, "Экспорт", "Сцена пуста")
                return
            save(rect.adjusted(-10, -10, 10, 10))
        elif box.clickedButton() is frame:
            self.statusBar().showMessage("Обведите мышью нужную область (Esc — отмена)")
            self.view.setFocus()
            self.view.start_frame(save)

    def export_png(self):
        self._choose_area(self._save_png)

    def export_pdf(self):
        self._choose_area(self._save_pdf)

    def _ask_export_path(self, ext: str) -> str:
        path, _ = QFileDialog.getSaveFileName(
            self, f"Экспорт {ext.upper()}",
            str(Path.home() / f"{self.project_basename()}.{ext}"),
            f"{ext.upper()} (*.{ext})"
        )
        if path and not path.lower().endswith("." + ext):
            path += "." + ext
        return path

    def _save_png(self, rect: QRectF):
        path = self._ask_export_path("png")
        if not path:
            return
        self.scene.clearSelection()
        scale = min(2.0, 12000 / max(rect.width(), rect.height()))
        image = QImage(int(rect.width() * scale), int(rect.height() * scale),
                       QImage.Format.Format_ARGB32)
        image.fill(Qt.GlobalColor.white)
        painter = QPainter(image)
        painter.setRenderHint(QPainter.RenderHint.Antialiasing)
        self.scene.render(painter, QRectF(image.rect()), rect)
        painter.end()
        if image.save(path, "PNG"):
            self._msg_info("PNG", f"Сохранено:\n{path}")
        else:
            self._msg_error("PNG", f"Не удалось записать файл:\n{path}")

    def _save_pdf(self, rect: QRectF):
        path = self._ask_export_path("pdf")
        if not path:
            return
        self.scene.clearSelection()
        printer = QPrinter(QPrinter.PrinterMode.HighResolution)
        printer.setOutputFormat(QPrinter.OutputFormat.PdfFormat)
        printer.setOutputFileName(path)
        printer.setPageSize(QPageSize(QPageSize.PageSizeId.A3))
        landscape = rect.width() >= rect.height()
        printer.setPageOrientation(QPageLayout.Orientation.Landscape if landscape
                                   else QPageLayout.Orientation.Portrait)
        printer.setPageMargins(QMarginsF(10, 10, 10, 10), QPageLayout.Unit.Millimeter)
        painter = QPainter(printer)
        if not painter.isActive():
            self._msg_error("PDF", f"Не удалось записать файл:\n{path}")
            return
        painter.setRenderHint(QPainter.RenderHint.Antialiasing)
        page = printer.pageRect(QPrinter.Unit.DevicePixel)
        scale = min(page.width() / rect.width(), page.height() / rect.height())
        w, h = rect.width() * scale, rect.height() * scale
        target = QRectF((page.width() - w) / 2, (page.height() - h) / 2, w, h)
        self.scene.render(painter, target, rect)
        painter.end()
        self._msg_info("PDF", f"Сохранено:\n{path}")


def _glass(top: int, bottom: int, rgb: str = "255,255,255") -> str:
    """Полупрозрачный градиент «под стекло» (настоящего размытия в Qt нет)."""
    return (f"qlineargradient(x1:0, y1:0, x2:0, y2:1,"
            f" stop:0 rgba({rgb},{top}), stop:0.5 rgba({rgb},{(top + bottom) // 2}),"
            f" stop:1 rgba({rgb},{bottom}))")


def apply_dark_theme(app: QApplication):
    """Тёмная тема в духе iPhone со «стеклянными» кнопками."""
    app.setStyle("Fusion")
    translator = QTranslator(app)
    if translator.load("qtbase_ru", QLibraryInfo.path(QLibraryInfo.LibraryPath.TranslationsPath)):
        app.installTranslator(translator)
    hints = app.styleHints()
    if hasattr(hints, "setColorScheme"):  # тёмные заголовки окон
        hints.setColorScheme(Qt.ColorScheme.Dark)
    font = app.font()
    font.setFamilies(["SF Pro Text", "Segoe UI Variable Text", "Segoe UI", "Arial"])
    app.setFont(font)

    pal = QPalette()
    colors = {"Window": "#000000", "Base": "#1C1C1E", "AlternateBase": "#2C2C2E",
              "Button": "#2C2C2E", "ToolTipBase": "#2C2C2E", "WindowText": "#FFFFFF",
              "Text": "#FFFFFF", "ButtonText": "#FFFFFF", "ToolTipText": "#FFFFFF",
              "Highlight": "#0A84FF", "HighlightedText": "#FFFFFF",
              "PlaceholderText": "#8E8E93"}
    for role, code in colors.items():
        pal.setColor(getattr(QPalette.ColorRole, role), QColor(code))
    app.setPalette(pal)

    button, hover = _glass(52, 18), _glass(78, 34)
    accent = _glass(255, 190, "10,132,255")
    app.setStyleSheet(f"""
        QDialog, QMessageBox, QInputDialog {{ background: #16161C; }}
        QMainWindow {{ background: qlineargradient(x1:0, y1:0, x2:1, y2:1,
            stop:0 #16233F, stop:0.45 #07070B, stop:1 #24143A); }}
        QLabel, QCheckBox {{ color: #FFFFFF; background: transparent; }}
        QToolBar {{ background: {_glass(34, 12)}; spacing: 1px; padding: 4px 4px; margin: 4px 4px;
            border: 1px solid rgba(255,255,255,42); border-top-color: rgba(255,255,255,100);
            border-radius: 18px; }}
        QToolBar QFrame {{ background: transparent; border: none; }}
        QToolButton#bigT {{ font-size: 21px; font-weight: 900; padding: 2px 14px; min-height: 28px; }}
        QToolBar::separator {{ background: rgba(255,255,255,40); width: 1px; margin: 6px 4px; }}
        QPushButton, QToolBar QToolButton {{ background: {button}; color: #FFFFFF;
            border: 1px solid rgba(255,255,255,56); border-top-color: rgba(255,255,255,110);
            border-radius: 15px; padding: 7px 9px; min-height: 18px; }}
        QToolBar QToolButton, QToolBar QPushButton {{ padding: 6px 4px; font-size: 12px; margin: 0px; }}
        QPushButton:hover, QToolBar QToolButton:hover {{ background: {hover}; }}
        QPushButton:pressed, QToolBar QToolButton:pressed {{ background: {_glass(30, 12)}; }}
        QToolBar QToolButton:checked, QPushButton:default {{ background: {accent};
            border-color: rgba(255,255,255,110); }}
        QPushButton::menu-indicator, QToolButton::menu-indicator {{ image: none; width: 0; }}
        QLineEdit, QSpinBox, QDoubleSpinBox, QComboBox {{ background: rgba(255,255,255,22);
            color: #FFFFFF; border: 1px solid rgba(255,255,255,38); border-radius: 10px;
            padding: 5px 8px; }}
        QLineEdit:focus, QSpinBox:focus {{ border-color: #0A84FF; }}
        QMenu {{ background: #2C2C2E; color: #FFFFFF;
            border: 1px solid rgba(255,255,255,45); padding: 6px; }}
        QMenu::item {{ padding: 8px 22px; border-radius: 8px; }}
        QMenu::item:selected {{ background: #0A84FF; }}
        QCheckBox::indicator {{ width: 16px; height: 16px; border-radius: 5px;
            border: 1px solid #8E8E93; background: #1C1C1E; }}
        QCheckBox::indicator:checked {{ background: #0A84FF; border-color: #FFFFFF; }}
        QToolTip {{ background: #2C2C2E; color: #FFFFFF; border: 1px solid #48484A; }}
        QDockWidget {{ color: #FFFFFF; font-weight: 600; }}
        QDockWidget::title {{ background: {_glass(40, 16)}; padding: 10px; border-radius: 16px; }}
        QScrollArea {{ border: none; }}
        QScrollArea, QScrollArea > QWidget#qt_scrollarea_viewport {{ background: transparent; }}
        QLabel#summary {{ background: {_glass(30, 10)}; padding: 12px; font-size: 13px;
            border: 1px solid rgba(255,255,255,40); border-radius: 20px; }}
        QStatusBar {{ background: transparent; color: #8E8E93; }}
        QStatusBar QLabel {{ color: #8E8E93; }}
    """)


def main():
    app = QApplication(sys.argv)
    apply_dark_theme(app)
    win = MainWindow()
    win.show()
    sys.exit(app.exec())


if __name__ == "__main__":
    main()
