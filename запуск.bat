@echo off
chcp 65001 >nul
cd /d "%~dp0"
echo Планировщик схем кабелей и ЩР
echo --------------------------------

where python >nul 2>&1
if errorlevel 1 (
    where py >nul 2>&1
    if errorlevel 1 (
        echo Python не найден. Установите Python 3 с https://www.python.org/
        echo При установке отметьте "Add Python to PATH".
        pause
        exit /b 1
    )
    set PY=py
) else (
    set PY=python
)

%PY% -c "import PySide6, openpyxl" 2>nul
if errorlevel 1 (
    echo Устанавливаю зависимости (PySide6)...
    %PY% -m pip install --upgrade pip
    %PY% -m pip install -r requirements.txt
)

echo Запуск...
%PY% cable_planner.py
if errorlevel 1 pause
