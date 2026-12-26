# Запуск планировщика схем кабелей и ЩР
# PowerShell

$ErrorActionPreference = "Stop"
[Console]::OutputEncoding = [System.Text.Encoding]::UTF8

$scriptDir = Split-Path -Parent $MyInvocation.MyCommand.Path
Set-Location $scriptDir

Write-Host "Планировщик схем кабелей и ЩР" -ForegroundColor Cyan
Write-Host "--------------------------------" -ForegroundColor DarkGray

# Проверка Python
$python = $null
foreach ($cmd in @("python", "python3", "py")) {
    try {
        $ver = & $cmd --version 2>&1
        if ($LASTEXITCODE -eq 0 -or $ver -match "Python") {
            $python = $cmd
            Write-Host "Python: $ver" -ForegroundColor Green
            break
        }
    } catch {}
}

if (-not $python) {
    Write-Host "Python не найден. Установите Python 3 с https://www.python.org/" -ForegroundColor Red
    Write-Host "При установке отметьте 'Add Python to PATH'." -ForegroundColor Yellow
    Read-Host "Нажмите Enter для выхода"
    exit 1
}

# Проверка и установка зависимостей
Write-Host "Проверка зависимостей..." -ForegroundColor DarkGray
$needInstall = $false
try {
    & $python -c "import PyQt5" 2>$null
    if ($LASTEXITCODE -ne 0) { $needInstall = $true }
} catch { $needInstall = $true }

try {
    & $python -c "import pymupdf" 2>$null
    if ($LASTEXITCODE -ne 0) { $needInstall = $true }
} catch { $needInstall = $true }

if ($needInstall) {
    Write-Host "Устанавливаю PyQt5, Pillow, pymupdf..." -ForegroundColor Yellow
    & $python -m pip install --upgrade pip
    & $python -m pip install PyQt5 Pillow pymupdf
    if ($LASTEXITCODE -ne 0) {
        Write-Host "Ошибка установки пакетов." -ForegroundColor Red
        Read-Host "Нажмите Enter для выхода"
        exit 1
    }
    Write-Host "Зависимости установлены." -ForegroundColor Green
}

# Запуск
Write-Host "Запуск программы..." -ForegroundColor Cyan
& $python "$scriptDir\cable_planner.py"

if ($LASTEXITCODE -ne 0) {
    Write-Host ""
    Write-Host "Программа завершилась с ошибкой." -ForegroundColor Red
    Read-Host "Нажмите Enter для выхода"
}
