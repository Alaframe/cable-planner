# Запуск планировщика схем кабелей и ЩР (PowerShell)

$ErrorActionPreference = "Stop"
[Console]::OutputEncoding = [System.Text.Encoding]::UTF8
$scriptDir = Split-Path -Parent $MyInvocation.MyCommand.Path
Set-Location $scriptDir

Write-Host "Планировщик схем кабелей и ЩР" -ForegroundColor Cyan
Write-Host "--------------------------------" -ForegroundColor DarkGray

$python = $null
foreach ($cmd in @("python", "py", "python3")) {
    try {
        $ver = & $cmd --version 2>&1
        if ($ver -match "Python") {
            $python = $cmd
            Write-Host "Python: $ver" -ForegroundColor Green
            break
        }
    } catch {}
}

if (-not $python) {
    Write-Host "Python не найден. Установите с https://www.python.org/" -ForegroundColor Red
    Read-Host "Enter для выхода"
    exit 1
}

$need = $false
try { & $python -c "import PySide6, openpyxl" 2>$null; if ($LASTEXITCODE -ne 0) { $need = $true } } catch { $need = $true }

if ($need) {
    Write-Host "Устанавливаю PySide6, pymupdf, Pillow..." -ForegroundColor Yellow
    & $python -m pip install --upgrade pip
    & $python -m pip install -r requirements.txt
    if ($LASTEXITCODE -ne 0) {
        Write-Host "Ошибка установки." -ForegroundColor Red
        Read-Host "Enter"
        exit 1
    }
}

Write-Host "Запуск..." -ForegroundColor Cyan
& $python "$scriptDir\cable_planner.py"
if ($LASTEXITCODE -ne 0) { Read-Host "Enter для выхода" }
