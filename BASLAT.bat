@echo off
chcp 65001 >nul
cd /d "%~dp0"

where node >nul 2>nul
if %errorlevel% neq 0 (
    echo [!] Node.js bulunamadi. Winget ile otomatik kuruluyor...
    winget install OpenJS.NodeJS.LTS --accept-source-agreements --accept-package-agreements
    echo [!] Node.js kurulduysa bu pencereyi kapatip BASLAT.bat dosyasina tekrar cift tiklayin.
    pause
    exit /b
)

if not exist "node_modules\electron" (
    echo [*] Oyun paketleri ilk kez kuruluyor, lutfen 15-30 saniye bekleyin...
    call npm.cmd install
)

call npm.cmd start
