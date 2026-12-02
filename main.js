const { app, BrowserWindow } = require('electron');
const path = require('path');

// Tek bilgisayarda birden fazla pencere açıp çok oyunculu test yapılabilmesi için
// single instance lock (requestSingleInstanceLock) kasıtlı olarak KULLANILMAZ.
app.commandLine.appendSwitch('disable-gpu-sandbox');
app.commandLine.appendSwitch('ignore-gpu-blocklist');
app.commandLine.appendSwitch('autoplay-policy', 'no-user-gesture-required');

function createWindow() {
  const win = new BrowserWindow({
    width: 1280,
    height: 800,
    minWidth: 960,
    minHeight: 600,
    backgroundColor: '#06080d',
    autoHideMenuBar: true,
    title: 'ATATÜRK GELİYO — 3D Çok Oyunculu Hayatta Kalma',
    webPreferences: {
      nodeIntegration: true,
      contextIsolation: false,
      backgroundThrottling: false
    }
  });

  win.loadFile(path.join(__dirname, 'index.html'));
}

app.whenReady().then(() => {
  createWindow();

  app.on('activate', () => {
    if (BrowserWindow.getAllWindows().length === 0) {
      createWindow();
    }
  });
});

app.on('window-all-closed', () => {
  if (process.platform !== 'darwin') {
    app.quit();
  }
});
