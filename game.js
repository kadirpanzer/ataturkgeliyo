/* global peerjs */
'use strict';

const fs = require('fs');
const os = require('os');
const path = require('path');
const { pathToFileURL } = require('url');
const { clipboard } = require('electron');
const { WebSocketServer } = require('ws');
const THREE = require('./node_modules/three/build/three.module.js');

const PeerCtor = (typeof window !== 'undefined' && window.peerjs && window.peerjs.Peer)
  ? window.peerjs.Peer
  : require('peerjs').Peer;

// ---------------- SABİTLER ----------------
const MAP_SIZE = 260;
const MAP_HALF = MAP_SIZE / 2;
const FENCE_LIMIT = 127.2;
const CAMP_POS = { x: 0, z: 22 };
const PRISON_POS = { x: 0, z: 0 };
const PRISON_HALF = 2.5; // 5x5 metre kafes
const EXIT_POS = { x: -102, z: -102 }; // Kuzeybatı köşesinde Anıtkabir
const CHASER_SPAWN = { x: 45, z: -85 };
const GRACE_SECONDS = 10.0;
const FLAG_TOTAL = 20;
const ARROW_TOTAL = 6;
const RELIC_TOTAL = FLAG_TOTAL + ARROW_TOTAL; // 20 Türk Bayrağı + 6 Ok = 26
const HIDING_SPOT_COUNT = 8; // Haritaya seyrek ve geniş aralıklı dağılmış 8 saklanma noktası
const MAX_HIDE_SECONDS = 9.0;
const JUMPSCARE_DURATION = 3.5;
const JUMPSCARE_AUDIO_MS = 3600;
const MAX_PLAYERS = 4;
const DEFAULT_WS_PORT = 7777;
const MAX_WS_PORT = 7785;
const PEER_PREFIX = 'orman-kacis-tr-';

const ICE_SERVERS = [
  { urls: 'stun:stun.l.google.com:19302' },
  { urls: 'stun:stun1.l.google.com:19302' },
  { urls: 'stun:stun2.l.google.com:19302' }
];

// ---------------- YARDIMCILAR ----------------
function clamp(v, min, max) {
  return v < min ? min : (v > max ? max : v);
}

function escapeHtml(str) {
  return String(str)
    .replace(/&/g, '&amp;')
    .replace(/</g, '&lt;')
    .replace(/>/g, '&gt;')
    .replace(/"/g, '&quot;');
}

function dist2D(ax, az, bx, bz) {
  return Math.hypot(ax - bx, az - bz);
}

function mulberry32(seed) {
  let a = seed >>> 0;
  return function () {
    a |= 0;
    a = (a + 0x6d2b79f5) | 0;
    let t = Math.imul(a ^ (a >>> 15), 1 | a);
    t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
    return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
  };
}

function lerpAngle(current, target, t) {
  let diff = ((target - current + Math.PI) % (Math.PI * 2)) - Math.PI;
  if (diff < -Math.PI) diff += Math.PI * 2;
  return current + diff * t;
}

function formatDuration(sec) {
  const total = Math.max(0, Math.floor(sec));
  const m = Math.floor(total / 60);
  const s = total % 60;
  return `${m}:${String(s).padStart(2, '0')}`;
}

function copyText(text, btn) {
  try {
    clipboard.writeText(text);
  } catch {
    if (navigator.clipboard) navigator.clipboard.writeText(text).catch(() => {});
  }
  if (btn) {
    const prev = btn.textContent;
    btn.textContent = 'Kopyalandı!';
    btn.disabled = true;
    setTimeout(() => {
      btn.textContent = prev;
      btn.disabled = false;
    }, 1200);
  }
}

function getLocalNetworkAddresses(port) {
  const ifaces = os.networkInterfaces();
  const list = [];
  for (const [name, entries] of Object.entries(ifaces)) {
    if (!entries) continue;
    for (const info of entries) {
      if (info.family !== 'IPv4' || info.internal) continue;
      let label = name;
      if (info.address.startsWith('26.')) label = `Radmin VPN (${name})`;
      else if (info.address.startsWith('25.')) label = `Hamachi (${name})`;
      else if (info.address.startsWith('192.168.') || info.address.startsWith('10.')) label = `Yerel Ağ (${name})`;
      list.push({ label, address: `${info.address}:${port}` });
    }
  }
  list.push({ label: 'Aynı Bilgisayar (Test)', address: `127.0.0.1:${port}` });
  return list;
}

// ---------------- PROSEDÜREL SES MOTORU (WEB AUDIO) ----------------
class SoundEngine {
  constructor() {
    this.ctx = null;
    this.master = null;
    this.noiseBuffer = null;
    this.windSource = null;
    this.windGain = null;
  }

  ensureContext() {
    if (!this.ctx) {
      const AudioCtx = window.AudioContext || window.webkitAudioContext;
      this.ctx = new AudioCtx();
      this.master = this.ctx.createGain();
      this.master.gain.value = 0.92;
      this.master.connect(this.ctx.destination);
      this.noiseBuffer = this._createNoiseBuffer(2.5);
    }
    if (this.ctx.state === 'suspended') {
      this.ctx.resume().catch(() => {});
    }
  }

  _createNoiseBuffer(seconds) {
    const sr = this.ctx.sampleRate;
    const len = Math.floor(sr * seconds);
    const buf = this.ctx.createBuffer(1, len, sr);
    const data = buf.getChannelData(0);
    for (let i = 0; i < len; i++) {
      data[i] = Math.random() * 2 - 1;
    }
    return buf;
  }

  startWind() {
    this.ensureContext();
    if (this.windSource) return;
    const src = this.ctx.createBufferSource();
    src.buffer = this.noiseBuffer;
    src.loop = true;

    const filter = this.ctx.createBiquadFilter();
    filter.type = 'bandpass';
    filter.frequency.value = 310;
    filter.Q.value = 0.9;

    const gain = this.ctx.createGain();
    gain.gain.value = 0.11;

    src.connect(filter);
    filter.connect(gain);
    gain.connect(this.master);
    src.start();

    this.windSource = src;
    this.windFilter = filter;
    this.windGain = gain;
  }

  updateWind(elapsed) {
    if (!this.windFilter || !this.windGain || !this.ctx) return;
    // Sürekli dalgalanan belirgin uğultulu orman rüzgarı
    const howl = 0.5 + 0.5 * Math.sin(elapsed * 0.48) * Math.cos(elapsed * 0.21);
    this.windFilter.frequency.value = 210 + howl * 280;
    this.windGain.gain.value = 0.08 + howl * 0.11;
  }

  stopWind() {
    if (this.windSource) {
      try {
        this.windSource.stop();
        this.windSource.disconnect();
      } catch {}
      this.windSource = null;
      this.windFilter = null;
      this.windGain = null;
    }
  }

  playWindGust() {
    this.ensureContext();
    const now = this.ctx.currentTime;
    const dur = 2.8 + Math.random() * 1.2;

    // Doğal filtrelenmiş rüzgar uğultusu (8-bit osilatör yok)
    const src = this.ctx.createBufferSource();
    src.buffer = this.noiseBuffer;
    src.loop = true;

    const filter = this.ctx.createBiquadFilter();
    filter.type = 'bandpass';
    filter.Q.value = 1.3;
    filter.frequency.setValueAtTime(200, now);
    filter.frequency.exponentialRampToValueAtTime(480, now + dur * 0.45);
    filter.frequency.exponentialRampToValueAtTime(180, now + dur);

    const gain = this.ctx.createGain();
    gain.gain.setValueAtTime(0.001, now);
    gain.gain.linearRampToValueAtTime(0.38, now + dur * 0.4);
    gain.gain.exponentialRampToValueAtTime(0.001, now + dur);

    src.connect(filter);
    filter.connect(gain);
    gain.connect(this.master);
    src.start(now);
    src.stop(now + dur + 0.05);
  }

  playGrassRustle(scale = 1.0) {
    this.ensureContext();
    const now = this.ctx.currentTime;
    const bursts = scale > 0.6 ? 3 : 1;
    for (let i = 0; i < bursts; i++) {
      const t = now + i * (0.13 + Math.random() * 0.06);
      const dur = 0.22 + Math.random() * 0.14;
      const src = this.ctx.createBufferSource();
      src.buffer = this.noiseBuffer;

      const filter = this.ctx.createBiquadFilter();
      filter.type = 'bandpass';
      filter.frequency.setValueAtTime(1400 + i * 320, t);
      filter.frequency.linearRampToValueAtTime(2500, t + dur);
      filter.Q.value = 0.9;

      const gain = this.ctx.createGain();
      const peak = (0.26 + Math.random() * 0.08) * scale;
      gain.gain.setValueAtTime(0.001, t);
      gain.gain.linearRampToValueAtTime(peak, t + 0.04);
      gain.gain.exponentialRampToValueAtTime(0.001, t + dur);

      src.connect(filter);
      filter.connect(gain);
      gain.connect(this.master);
      src.start(t, Math.random() * 1.1, dur + 0.03);
    }
  }

  playHeavyBreathing(intensity = 0.7) {
    this.ensureContext();
    const now = this.ctx.currentTime;
    const vol = 0.25 + intensity * 0.48;

    const makeBreathPhase = (offset, dur, freqStart, freqEnd, gainMul) => {
      const src = this.ctx.createBufferSource();
      src.buffer = this.noiseBuffer;
      const filter = this.ctx.createBiquadFilter();
      filter.type = 'bandpass';
      filter.Q.value = 1.7;
      filter.frequency.setValueAtTime(freqStart, now + offset);
      filter.frequency.linearRampToValueAtTime(freqEnd, now + offset + dur);

      const gain = this.ctx.createGain();
      gain.gain.setValueAtTime(0.001, now + offset);
      gain.gain.linearRampToValueAtTime(vol * gainMul, now + offset + dur * 0.38);
      gain.gain.exponentialRampToValueAtTime(0.001, now + offset + dur);

      src.connect(filter);
      filter.connect(gain);
      gain.connect(this.master);
      src.start(now + offset, Math.random() * 0.8, dur + 0.02);
    };

    makeBreathPhase(0, 0.42, 650, 980, 1.0);
    makeBreathPhase(0.48, 0.48, 820, 480, 0.85);
  }

  playGaspBreath() {
    this.ensureContext();
    const now = this.ctx.currentTime;
    const src = this.ctx.createBufferSource();
    src.buffer = this.noiseBuffer;
    const filter = this.ctx.createBiquadFilter();
    filter.type = 'bandpass';
    filter.Q.value = 1.4;
    filter.frequency.setValueAtTime(1150, now);
    filter.frequency.exponentialRampToValueAtTime(520, now + 0.65);

    const gain = this.ctx.createGain();
    gain.gain.setValueAtTime(0.001, now);
    gain.gain.linearRampToValueAtTime(0.75, now + 0.07);
    gain.gain.exponentialRampToValueAtTime(0.001, now + 0.68);

    src.connect(filter);
    filter.connect(gain);
    gain.connect(this.master);
    src.start(now, 0.2, 0.7);
  }

  playLockpickTick(success) {
    // 8-bit sinyal yerine mekanik kilit klik/sürtünme sesi
    this.ensureContext();
    const now = this.ctx.currentTime;
    const noise = this.ctx.createBufferSource();
    noise.buffer = this.noiseBuffer;
    const bp = this.ctx.createBiquadFilter();
    bp.type = 'bandpass';
    bp.frequency.setValueAtTime(success ? 2400 : 650, now);
    bp.Q.value = 2.2;
    const ng = this.ctx.createGain();
    ng.gain.setValueAtTime(0.32, now);
    ng.gain.exponentialRampToValueAtTime(0.001, now + (success ? 0.055 : 0.12));
    noise.connect(bp);
    bp.connect(ng);
    ng.connect(this.master);
    noise.start(now, Math.random() * 0.5, 0.14);
  }

  playFlashlightClick() {
    // Mekanik düğme klik sesi (8-bit ton yok)
    this.ensureContext();
    const now = this.ctx.currentTime;
    const noise = this.ctx.createBufferSource();
    noise.buffer = this.noiseBuffer;
    const bp = this.ctx.createBiquadFilter();
    bp.type = 'bandpass';
    bp.frequency.setValueAtTime(2800, now);
    bp.Q.value = 1.8;
    const gain = this.ctx.createGain();
    gain.gain.setValueAtTime(0.28, now);
    gain.gain.exponentialRampToValueAtTime(0.001, now + 0.032);
    noise.connect(bp);
    bp.connect(gain);
    gain.connect(this.master);
    noise.start(now, 0.1, 0.04);
  }

  playFootstep(sprinting) {
    this.ensureContext();
    const now = this.ctx.currentTime;
    const src = this.ctx.createBufferSource();
    src.buffer = this.noiseBuffer;

    const filter = this.ctx.createBiquadFilter();
    filter.type = 'lowpass';
    filter.frequency.value = sprinting ? 650 : 420;

    const gain = this.ctx.createGain();
    const peak = sprinting ? 0.16 : 0.095;
    gain.gain.setValueAtTime(peak, now);
    gain.gain.exponentialRampToValueAtTime(0.001, now + 0.09);

    src.connect(filter);
    filter.connect(gain);
    gain.connect(this.master);
    src.start(now, Math.random() * 1.2, 0.1);

    // Çimen / kuru yaprak adım hışırtısı
    this.playGrassRustle(sprinting ? 0.36 : 0.22);
  }

  playHeartbeat(intensity) {
    this.ensureContext();
    const now = this.ctx.currentTime;
    const vol = 0.12 + intensity * 0.42;

    const beat = (offset, startFreq, endFreq, gainScale) => {
      const osc = this.ctx.createOscillator();
      const gain = this.ctx.createGain();
      osc.type = 'sine';
      osc.frequency.setValueAtTime(startFreq, now + offset);
      osc.frequency.exponentialRampToValueAtTime(endFreq, now + offset + 0.13);
      gain.gain.setValueAtTime(0.001, now + offset);
      gain.gain.linearRampToValueAtTime(vol * gainScale, now + offset + 0.02);
      gain.gain.exponentialRampToValueAtTime(0.001, now + offset + 0.16);
      osc.connect(gain);
      gain.connect(this.master);
      osc.start(now + offset);
      osc.stop(now + offset + 0.18);
    };

    beat(0, 62, 32, 1.0);
    beat(0.18, 54, 28, 0.72);
  }

  playChaserSpawnHorn() {
    // 8-bit boru yerine derin rüzgar uğultusu
    this.playWindGust();
  }

  playRelicCollect() {
    // 8-bit melodi yerine kumaş/yaprak toplama hışırtısı
    this.playGrassRustle(1.1);
  }

  playPrisonUnlock() {
    // 8-bit kare dalga yerine metal sürgü açılma hışırtısı
    this.ensureContext();
    const now = this.ctx.currentTime;
    const noise = this.ctx.createBufferSource();
    noise.buffer = this.noiseBuffer;
    const bp = this.ctx.createBiquadFilter();
    bp.type = 'bandpass';
    bp.frequency.value = 1600;
    const ng = this.ctx.createGain();
    ng.gain.setValueAtTime(0.35, now);
    ng.gain.exponentialRampToValueAtTime(0.001, now + 0.28);
    noise.connect(bp);
    bp.connect(ng);
    ng.connect(this.master);
    noise.start(now, 0, 0.32);
  }

  playJumpscare() {
    // Jumpscare'de MP3 marşlar çaldığı için 8-bit sentetik ses çalma
  }

  playVictory() {
    // 8-bit zafer melodisi kaldırıldı
  }
}

// ---------------- PROSEDÜREL DOKULAR & JUMPSCARE ÇİZİMİ ----------------
function createGroundTexture() {
  const c = document.createElement('canvas');
  c.width = 512;
  c.height = 512;
  const ctx = c.getContext('2d');
  ctx.fillStyle = '#141c13';
  ctx.fillRect(0, 0, 512, 512);

  for (let i = 0; i < 6500; i++) {
    const x = Math.random() * 512;
    const y = Math.random() * 512;
    const r = 1 + Math.random() * 4;
    const shade = Math.random();
    if (shade < 0.45) ctx.fillStyle = 'rgba(18, 28, 16, 0.55)';
    else if (shade < 0.8) ctx.fillStyle = 'rgba(34, 43, 25, 0.45)';
    else ctx.fillStyle = 'rgba(46, 37, 25, 0.4)';
    ctx.fillRect(x, y, r, r);
  }

  const tex = new THREE.CanvasTexture(c);
  tex.wrapS = THREE.RepeatWrapping;
  tex.wrapT = THREE.RepeatWrapping;
  tex.repeat.set(44, 44);
  return tex;
}

function _createCrescentStarOverlayCanvas(w = 512, h = 342) {
  const c = document.createElement('canvas');
  c.width = w;
  c.height = h;
  const ctx = c.getContext('2d');
  ctx.clearRect(0, 0, w, h);

  const G = h;
  // Ay dış dairesi
  ctx.fillStyle = '#ffffff';
  ctx.beginPath();
  ctx.arc(0.5 * G, 0.5 * G, 0.25 * G, 0, Math.PI * 2);
  ctx.fill();

  // Ay iç kesimi (tam şeffaf hilal boşluğu)
  ctx.globalCompositeOperation = 'destination-out';
  ctx.beginPath();
  ctx.arc(0.5625 * G, 0.5 * G, 0.20 * G, 0, Math.PI * 2);
  ctx.fill();

  // 5 köşeli yıldız
  ctx.globalCompositeOperation = 'source-over';
  ctx.fillStyle = '#ffffff';
  const sx = 0.865 * G;
  const sy = 0.5 * G;
  const outerR = 0.125 * G;
  const innerR = outerR * 0.382;
  ctx.beginPath();
  for (let i = 0; i < 10; i++) {
    const r = i % 2 === 0 ? outerR : innerR;
    const ang = Math.PI + (i * Math.PI) / 5;
    const px = sx + Math.cos(ang) * r;
    const py = sy + Math.sin(ang) * r;
    if (i === 0) ctx.moveTo(px, py);
    else ctx.lineTo(px, py);
  }
  ctx.closePath();
  ctx.fill();

  return c;
}

function createTurkishFlagTexture() {
  const w = 512;
  const h = 342;
  const c = document.createElement('canvas');
  c.width = w;
  c.height = h;
  const ctx = c.getContext('2d');
  ctx.fillStyle = '#e30a17';
  ctx.fillRect(0, 0, w, h);

  const overlay = _createCrescentStarOverlayCanvas(w, h);
  ctx.drawImage(overlay, 0, 0);

  const tex = new THREE.CanvasTexture(c);
  tex.colorSpace = THREE.SRGBColorSpace;
  tex.needsUpdate = true;
  return tex;
}

function createCrescentStarTexture() {
  const overlay = _createCrescentStarOverlayCanvas(512, 342);
  const tex = new THREE.CanvasTexture(overlay);
  tex.colorSpace = THREE.SRGBColorSpace;
  tex.needsUpdate = true;
  return tex;
}

function _stripChaserSkyBackground(ctx, w, h) {
  const imgData = ctx.getImageData(0, 0, w, h);
  const d = imgData.data;
  for (let i = 0; i < d.length; i += 4) {
    if (d[i + 3] === 0) continue;
    const r = d[i];
    const g = d[i + 1];
    const b = d[i + 2];
    // Hem mavi gökyüzü hem de siyah arka plan piksellerini şeffaf yap
    if (r < 20 && g < 20 && b < 20) {
      d[i + 3] = 0;
    } else if (b > r + 5 && b > 88) {
      d[i + 3] = 0;
    } else if (b > r && g > r + 6 && b > 140) {
      d[i + 3] = 0;
    }
  }
  ctx.putImageData(imgData, 0, 0);
}

function paintChaserFaceCanvas(canvas, img) {
  const w = canvas.width;
  const h = canvas.height;
  const ctx = canvas.getContext('2d');
  ctx.clearRect(0, 0, w, h);

  if (img && img.complete && img.naturalWidth > 0) {
    const iw = img.naturalWidth;
    const ih = img.naturalHeight;
    ctx.save();
    ctx.beginPath();
    ctx.moveTo(w * 0.23, h * 0.20);
    ctx.quadraticCurveTo(w * 0.50, h * 0.01, w * 0.77, h * 0.20);
    ctx.quadraticCurveTo(w * 0.93, h * 0.45, w * 0.87, h * 0.64);
    ctx.quadraticCurveTo(w * 0.76, h * 0.88, w * 0.50, h * 0.97);
    ctx.quadraticCurveTo(w * 0.24, h * 0.88, w * 0.13, h * 0.64);
    ctx.quadraticCurveTo(w * 0.07, h * 0.45, w * 0.23, h * 0.20);
    ctx.closePath();
    ctx.clip();

    // Oransal bronz büst kafa bölgesi
    ctx.drawImage(img, iw * 0.385, ih * 0.068, iw * 0.235, ih * 0.44, 0, 0, w, h);
    ctx.restore();
    _stripChaserSkyBackground(ctx, w, h);
  } else {
    const grad = ctx.createRadialGradient(w / 2, h * 0.45, 16, w / 2, h * 0.5, w * 0.48);
    grad.addColorStop(0, '#c6a265');
    grad.addColorStop(0.65, '#8f7246');
    grad.addColorStop(1, 'rgba(92, 70, 39, 0)');
    ctx.fillStyle = grad;
    ctx.fillRect(0, 0, w, h);
  }
}

function paintChaserChestCanvas(canvas, img) {
  const w = canvas.width;
  const h = canvas.height;
  const ctx = canvas.getContext('2d');
  ctx.clearRect(0, 0, w, h);

  if (img && img.complete && img.naturalWidth > 0) {
    const iw = img.naturalWidth;
    const ih = img.naturalHeight;
    ctx.save();
    ctx.beginPath();
    ctx.moveTo(w * 0.30, 0);
    ctx.lineTo(w * 0.70, 0);
    ctx.lineTo(w * 0.97, h * 0.34);
    ctx.lineTo(w * 0.94, h);
    ctx.lineTo(w * 0.06, h);
    ctx.lineTo(w * 0.03, h * 0.34);
    ctx.closePath();
    ctx.clip();

    // Oransal bronz büst papyon ve ceket yakası bölgesi
    ctx.drawImage(img, iw * 0.265, ih * 0.50, iw * 0.495, ih * 0.496, 0, 0, w, h);
    ctx.restore();
    _stripChaserSkyBackground(ctx, w, h);
  } else {
    ctx.fillStyle = '#8f7246';
    ctx.fillRect(0, 0, w, h);
  }
}

function createNameTagTexture(name, imprisoned) {
  const c = document.createElement('canvas');
  c.width = 320;
  c.height = 72;
  const ctx = c.getContext('2d');
  ctx.clearRect(0, 0, 320, 72);

  ctx.fillStyle = imprisoned ? 'rgba(127, 29, 29, 0.85)' : 'rgba(10, 16, 26, 0.82)';
  ctx.strokeStyle = imprisoned ? '#f87171' : '#38d6f5';
  ctx.lineWidth = 3;

  ctx.beginPath();
  ctx.roundRect(12, 12, 296, 48, 14);
  ctx.fill();
  ctx.stroke();

  ctx.font = 'bold 24px Segoe UI, sans-serif';
  ctx.textAlign = 'center';
  ctx.textBaseline = 'middle';
  ctx.fillStyle = imprisoned ? '#fecaca' : '#f1f5f9';
  const label = imprisoned ? `⛓️ ${name}` : name;
  ctx.fillText(label.slice(0, 20), 160, 37);

  const tex = new THREE.CanvasTexture(c);
  tex.needsUpdate = true;
  return tex;
}

// ---------------- ANA OYUN KONTROLCÜSÜ ----------------
class ForestEscapeGame {
  constructor() {
    this.sound = new SoundEngine();

    // DOM Referansları
    this.dom = {
      canvas: document.getElementById('game-canvas'),
      dangerVignette: document.getElementById('danger-vignette'),
      suffocationVignette: document.getElementById('suffocation-vignette'),
      lobbyScreen: document.getElementById('lobby-screen'),
      playerName: document.getElementById('player-name'),
      lobbyMain: document.getElementById('lobby-main'),
      btnHost: document.getElementById('btn-host'),
      hostError: document.getElementById('host-error'),
      joinInput: document.getElementById('join-input'),
      btnJoin: document.getElementById('btn-join'),
      joinStatus: document.getElementById('join-status'),
      waitingRoom: document.getElementById('waiting-room'),
      hostConnInfo: document.getElementById('host-connection-info'),
      clientConnInfo: document.getElementById('client-connection-info'),
      roomCodeDisplay: document.getElementById('room-code-display'),
      btnCopyCode: document.getElementById('btn-copy-code'),
      peerStatusBadge: document.getElementById('peer-status-badge'),
      wsAddressesList: document.getElementById('ws-addresses-list'),
      clientRoomBadge: document.getElementById('client-room-badge'),
      playerCountBadge: document.getElementById('player-count-badge'),
      lobbyPlayerList: document.getElementById('lobby-player-list'),
      btnStartGame: document.getElementById('btn-start-game'),
      clientWaitMsg: document.getElementById('client-wait-msg'),
      btnLeaveRoom: document.getElementById('btn-leave-room'),

      gameHud: document.getElementById('game-hud'),
      relicCounter: document.getElementById('relic-counter'),
      flagProgressBar: document.getElementById('flag-progress-bar'),
      arrowCounter: document.getElementById('arrow-counter'),
      relicPips: document.querySelectorAll('#relic-pips .pip'),
      hudPlayers: document.getElementById('hud-players'),
      graceBadge: document.getElementById('grace-badge'),
      hudRoomPill: document.getElementById('hud-room-pill'),
      flashlightStatus: document.getElementById('flashlight-status'),
      batteryPct: document.getElementById('battery-pct'),
      batteryBar: document.getElementById('battery-bar'),
      staminaPct: document.getElementById('stamina-pct'),
      staminaBar: document.getElementById('stamina-bar'),
      breathRow: document.getElementById('breath-row'),
      breathLabel: document.getElementById('breath-label'),
      breathPct: document.getElementById('breath-pct'),
      breathBar: document.getElementById('breath-bar'),
      crosshair: document.getElementById('crosshair'),
      interactPrompt: document.getElementById('interact-prompt'),
      lockpickModal: document.getElementById('lockpick-modal'),
      lockpickTitle: document.getElementById('lockpick-title'),
      lockpickZone: document.getElementById('lockpick-zone'),
      lockpickCursor: document.getElementById('lockpick-cursor'),
      lockpickPips: document.querySelectorAll('#lockpick-pips .lp-pip'),
      alertBanner: document.getElementById('alert-banner'),
      directionIndicators: document.getElementById('direction-indicators'),
      pointerLockOverlay: document.getElementById('pointer-lock-overlay'),

      prisonOverlay: document.getElementById('prison-overlay'),
      jumpscareOverlay: document.getElementById('jumpscare-overlay'),
      jumpscarePhoto: document.getElementById('jumpscare-photo'),
      jumpscareFlash: document.getElementById('jumpscare-flash'),

      gameoverModal: document.getElementById('gameover-modal'),
      gameoverBadge: document.getElementById('gameover-badge'),
      gameoverTitle: document.getElementById('gameover-title'),
      gameoverSubtitle: document.getElementById('gameover-subtitle'),
      gameoverStats: document.getElementById('gameover-stats'),
      btnRestartRound: document.getElementById('btn-restart-round'),
      clientRestartNote: document.getElementById('client-restart-note'),
      btnBackLobby: document.getElementById('btn-back-lobby')
    };

    // Ağ Durumu
    this.role = null; // 'host' | 'client' | null
    this.phase = 'LOBBY'; // 'LOBBY' | 'PLAYING' | 'GAME_OVER'
    this.localId = null;
    this.roomCode = '';
    this.wsPort = DEFAULT_WS_PORT;
    this.wss = null;
    this.peer = null;
    this.hostClients = new Map(); // id -> { id, name, transport, send, close }
    this.clientSocket = null; // { transport, send, close }
    this.seqCounter = 0;

    // Oyun Durumu
    this.seed = 1337;
    this.players = new Map(); // id -> playerState
    this.items = []; // [{ id, x, z, collected }]
    this.hidingSpots = []; // [{ id, type, label, x, z, rotY, eyeY, colliderR }]
    this.chaser = {
      active: false,
      x: CHASER_SPAWN.x,
      z: CHASER_SPAWN.z,
      yaw: 0,
      targetX: CHASER_SPAWN.x,
      targetZ: CHASER_SPAWN.z,
      targetYaw: 0,
      targetPlayerId: null,
      abandonTimer: 0,
      wanderTarget: null,
      wanderTimer: 0,
      stuckDir: 1,
      stuckTimer: 0,
      retreatPause: 0,
      animPhase: 0
    };
    this.graceTimer = GRACE_SECONDS;
    this.allPlayersReady = false;
    this.roundElapsed = 0;
    this.stats = { catches: 0, rescues: 0 };
    this.pendingLoseTimer = null;

    // Yerel Oyuncu Kontrolü
    this.localPlayer = {
      x: CAMP_POS.x,
      y: 1.68,
      z: CAMP_POS.z + 2,
      yaw: 0,
      pitch: 0,
      flashlightOn: true,
      battery: 100,
      stamina: 100,
      exhausted: false,
      sprinting: false,
      moving: false,
      imprisoned: false,
      hidden: false,
      hidingSpotId: -1,
      hideTimer: 0,
      hideCooldown: 0,
      breathSoundAccum: 0,
      savedExitPos: null,
      epoch: 0,
      bobPhase: 0,
      footstepAccum: 0
    };

    // Kilit Kırma Mini Oyunu Durumu
    this.lockpick = {
      active: false,
      stage: 0,
      cursor: 0.5,
      dir: 1,
      speed: 1.25,
      zoneStart: 0.36,
      zoneWidth: 0.22
    };

    // Girdi & Kamera Sarsıntısı
    this.keys = new Set();
    this.pointerLocked = false;
    this.shakeTimer = 0;
    this.shakePower = 0;
    this.jumpscareTimer = 0;
    this.alertTimer = null;
    this.heartbeatAccum = 0;
    this.netSendAccum = 0;
    this.snapshotAccum = 0;
    this.lastFrameTime = performance.now();

    // Müzik & Jumpscare MP3 Sesleri
    const musicUrl = (filename) => pathToFileURL(path.join(__dirname, 'music', filename)).href;
    // 1) Çok uzaktan bile duyulan Gençliğe Hitabe
    this.chaseMusicAudio = new Audio(musicUrl('gencligehitabe.mp3'));
    this.chaseMusicAudio.loop = true;
    this.chaseMusicAudio.preload = 'auto';
    this.chaseMusicAudio.volume = 0.05;

    // 2) Sadece çok yaklaştığında duyulan 3 marş (10yıl1, 10yıl2, izmir)
    this.closeMarchTracks = ['10yıl1.mp3', '10yıl2.mp3', 'izmir.mp3'].map((name) => {
      const a = new Audio(musicUrl(name));
      a.preload = 'auto';
      a.volume = 0;
      a.addEventListener('ended', () => {
        if (this.phase === 'PLAYING') {
          this._advanceCloseMarchTrack();
        }
      });
      return a;
    });
    this.closeMarchIndex = Math.floor(Math.random() * this.closeMarchTracks.length);
    this.activeCloseMarchAudio = null;

    // 3) Jumpscare anında ilk 3-4 saniyesi patlayan ayrı MP3 kanalları
    this.jumpscareTracks = ['10yıl1.mp3', '10yıl2.mp3', 'izmir.mp3'].map((name) => {
      const a = new Audio(musicUrl(name));
      a.preload = 'auto';
      a.volume = 1.0;
      return a;
    });
    this.jumpscareTrackIndex = Math.floor(Math.random() * this.jumpscareTracks.length);
    this.activeJumpscareAudio = null;
    this.jumpscareAudioTimer = null;

    // Ortam Sesleri Zamanlayıcısı (Sadece Rüzgar Uğultusu, Çimen Hışırtısı + Gerçek Kurt ve Karga MP3 Sesleri)
    this.ambientSoundTimer = 4.5;
    this.lastAmbientType = -1;

    this.animalAmbientTracks = [
      'Wolf Howling Sound Effect (HD)  How to.mp3',
      'Horror Crow Sound  Animal Sounds.mp3'
    ].map((name) => {
      const a = new Audio(musicUrl(name));
      a.preload = 'auto';
      a.volume = 0.62;
      return a;
    });
    this.animalAmbientIndex = Math.floor(Math.random() * this.animalAmbientTracks.length);
    this.animalSoundTimer = 14 + Math.random() * 10;

    // Kovalayan Büst Fotoğrafı (chaser.png)
    this.chaserImage = new Image();
    this.chaserImage.onload = () => {
      if (this.chaserVisual && this.chaserVisual.updateTextures) {
        this.chaserVisual.updateTextures(this.chaserImage);
      }
      if (this.jumpscareHeadVisual && this.jumpscareHeadVisual.updateTextures) {
        this.jumpscareHeadVisual.updateTextures(this.chaserImage);
      }
    };
    this.chaserImage.src = './chaser.png';

    // Three.js Nesneleri
    this.renderer = null;
    this.scene = null;
    this.camera = null;
    this.flashlightModel = null;
    this.flashlightSpot = null;
    this.jumpscareHeadVisual = null;
    this.playerAura = null;
    this.worldGroup = null;
    this.worldColliders = [];
    this.flagMeshes = [];
    this.hidingSpotMeshes = [];
    this.fireflyClusters = [];
    this.prisonVisual = {
      gateGroup: null,
      padlockMesh: null,
      torchLight: null,
      beaconSprite: null
    };
    this.exitVisual = {
      lightsGroup: null,
      beamMesh: null,
      floodLights: [],
      litMats: [],
      beaconSprite: null
    };
    this.campLight = null;
    this.chaserVisual = null;
    this.remoteAvatars = new Map();

    this._initNamePersistence();
    this._initThree();
    this._bindUIEvents();
    this._bindGameInputs();
    this._loop(performance.now());
  }

  _initNamePersistence() {
    // Kutucukların içi başlangıçta tamamen boş olsun
    this.dom.playerName.value = '';
    if (this.dom.joinInput) this.dom.joinInput.value = '';
  }

  _getNickname() {
    const clean = (this.dom.playerName.value || '').trim().slice(0, 18);
    return clean || `Oyuncu${Math.floor(10 + Math.random() * 89)}`;
  }

  // ---------------- THREE.JS KURULUMU ----------------
  _initThree() {
    try {
      this.renderer = new THREE.WebGLRenderer({
        canvas: this.dom.canvas,
        antialias: true,
        powerPreference: 'high-performance'
      });
    } catch {
      this.renderer = new THREE.WebGLRenderer({
        canvas: this.dom.canvas,
        antialias: false,
        powerPreference: 'default'
      });
    }
    this.renderer.setPixelRatio(Math.min(window.devicePixelRatio || 1, 2));
    this.renderer.setSize(window.innerWidth, window.innerHeight);

    this.scene = new THREE.Scene();
    this.scene.background = new THREE.Color(0x000000);
    this.scene.fog = new THREE.FogExp2(0x000000, 0.045);

    this.camera = new THREE.PerspectiveCamera(72, window.innerWidth / window.innerHeight, 0.1, 220);
    this.camera.rotation.order = 'YXZ';
    this.scene.add(this.camera);

    // El Feneri 3D Modeli + SpotLight + 1m Ayak Dibi Işığı
    this.flashlightModel = this._buildFlashlightHandModel();
    this.flashlightModel.position.set(0.25, -0.22, -0.44);
    this.camera.add(this.flashlightModel);

    this.flashlightSpot = new THREE.SpotLight(0xfff1d6, 42, 58, Math.PI / 5.2, 0.54, 1.12);
    this.flashlightSpot.position.set(0.14, -0.1, -0.2);
    this.camera.add(this.flashlightSpot);
    this.camera.add(this.flashlightSpot.target);
    this.flashlightSpot.target.position.set(0, -0.05, -14);

    // Oyun İçi 3D Kafa Jumpscare Modeli (Kameranın hemen önünde, jumpscare anında belirir)
    this.jumpscareHeadVisual = this._buildJumpscare3DHead();
    this.camera.add(this.jumpscareHeadVisual.group);

    this.playerAura = new THREE.PointLight(0x99aabb, 0.6, 1.85, 2.5);
    this.playerAura.position.set(0, 0.6, 0);
    this.scene.add(this.playerAura);

    this.worldGroup = new THREE.Group();
    this.scene.add(this.worldGroup);

    // Lobi arka planı için önizleme haritası oluştur
    this.buildWorld(20261128);

    window.addEventListener('resize', () => {
      this.camera.aspect = window.innerWidth / window.innerHeight;
      this.camera.updateProjectionMatrix();
      this.renderer.setSize(window.innerWidth, window.innerHeight);
    });
  }

  _buildFlashlightHandModel() {
    const group = new THREE.Group();
    const sleeveMat = new THREE.MeshStandardMaterial({ color: 0x1e3a5f, roughness: 0.82 });
    const cuffMat = new THREE.MeshStandardMaterial({ color: 0x0f172a, roughness: 0.85 });
    const skinMat = new THREE.MeshStandardMaterial({ color: 0xd8b090, roughness: 0.68 });
    const bodyMat = new THREE.MeshStandardMaterial({ color: 0x1e242c, roughness: 0.4, metalness: 0.75 });
    const headMat = new THREE.MeshStandardMaterial({ color: 0x38414d, roughness: 0.32, metalness: 0.88 });
    const lensMat = new THREE.MeshBasicMaterial({ color: 0xfff3d0 });

    // Sağ önkol ceket kolu ve bileklik
    const forearm = new THREE.Mesh(new THREE.CylinderGeometry(0.044, 0.054, 0.28, 12), sleeveMat);
    forearm.rotation.x = Math.PI / 2 - 0.12;
    forearm.position.set(0.02, -0.035, 0.16);
    group.add(forearm);

    const sleeveCuff = new THREE.Mesh(new THREE.CylinderGeometry(0.045, 0.045, 0.04, 12), cuffMat);
    sleeveCuff.rotation.x = Math.PI / 2 - 0.12;
    sleeveCuff.position.set(0.01, -0.018, 0.02);
    group.add(sleeveCuff);

    // Feneri kavrayan 3D el ve parmaklar
    const palm = new THREE.Mesh(new THREE.SphereGeometry(0.038, 12, 10), skinMat);
    palm.scale.set(0.95, 0.82, 1.25);
    palm.position.set(0.005, -0.012, -0.02);
    group.add(palm);

    for (let i = 0; i < 4; i++) {
      const finger = new THREE.Mesh(new THREE.CylinderGeometry(0.0085, 0.0075, 0.055, 8), skinMat);
      finger.rotation.z = Math.PI / 2 - 0.25;
      finger.position.set(-0.018, -0.004 + i * 0.004, -0.005 - i * 0.016);
      group.add(finger);
    }

    const thumb = new THREE.Mesh(new THREE.CylinderGeometry(0.0095, 0.008, 0.05, 8), skinMat);
    thumb.rotation.x = Math.PI / 3;
    thumb.position.set(-0.012, 0.022, -0.03);
    group.add(thumb);

    // El feneri gövdesi, başlığı ve merceği
    const body = new THREE.Mesh(new THREE.CylinderGeometry(0.026, 0.024, 0.25, 14), bodyMat);
    body.rotation.x = Math.PI / 2;
    group.add(body);

    const head = new THREE.Mesh(new THREE.CylinderGeometry(0.040, 0.027, 0.075, 14), headMat);
    head.rotation.x = Math.PI / 2;
    head.position.z = -0.145;
    group.add(head);

    const lens = new THREE.Mesh(new THREE.CircleGeometry(0.035, 14), lensMat);
    lens.rotation.y = Math.PI;
    lens.position.z = -0.184;
    group.add(lens);
    group.userData.lensMat = lensMat;

    return group;
  }

  _clearWorld() {
    while (this.worldGroup.children.length > 0) {
      const child = this.worldGroup.children[0];
      this.worldGroup.remove(child);
      child.traverse((obj) => {
        if (obj.geometry) obj.geometry.dispose();
        if (obj.material) {
          const mats = Array.isArray(obj.material) ? obj.material : [obj.material];
          mats.forEach((m) => {
            if (m.map) m.map.dispose();
            m.dispose();
          });
        }
      });
    }
    this.worldColliders = [];
    this.flagMeshes = [];
    this.hidingSpotMeshes = [];
    this.hidingSpots = [];
    this.fireflyClusters = [];
    this.chaserVisual = null;
  }

  buildWorld(seed) {
    this._clearWorld();
    const rng = mulberry32(seed);

    // Zifiri karanlık ortam ışığı (ay ışığı kaldırıldı)
    const hemi = new THREE.HemisphereLight(0x1a2634, 0x050806, 0.003);
    this.worldGroup.add(hemi);

    // Zemin (260x260)
    const groundTex = createGroundTexture();
    const ground = new THREE.Mesh(
      new THREE.PlaneGeometry(MAP_SIZE, MAP_SIZE),
      new THREE.MeshStandardMaterial({ map: groundTex, roughness: 0.95, metalness: 0.02 })
    );
    ground.rotation.x = -Math.PI / 2;
    this.worldGroup.add(ground);

    // Harita Sınır Çitleri (±128)
    this._buildBoundaryFences();

    // Başlangıç Kampı (0, 0, 22)
    this._buildCamp();

    // Merkez Hapishane / Demir Kafes (0, 0, 0)
    this._buildPrisonCage();

    // Kuzeybatı Köşesinde Anıtkabir (-102, 0, -102)
    this._buildExitGate();

    // 15 Türk Bayrağı + 6 Ok (Atatürk İlkeleri)
    const relicLocations = this._generateRelicLocations(rng);
    if (!this.items || this.items.length !== RELIC_TOTAL) {
      this.items = relicLocations.map((pos, idx) => ({
        id: idx,
        kind: pos.kind || (idx < FLAG_TOTAL ? 'flag' : 'arrow'),
        x: pos.x,
        z: pos.z,
        collected: false
      }));
    } else {
      this.items.forEach((it, idx) => {
        if (!it.kind) it.kind = idx < FLAG_TOTAL ? 'flag' : 'arrow';
      });
    }
    this._buildFlagTrees();

    // 16 Saklanma Noktası (Büyük Ağaç Kovuğu + Ateşböcekleri, Loş Işıklı Kulübe, Çadır, Tahta Tuvalet)
    this.hidingSpots = this._generateHidingSpots(rng, relicLocations);
    this._buildHidingSpots(this.hidingSpots);

    // ~320 Ağaç, ~75 Kaya, ~35 Devrilmiş Ağaç, ~1400 Çimen Kümesi, ~260 Çalı ve ~260 Yosunlu Taş
    this._buildForestInstanced(rng, relicLocations, this.hidingSpots);

    // Gerçekçi Uzun (3.45m) T-Pose Kovalayan 3D Modeli
    this.buildChaserMesh();
  }

  _buildBoundaryFences() {
    const postGeo = new THREE.BoxGeometry(0.24, 2.3, 0.24);
    const railGeo = new THREE.BoxGeometry(8.0, 0.14, 0.1);
    const woodMat = new THREE.MeshStandardMaterial({ color: 0x2b1e16, roughness: 0.92 });

    const bound = 128;
    const step = 8;
    const group = new THREE.Group();

    for (let p = -bound; p <= bound; p += step) {
      const positions = [
        [p, -bound, 0],
        [p, bound, 0],
        [-bound, p, Math.PI / 2],
        [bound, p, Math.PI / 2]
      ];
      positions.forEach(([x, z, rotY]) => {
        const post = new THREE.Mesh(postGeo, woodMat);
        post.position.set(x, 1.15, z);
        group.add(post);

        if (p < bound) {
          const offset = rotY === 0 ? [step / 2, 0] : [0, step / 2];
          [0.85, 1.65].forEach((ry) => {
            const rail = new THREE.Mesh(railGeo, woodMat);
            rail.position.set(x + offset[0], ry, z + offset[1]);
            rail.rotation.y = rotY;
            group.add(rail);
          });
        }
      });
    }
    this.worldGroup.add(group);
  }

  _buildCamp() {
    const campGroup = new THREE.Group();
    campGroup.position.set(CAMP_POS.x, 0, CAMP_POS.z);

    const stoneMat = new THREE.MeshStandardMaterial({ color: 0x4b5563, roughness: 0.9 });
    for (let i = 0; i < 10; i++) {
      const a = (i / 10) * Math.PI * 2;
      const stone = new THREE.Mesh(new THREE.DodecahedronGeometry(0.28, 0), stoneMat);
      stone.position.set(Math.cos(a) * 1.15, 0.15, Math.sin(a) * 1.15);
      campGroup.add(stone);
    }

    const logMat = new THREE.MeshStandardMaterial({ color: 0x2a1a12, roughness: 0.95 });
    for (let i = 0; i < 4; i++) {
      const log = new THREE.Mesh(new THREE.CylinderGeometry(0.11, 0.13, 1.6, 8), logMat);
      log.position.set(0, 0.14, 0);
      log.rotation.z = Math.PI / 2 - 0.18;
      log.rotation.y = (i * Math.PI) / 4;
      campGroup.add(log);
    }

    const ember = new THREE.Mesh(
      new THREE.SphereGeometry(0.32, 10, 8),
      new THREE.MeshBasicMaterial({ color: 0xff5a1f })
    );
    ember.scale.y = 0.45;
    ember.position.y = 0.12;
    campGroup.add(ember);

    this.campLight = new THREE.PointLight(0xff6b24, 14, 20, 1.25);
    this.campLight.position.set(0, 0.85, 0);
    campGroup.add(this.campLight);

    // Kütük banklar
    for (let i = 0; i < 2; i++) {
      const bench = new THREE.Mesh(new THREE.CylinderGeometry(0.24, 0.24, 2.4, 8), logMat);
      bench.rotation.z = Math.PI / 2;
      bench.rotation.y = i === 0 ? 0.3 : -0.35;
      bench.position.set(i === 0 ? -2.9 : 2.9, 0.24, i === 0 ? -0.8 : 0.9);
      campGroup.add(bench);
      this.worldColliders.push({
        x: CAMP_POS.x + bench.position.x,
        z: CAMP_POS.z + bench.position.z,
        r: 0.9
      });
    }

    this.worldGroup.add(campGroup);
  }

  _buildPrisonCage() {
    const cage = new THREE.Group();
    cage.position.set(PRISON_POS.x, 0, PRISON_POS.z);

    const ironMat = new THREE.MeshStandardMaterial({ color: 0x3b424d, roughness: 0.55, metalness: 0.78 });
    const stoneMat = new THREE.MeshStandardMaterial({ color: 0x262b33, roughness: 0.92 });

    // Beton taban (5x5m)
    const base = new THREE.Mesh(new THREE.BoxGeometry(PRISON_HALF * 2 + 0.3, 0.18, PRISON_HALF * 2 + 0.3), stoneMat);
    base.position.y = 0.09;
    cage.add(base);

    const h = 3.4;
    const cornerGeo = new THREE.BoxGeometry(0.22, h, 0.22);
    const barGeo = new THREE.CylinderGeometry(0.045, 0.045, h, 8);

    // 4 köşe sütunu
    [
      [-PRISON_HALF, -PRISON_HALF],
      [PRISON_HALF, -PRISON_HALF],
      [-PRISON_HALF, PRISON_HALF],
      [PRISON_HALF, PRISON_HALF]
    ].forEach(([cx, cz]) => {
      const post = new THREE.Mesh(cornerGeo, ironMat);
      post.position.set(cx, h / 2, cz);
      cage.add(post);
    });

    // Yan duvar parmaklıkları (ön +Z yüzü hariç)
    for (let p = -2.0; p <= 2.0; p += 0.5) {
      const bBack = new THREE.Mesh(barGeo, ironMat);
      bBack.position.set(p, h / 2, -PRISON_HALF);
      cage.add(bBack);

      const bLeft = new THREE.Mesh(barGeo, ironMat);
      bLeft.position.set(-PRISON_HALF, h / 2, p);
      cage.add(bLeft);

      const bRight = new THREE.Mesh(barGeo, ironMat);
      bRight.position.set(PRISON_HALF, h / 2, p);
      cage.add(bRight);

      // Çatı yatay demirleri
      const roofBar = new THREE.Mesh(new THREE.CylinderGeometry(0.04, 0.04, PRISON_HALF * 2, 6), ironMat);
      roofBar.rotation.z = Math.PI / 2;
      roofBar.position.set(0, h, p);
      cage.add(roofBar);
    }

    // Ön (+Z) duvar: yan sabit parmaklıklar + ortada menteşeli kapı
    [-2.0, -1.5, 1.5, 2.0].forEach((px) => {
      const sideBar = new THREE.Mesh(barGeo, ironMat);
      sideBar.position.set(px, h / 2, PRISON_HALF);
      cage.add(sideBar);
    });

    const gateGroup = new THREE.Group();
    gateGroup.position.set(-1.1, 0, PRISON_HALF);
    for (let gx = 0.2; gx <= 2.0; gx += 0.45) {
      const gBar = new THREE.Mesh(barGeo, ironMat);
      gBar.position.set(gx, h / 2, 0);
      gateGroup.add(gBar);
    }
    const gateCross = new THREE.Mesh(new THREE.BoxGeometry(2.2, 0.14, 0.12), ironMat);
    gateCross.position.set(1.1, 1.5, 0);
    gateGroup.add(gateCross);

    const padlock = new THREE.Mesh(
      new THREE.BoxGeometry(0.28, 0.34, 0.22),
      new THREE.MeshStandardMaterial({
        color: 0xf59e0b,
        emissive: 0xd97706,
        emissiveIntensity: 0.7,
        metalness: 0.6,
        roughness: 0.3
      })
    );
    padlock.position.set(2.05, 1.45, 0.1);
    gateGroup.add(padlock);
    cage.add(gateGroup);

    // Üst ve alt yatay kirişler
    [0.2, h].forEach((ry) => {
      [
        [0, -PRISON_HALF, 0],
        [0, PRISON_HALF, 0],
        [-PRISON_HALF, 0, Math.PI / 2],
        [PRISON_HALF, 0, Math.PI / 2]
      ].forEach(([rx, rz, rotY]) => {
        const rail = new THREE.Mesh(new THREE.BoxGeometry(PRISON_HALF * 2, 0.12, 0.12), ironMat);
        rail.position.set(rx, ry, rz);
        rail.rotation.y = rotY;
        cage.add(rail);
      });
    });

    // Kafes üstü turuncu meşale ışığı (uzaktan fark edilir)
    const torchPole = new THREE.Mesh(new THREE.CylinderGeometry(0.08, 0.1, 1.2, 8), ironMat);
    torchPole.position.set(0, h + 0.6, 0);
    cage.add(torchPole);

    const flame = new THREE.Mesh(
      new THREE.ConeGeometry(0.22, 0.55, 8),
      new THREE.MeshBasicMaterial({ color: 0xff8a24 })
    );
    flame.position.set(0, h + 1.35, 0);
    cage.add(flame);

    const torchLight = new THREE.PointLight(0xff7722, 24, 38, 1.15);
    torchLight.position.set(0, h + 1.5, 0);
    cage.add(torchLight);

    // Siste uzaktan görülebilen hafif meşale halesi
    const haloCanvas = document.createElement('canvas');
    haloCanvas.width = 64;
    haloCanvas.height = 64;
    const hctx = haloCanvas.getContext('2d');
    const hg = hctx.createRadialGradient(32, 32, 2, 32, 32, 30);
    hg.addColorStop(0, 'rgba(255, 175, 70, 0.9)');
    hg.addColorStop(0.5, 'rgba(255, 100, 20, 0.35)');
    hg.addColorStop(1, 'rgba(255, 80, 0, 0)');
    hctx.fillStyle = hg;
    hctx.fillRect(0, 0, 64, 64);

    const beaconSprite = new THREE.Sprite(
      new THREE.SpriteMaterial({
        map: new THREE.CanvasTexture(haloCanvas),
        transparent: true,
        depthWrite: false,
        blending: THREE.AdditiveBlending
      })
    );
    beaconSprite.position.set(0, h + 1.5, 0);
    beaconSprite.scale.set(4.5, 4.5, 1);
    cage.add(beaconSprite);

    this.prisonVisual = { gateGroup, padlockMesh: padlock, torchLight, beaconSprite };
    this.worldGroup.add(cage);
  }

  _buildExitGate() {
    // Haritanın Kuzeybatı köşesinde (-102, 0, -102) Anıtkabir (Şeref Holü & Aslanlı Merdivenler)
    const anitkabir = new THREE.Group();
    anitkabir.position.set(EXIT_POS.x, 0, EXIT_POS.z);
    // Merkeze (0, 0) doğru baksın
    const faceAngle = Math.atan2(0 - EXIT_POS.x, 0 - EXIT_POS.z);
    anitkabir.rotation.y = faceAngle;

    const travertineMat = new THREE.MeshStandardMaterial({
      color: 0xd8be94,
      emissive: 0x000000,
      emissiveIntensity: 0,
      roughness: 0.62,
      metalness: 0.08
    });
    const darkStoneMat = new THREE.MeshStandardMaterial({
      color: 0x9c825a,
      emissive: 0x000000,
      emissiveIntensity: 0,
      roughness: 0.72,
      metalness: 0.06
    });
    const marbleMat = new THREE.MeshStandardMaterial({
      color: 0xe8dac2,
      emissive: 0x000000,
      emissiveIntensity: 0,
      roughness: 0.45,
      metalness: 0.12
    });
    const litMats = [travertineMat, darkStoneMat, marbleMat];

    // 1) Anıtsal Podyum & Merdiven Basamakları (18m genişlik, 15m derinlik)
    const podium = new THREE.Mesh(new THREE.BoxGeometry(17.6, 1.4, 14.6), darkStoneMat);
    podium.position.set(0, 0.7, 0);
    anitkabir.add(podium);

    for (let s = 0; s < 5; s++) {
      const stepW = 10.6 + s * 0.4;
      const stepH = 0.28;
      const stepD = 0.85;
      const step = new THREE.Mesh(new THREE.BoxGeometry(stepW, stepH, stepD), travertineMat);
      step.position.set(0, (4 - s) * 0.28 + 0.14, 7.5 + s * 0.72);
      anitkabir.add(step);
    }

    // Merdiven iki yanında Aslan Heykeli Kaideleri
    [-5.8, 5.8].forEach((lx) => {
      const pedestal = new THREE.Mesh(new THREE.BoxGeometry(1.3, 1.1, 2.2), darkStoneMat);
      pedestal.position.set(lx, 0.55, 9.6);
      anitkabir.add(pedestal);

      const lionBody = new THREE.Mesh(new THREE.BoxGeometry(0.82, 0.68, 1.45), travertineMat);
      lionBody.position.set(lx, 1.44, 9.5);
      anitkabir.add(lionBody);

      const lionHead = new THREE.Mesh(new THREE.BoxGeometry(0.72, 0.74, 0.65), travertineMat);
      lionHead.position.set(lx, 1.72, 10.05);
      anitkabir.add(lionHead);
    });

    // 2) Şeref Holü İç Duvarları ve Mozole Taşı
    const hallFloor = new THREE.Mesh(new THREE.BoxGeometry(15.2, 0.24, 12.2), marbleMat);
    hallFloor.position.set(0, 1.52, 0);
    anitkabir.add(hallFloor);

    const backWall = new THREE.Mesh(new THREE.BoxGeometry(13.2, 6.8, 0.7), darkStoneMat);
    backWall.position.set(0, 4.9, -4.8);
    anitkabir.add(backWall);

    [-6.25, 6.25].forEach((wx) => {
      const sideWall = new THREE.Mesh(new THREE.BoxGeometry(0.7, 6.8, 9.8), darkStoneMat);
      sideWall.position.set(wx, 4.9, -0.2);
      anitkabir.add(sideWall);
    });

    // Sembolik Lahit / Mozole Taşı (kırmızı mermer)
    const sarcophagus = new THREE.Mesh(
      new THREE.BoxGeometry(2.6, 1.35, 1.45),
      new THREE.MeshStandardMaterial({ color: 0x7c1d1d, roughness: 0.35, metalness: 0.2 })
    );
    sarcophagus.position.set(0, 2.25, -2.6);
    anitkabir.add(sarcophagus);

    // 3) İkonik Traverten Sütun Dizisi (Ön, Arka ve Yan Sütunlar)
    const colGeo = new THREE.BoxGeometry(0.88, 6.8, 0.88);
    const frontBackX = [-7.2, -4.8, -2.4, 0, 2.4, 4.8, 7.2];
    frontBackX.forEach((cx) => {
      // Ön cephede orta giriş açıklığını geniş bırak
      if (Math.abs(cx) > 0.1) {
        const frontCol = new THREE.Mesh(colGeo, travertineMat);
        frontCol.position.set(cx, 4.9, 5.8);
        anitkabir.add(frontCol);
      }
      const backCol = new THREE.Mesh(colGeo, travertineMat);
      backCol.position.set(cx, 4.9, -5.8);
      anitkabir.add(backCol);
    });

    [-2.9, 0, 2.9].forEach((cz) => {
      [-7.2, 7.2].forEach((cx) => {
        const sideCol = new THREE.Mesh(colGeo, travertineMat);
        sideCol.position.set(cx, 4.9, cz);
        anitkabir.add(sideCol);
      });
    });

    // 4) Anıtsal Düz Çatı ve Kademeli Korniş
    const roofBase = new THREE.Mesh(new THREE.BoxGeometry(16.8, 1.15, 13.8), travertineMat);
    roofBase.position.set(0, 8.85, 0);
    anitkabir.add(roofBase);

    const roofTop = new THREE.Mesh(new THREE.BoxGeometry(15.4, 0.75, 12.4), darkStoneMat);
    roofTop.position.set(0, 9.75, 0);
    anitkabir.add(roofTop);

    // 5) Tüm Bayraklar ve Oklar Toplanınca Yanan Anıtkabir Işıkları (Haritanın Her Yerinden Görünür!)
    const lightsGroup = new THREE.Group();
    lightsGroup.visible = false;

    // Sisten etkilenmeyen (fog: false) parlak altın/kehribar sütun ve cephe konturları
    const unlitGoldMat = new THREE.MeshBasicMaterial({
      color: 0xffdf7a,
      fog: false,
      transparent: true,
      opacity: 0.92
    });
    const glowingFacade = new THREE.Mesh(new THREE.BoxGeometry(16.9, 1.0, 13.9), unlitGoldMat);
    glowingFacade.position.set(0, 8.85, 0);
    lightsGroup.add(glowingFacade);

    [-7.25, -4.8, -2.4, 2.4, 4.8, 7.25].forEach((cx) => {
      const glowStrip = new THREE.Mesh(new THREE.BoxGeometry(0.45, 6.85, 0.45), unlitGoldMat);
      glowStrip.position.set(cx, 4.9, 6.05);
      lightsGroup.add(glowStrip);
    });

    const innerPortalGlow = new THREE.Mesh(
      new THREE.PlaneGeometry(8.5, 6.4),
      new THREE.MeshBasicMaterial({
        color: 0xffe89e,
        fog: false,
        transparent: true,
        opacity: 0.78,
        side: THREE.DoubleSide
      })
    );
    innerPortalGlow.position.set(0, 4.8, 1.5);
    lightsGroup.add(innerPortalGlow);

    // Gökyüzüne Yükselen Devasa Altın Işık Sütunu (fog: false -> tüm haritadan görünür)
    const beamMesh = new THREE.Mesh(
      new THREE.CylinderGeometry(2.6, 5.2, 110, 20, 1, true),
      new THREE.MeshBasicMaterial({
        color: 0xffd966,
        fog: false,
        transparent: true,
        opacity: 0.42,
        side: THREE.DoubleSide,
        depthWrite: false,
        blending: THREE.AdditiveBlending
      })
    );
    beamMesh.position.set(0, 56, 0);
    lightsGroup.add(beamMesh);

    // Haritanın öbür ucundan bile parlayan altın tepe halesi
    const haloCanvas = document.createElement('canvas');
    haloCanvas.width = 128;
    haloCanvas.height = 128;
    const hctx = haloCanvas.getContext('2d');
    const hg = hctx.createRadialGradient(64, 64, 4, 64, 64, 60);
    hg.addColorStop(0, 'rgba(255, 248, 200, 1.0)');
    hg.addColorStop(0.35, 'rgba(255, 205, 85, 0.85)');
    hg.addColorStop(0.7, 'rgba(255, 160, 30, 0.32)');
    hg.addColorStop(1, 'rgba(255, 140, 0, 0)');
    hctx.fillStyle = hg;
    hctx.fillRect(0, 0, 128, 128);

    const beaconSprite = new THREE.Sprite(
      new THREE.SpriteMaterial({
        map: new THREE.CanvasTexture(haloCanvas),
        transparent: true,
        fog: false,
        depthWrite: false,
        blending: THREE.AdditiveBlending
      })
    );
    beaconSprite.position.set(0, 13.5, 2.0);
    beaconSprite.scale.set(22, 22, 1);
    lightsGroup.add(beaconSprite);

    // Güçlü altın projektör ışıkları
    const flood1 = new THREE.PointLight(0xffd269, 65, 95, 1.05);
    flood1.position.set(0, 7.5, 7.5);
    lightsGroup.add(flood1);

    const flood2 = new THREE.PointLight(0xffe49e, 55, 75, 1.1);
    flood2.position.set(0, 5.2, 0);
    lightsGroup.add(flood2);

    anitkabir.add(lightsGroup);

    this.exitVisual = {
      lightsGroup,
      beamMesh,
      floodLights: [flood1, flood2],
      litMats,
      beaconSprite
    };
    this.worldGroup.add(anitkabir);
  }

  _generateRelicLocations(rng) {
    const avoid = [
      { x: CAMP_POS.x, z: CAMP_POS.z, r: 12 },
      { x: PRISON_POS.x, z: PRISON_POS.z, r: 13 },
      { x: EXIT_POS.x, z: EXIT_POS.z, r: 22 },
      { x: CHASER_SPAWN.x, z: CHASER_SPAWN.z, r: 10 }
    ];

    const list = [];
    // 1) 20 Adet Türk Bayrağı (Haritanın tamamına dengeli dağılmış ağaçlar)
    for (let i = 0; i < FLAG_TOTAL; i++) {
      const sectorAng = (i / FLAG_TOTAL) * Math.PI * 2 + 0.17;
      let picked = null;
      for (let att = 0; att < 110; att++) {
        const ang = sectorAng + (rng() - 0.5) * 0.48;
        const ringMin = i % 3 === 0 ? 26 : (i % 3 === 1 ? 56 : 86);
        const ringMax = i % 3 === 0 ? 54 : (i % 3 === 1 ? 85 : 116);
        const rad = ringMin + rng() * (ringMax - ringMin);
        const x = clamp(Math.round(Math.cos(ang) * rad * 10) / 10, -116, 116);
        const z = clamp(Math.round(Math.sin(ang) * rad * 10) / 10, -116, 116);

        if (avoid.some((a) => dist2D(x, z, a.x, a.z) < a.r)) continue;
        if (list.some((p) => dist2D(x, z, p.x, p.z) < 16.5)) continue;
        picked = { kind: 'flag', x, z };
        break;
      }
      if (!picked) {
        const fallbackR = 38 + (i % 4) * 20;
        picked = {
          kind: 'flag',
          x: clamp(Math.round(Math.cos(sectorAng) * fallbackR * 10) / 10, -114, 114),
          z: clamp(Math.round(Math.sin(sectorAng) * fallbackR * 10) / 10, -114, 114)
        };
      }
      list.push(picked);
    }

    // 2) 6 Adet Ok (Atatürk İlkelerine İthafen Altı Ok)
    for (let j = 0; j < ARROW_TOTAL; j++) {
      const sectorAng = (j / ARROW_TOTAL) * Math.PI * 2 + 0.48;
      let picked = null;
      for (let att = 0; att < 100; att++) {
        const ang = sectorAng + (rng() - 0.5) * 0.55;
        const rad = 38 + rng() * 72;
        const x = clamp(Math.round(Math.cos(ang) * rad * 10) / 10, -114, 114);
        const z = clamp(Math.round(Math.sin(ang) * rad * 10) / 10, -114, 114);

        if (avoid.some((a) => dist2D(x, z, a.x, a.z) < a.r)) continue;
        if (list.some((p) => dist2D(x, z, p.x, p.z) < 16)) continue;
        picked = { kind: 'arrow', x, z };
        break;
      }
      if (!picked) {
        picked = {
          kind: 'arrow',
          x: clamp(Math.round(Math.cos(sectorAng) * 64 * 10) / 10, -114, 114),
          z: clamp(Math.round(Math.sin(sectorAng) * 64 * 10) / 10, -114, 114)
        };
      }
      list.push(picked);
    }

    return list;
  }

  _createPrincipleArrowTexture(glowOnly = false) {
    const w = 384;
    const h = 384;
    const c = document.createElement('canvas');
    c.width = w;
    c.height = h;
    const ctx = c.getContext('2d');
    ctx.clearRect(0, 0, w, h);

    if (!glowOnly) {
      // Kırmızı Altı Ok zemin levhası
      ctx.fillStyle = '#c8102e';
      ctx.beginPath();
      ctx.roundRect(36, 28, w - 72, h - 56, 18);
      ctx.fill();
      ctx.strokeStyle = '#ffffff';
      ctx.lineWidth = 6;
      ctx.stroke();
    }

    // Beyaz çentikli Atatürk İlkesi Oku (Altı Ok stilinde)
    ctx.save();
    ctx.translate(w / 2, h / 2);
    ctx.rotate(-Math.PI / 6);
    ctx.fillStyle = '#ffffff';
    ctx.beginPath();
    // Ok ucu
    ctx.moveTo(0, -138);
    ctx.lineTo(44, -58);
    ctx.lineTo(16, -68);
    // Ok gövdesi ve kuyruk çentiği
    ctx.lineTo(18, 128);
    ctx.lineTo(0, 102);
    ctx.lineTo(-18, 128);
    ctx.lineTo(-16, -68);
    ctx.lineTo(-44, -58);
    ctx.closePath();
    ctx.fill();
    ctx.restore();

    const tex = new THREE.CanvasTexture(c);
    tex.colorSpace = THREE.SRGBColorSpace;
    tex.needsUpdate = true;
    return tex;
  }

  _buildFlagTrees() {
    this.flagMeshes = [];
    const trunkMat = new THREE.MeshStandardMaterial({ color: 0x2b1d14, roughness: 0.95 });
    const leafMat = new THREE.MeshStandardMaterial({ color: 0x102719, roughness: 0.9 });
    const flagTex = createTurkishFlagTexture();
    const crescentTex = createCrescentStarTexture();
    const arrowCardTex = this._createPrincipleArrowTexture(false);
    const arrowGlowTex = this._createPrincipleArrowTexture(true);

    // Bayrak ve oklar toplandıkça kalanların parlamasını artıran hale dokusu
    const haloCanvas = document.createElement('canvas');
    haloCanvas.width = 64;
    haloCanvas.height = 64;
    const hctx = haloCanvas.getContext('2d');
    const hg = hctx.createRadialGradient(32, 32, 2, 32, 32, 30);
    hg.addColorStop(0, 'rgba(255, 255, 255, 0.95)');
    hg.addColorStop(0.45, 'rgba(255, 190, 190, 0.42)');
    hg.addColorStop(1, 'rgba(255, 80, 80, 0)');
    hctx.fillStyle = hg;
    hctx.fillRect(0, 0, 64, 64);
    const haloTex = new THREE.CanvasTexture(haloCanvas);

    const scale = 1.1;
    const trunkGeo = new THREE.CylinderGeometry(0.24 * scale, 0.44 * scale, 4.4 * scale, 7);
    const cone1Geo = new THREE.ConeGeometry(2.35 * scale, 3.6 * scale, 7);
    const cone2Geo = new THREE.ConeGeometry(1.85 * scale, 3.2 * scale, 7);
    const cone3Geo = new THREE.ConeGeometry(1.25 * scale, 2.7 * scale, 7);

    // Gövde yüzeyinin hemen dışına yapışık (y = 1.75) kavisli Bayrak / Ok ve Parlayan Katmanlar
    const flagGeo = new THREE.CylinderGeometry(0.412, 0.436, 0.52, 16, 1, true, -0.82, 1.64);
    const redGlowGeo = new THREE.CylinderGeometry(0.415, 0.439, 0.52, 16, 1, true, -0.82, 1.64);
    const crescentGeo = new THREE.CylinderGeometry(0.419, 0.443, 0.52, 16, 1, true, -0.82, 1.64);
    const beaconGeo = new THREE.CylinderGeometry(0.18, 0.48, 8.5, 14, 1, true);

    this.items.forEach((item, idx) => {
      const isArrow = item.kind === 'arrow' || idx >= FLAG_TOTAL;
      const group = new THREE.Group();
      group.position.set(item.x, 0, item.z);

      const trunk = new THREE.Mesh(trunkGeo, trunkMat);
      trunk.position.y = 2.2 * scale;
      group.add(trunk);

      const c1 = new THREE.Mesh(cone1Geo, leafMat);
      c1.position.y = 4.4 * scale;
      group.add(c1);

      const c2 = new THREE.Mesh(cone2Geo, leafMat);
      c2.position.y = 6.2 * scale;
      group.add(c2);

      const c3 = new THREE.Mesh(cone3Geo, leafMat);
      c3.position.y = 7.8 * scale;
      group.add(c3);

      // Merkez/kamp yönüne doğru baksın
      const faceYaw = Math.atan2(0 - item.x, 10 - item.z);

      const itemMat = new THREE.MeshStandardMaterial({
        map: isArrow ? arrowCardTex : flagTex,
        emissiveMap: isArrow ? arrowCardTex : flagTex,
        emissive: new THREE.Color(0xffffff),
        emissiveIntensity: 0,
        transparent: isArrow,
        alphaTest: isArrow ? 0.08 : 0,
        roughness: 0.82,
        metalness: 0.05
      });

      const flagMesh = new THREE.Mesh(flagGeo, itemMat);
      flagMesh.position.y = 1.75;
      flagMesh.rotation.y = faceYaw;
      group.add(flagMesh);

      // Aşama 2 (16+ öğe toplandığında): Karanlıkta bayrağın/okun KIRMIZI kısımlarının da parlamasını sağlayan katman
      const redGlowMat = new THREE.MeshBasicMaterial({
        map: isArrow ? arrowCardTex : flagTex,
        transparent: true,
        alphaTest: isArrow ? 0.08 : 0,
        opacity: 0.88,
        color: 0xff2b38,
        fog: false,
        depthTest: true,
        depthWrite: false
      });
      const redGlowMesh = new THREE.Mesh(redGlowGeo, redGlowMat);
      redGlowMesh.position.y = 1.75;
      redGlowMesh.rotation.y = faceYaw;
      redGlowMesh.visible = false;
      group.add(redGlowMesh);

      // Aşama 1 (0..15 öğe): Sadece beyaz Ay-Yıldız / Ok parlaması
      const glowMat = new THREE.MeshBasicMaterial({
        map: isArrow ? arrowGlowTex : crescentTex,
        transparent: true,
        opacity: 0.9,
        color: 0xffffff,
        fog: false,
        depthTest: true,
        depthWrite: false
      });
      const crescentStarMesh = new THREE.Mesh(crescentGeo, glowMat);
      crescentStarMesh.position.y = 1.75;
      crescentStarMesh.rotation.y = faceYaw;
      crescentStarMesh.visible = false;
      group.add(crescentStarMesh);

      // Aşama 3 (21+ öğe toplandığında): Öğelerin doğrudan etrafa ışık saçması (Hale + Işık Huzmesi + PointLight)
      const haloMat = new THREE.SpriteMaterial({
        map: haloTex,
        transparent: true,
        opacity: 0,
        fog: false,
        depthTest: true,
        depthWrite: false,
        blending: THREE.AdditiveBlending
      });
      const haloSprite = new THREE.Sprite(haloMat);
      haloSprite.position.set(Math.sin(faceYaw) * 0.55, 1.75, Math.cos(faceYaw) * 0.55);
      haloSprite.scale.set(4.5, 4.5, 1);
      haloSprite.visible = false;
      group.add(haloSprite);

      const beaconMat = new THREE.MeshBasicMaterial({
        color: 0xff3b47,
        transparent: true,
        opacity: 0.34,
        fog: false,
        side: THREE.DoubleSide,
        depthWrite: false,
        blending: THREE.AdditiveBlending
      });
      const beaconMesh = new THREE.Mesh(beaconGeo, beaconMat);
      beaconMesh.position.set(Math.sin(faceYaw) * 0.45, 4.2, Math.cos(faceYaw) * 0.45);
      beaconMesh.visible = false;
      group.add(beaconMesh);

      const glowLight = new THREE.PointLight(0xff4d58, 0, 26, 1.25);
      glowLight.position.set(Math.sin(faceYaw) * 0.85, 1.85, Math.cos(faceYaw) * 0.85);
      group.add(glowLight);

      this.worldColliders.push({ x: item.x, z: item.z, r: 0.45 * scale });
      this.worldGroup.add(group);
      this.flagMeshes.push({
        id: item.id,
        kind: isArrow ? 'arrow' : 'flag',
        flagMesh,
        itemMat,
        redGlowMesh,
        crescentStarMesh,
        haloSprite,
        beaconMesh,
        glowLight
      });
    });
  }

  _generateHidingSpots(rng, flagLocations) {
    // Haritaya geniş aralıklarla dağılmış 8 saklanma noktası (çok fazla ve yan yana değil)
    const typeDefs = [
      { type: 'hollow_tree', label: 'Büyük Ağaç Kovuğu', eyeY: 1.55, colliderR: 1.45 },
      { type: 'hollow_tree', label: 'Büyük Ağaç Kovuğu', eyeY: 1.55, colliderR: 1.45 },
      { type: 'cabin', label: 'Eski Kulübe', eyeY: 1.66, colliderR: 1.15 },
      { type: 'cabin', label: 'Eski Kulübe', eyeY: 1.66, colliderR: 1.15 },
      { type: 'tent', label: 'Terk Edilmiş Çadır', eyeY: 1.12, colliderR: 1.05 },
      { type: 'tent', label: 'Terk Edilmiş Çadır', eyeY: 1.12, colliderR: 1.05 },
      { type: 'outhouse', label: 'Tahta Tuvalet', eyeY: 1.66, colliderR: 0.95 },
      { type: 'outhouse', label: 'Tahta Tuvalet', eyeY: 1.66, colliderR: 0.95 }
    ];

    // Deterministik karıştırma
    for (let i = typeDefs.length - 1; i > 0; i--) {
      const j = Math.floor(rng() * (i + 1));
      const tmp = typeDefs[i];
      typeDefs[i] = typeDefs[j];
      typeDefs[j] = tmp;
    }

    const avoidZones = [
      { x: CAMP_POS.x, z: CAMP_POS.z, r: 16 },
      { x: PRISON_POS.x, z: PRISON_POS.z, r: 16 },
      { x: EXIT_POS.x, z: EXIT_POS.z, r: 24 },
      { x: CHASER_SPAWN.x, z: CHASER_SPAWN.z, r: 12 },
      ...flagLocations.map((f) => ({ x: f.x, z: f.z, r: 7.5 }))
    ];

    const spots = [];
    for (let i = 0; i < HIDING_SPOT_COUNT; i++) {
      const def = typeDefs[i];
      const baseAngle = (i / HIDING_SPOT_COUNT) * Math.PI * 2 + 0.25;
      let chosen = null;

      for (let attempt = 0; attempt < 140; attempt++) {
        const angle = baseAngle + (rng() - 0.5) * 0.45;
        const ringMin = i % 2 === 0 ? 38 : 74;
        const ringMax = i % 2 === 0 ? 68 : 112;
        const rad = ringMin + rng() * (ringMax - ringMin);
        const x = clamp(Math.round(Math.cos(angle) * rad * 10) / 10, -112, 112);
        const z = clamp(Math.round(Math.sin(angle) * rad * 10) / 10, -112, 112);

        if (avoidZones.some((az) => dist2D(x, z, az.x, az.z) < az.r)) continue;
        // Saklanma yerleri birbirine en az 55 metre uzak olsun
        if (spots.some((s) => dist2D(x, z, s.x, s.z) < 55)) continue;

        chosen = {
          id: i,
          type: def.type,
          label: def.label,
          eyeY: def.eyeY,
          colliderR: def.colliderR,
          x,
          z,
          rotY: rng() * Math.PI * 2
        };
        break;
      }

      if (!chosen) {
        const fallbackAng = baseAngle;
        const fallbackRad = i % 2 === 0 ? 52 : 92;
        const x = clamp(Math.round(Math.cos(fallbackAng) * fallbackRad * 10) / 10, -112, 112);
        const z = clamp(Math.round(Math.sin(fallbackAng) * fallbackRad * 10) / 10, -112, 112);
        chosen = {
          id: i,
          type: def.type,
          label: def.label,
          eyeY: def.eyeY,
          colliderR: def.colliderR,
          x,
          z,
          rotY: fallbackAng + Math.PI
        };
      }
      spots.push(chosen);
    }

    return spots;
  }

  _buildHidingSpots(spots) {
    this.hidingSpotMeshes = [];
    this.fireflyClusters = [];
    const plankMat = new THREE.MeshStandardMaterial({ color: 0x4b3523, roughness: 0.92, side: THREE.DoubleSide });
    const darkWoodMat = new THREE.MeshStandardMaterial({ color: 0x2e2014, roughness: 0.94, side: THREE.DoubleSide });
    const roofMat = new THREE.MeshStandardMaterial({ color: 0x241911, roughness: 0.9, side: THREE.DoubleSide });
    const barkMat = new THREE.MeshStandardMaterial({ color: 0x2b1d14, roughness: 0.95, side: THREE.DoubleSide });
    const hollowVoidMat = new THREE.MeshBasicMaterial({ color: 0x050302, side: THREE.DoubleSide });
    const leafMat = new THREE.MeshStandardMaterial({ color: 0x0f2518, roughness: 0.9 });
    const canvasMat = new THREE.MeshStandardMaterial({ color: 0x3e472d, roughness: 0.94, side: THREE.DoubleSide });

    // Kulübe ve Çadırlar için uzaktan hafif seçilebilen loş fener halesi dokusu
    const lanternCanvas = document.createElement('canvas');
    lanternCanvas.width = 64;
    lanternCanvas.height = 64;
    const lctx = lanternCanvas.getContext('2d');
    const lg = lctx.createRadialGradient(32, 32, 2, 32, 32, 30);
    lg.addColorStop(0, 'rgba(255, 195, 95, 0.85)');
    lg.addColorStop(0.45, 'rgba(255, 145, 45, 0.28)');
    lg.addColorStop(1, 'rgba(255, 110, 20, 0)');
    lctx.fillStyle = lg;
    lctx.fillRect(0, 0, 64, 64);
    const lanternTex = new THREE.CanvasTexture(lanternCanvas);

    const addDimInteriorLantern = (parentGroup, ly, lz) => {
      const bulb = new THREE.Mesh(
        new THREE.SphereGeometry(0.075, 8, 8),
        new THREE.MeshBasicMaterial({ color: 0xffb347, fog: false })
      );
      bulb.position.set(0, ly, lz);
      parentGroup.add(bulb);

      const dimLight = new THREE.PointLight(0xffa033, 2.2, 8.5, 1.5);
      dimLight.position.set(0, ly - 0.1, lz + 0.35);
      parentGroup.add(dimLight);

      const glowSprite = new THREE.Sprite(
        new THREE.SpriteMaterial({
          map: lanternTex,
          transparent: true,
          opacity: 0.55,
          fog: false,
          depthWrite: false,
          blending: THREE.AdditiveBlending
        })
      );
      glowSprite.position.set(0, ly, lz + 0.45);
      glowSprite.scale.set(1.35, 1.35, 1);
      parentGroup.add(glowSprite);
    };

    spots.forEach((spot) => {
      const group = new THREE.Group();
      group.position.set(spot.x, 0, spot.z);
      group.rotation.y = spot.rotY;

      if (spot.type === 'hollow_tree') {
        // Büyük Ağaç Kovuğu: Devasa yaşlı ağaç gövdesi, önünde büyük girilebilir kovuk deliği + etrafında ateşböcekleri!
        // Ön (+Z) tarafında geniş kovuk açıklığı bırakan C-kesitli gövde
        const openArc = Math.PI * 1.56;
        const startAng = Math.PI * 0.22;
        const lowerShell = new THREE.Mesh(
          new THREE.CylinderGeometry(1.32, 1.65, 2.7, 18, 1, true, startAng, openArc),
          barkMat
        );
        lowerShell.position.y = 1.35;
        group.add(lowerShell);

        // Kovuğun iç karanlık oyuk duvarı
        const innerCavity = new THREE.Mesh(
          new THREE.CylinderGeometry(1.16, 1.38, 2.65, 16, 1, true, startAng + 0.05, openArc - 0.1),
          hollowVoidMat
        );
        innerCavity.position.y = 1.33;
        group.add(innerCavity);

        // Kovuk giriş kemeri ve kalın kabuk dudakları (girilebildiği net belli olan büyük delik)
        [-0.78, 0.78].forEach((sideX) => {
          const rimPost = new THREE.Mesh(new THREE.CylinderGeometry(0.22, 0.32, 2.55, 8), barkMat);
          rimPost.position.set(sideX, 1.28, 1.12);
          rimPost.rotation.z = -sideX * 0.14;
          group.add(rimPost);
        });
        const archTop = new THREE.Mesh(new THREE.CylinderGeometry(0.26, 0.26, 1.65, 8), barkMat);
        archTop.rotation.z = Math.PI / 2;
        archTop.position.set(0, 2.48, 1.08);
        group.add(archTop);

        // Kovuk üstü devasa ağaç gövdesi ve yaprak tacı
        const upperTrunk = new THREE.Mesh(new THREE.CylinderGeometry(1.05, 1.32, 4.2, 14), barkMat);
        upperTrunk.position.y = 4.65;
        group.add(upperTrunk);

        // Köklü taban çıkıntıları
        for (let r = 0; r < 5; r++) {
          const ra = Math.PI * 0.35 + (r / 4) * Math.PI * 1.3;
          const root = new THREE.Mesh(new THREE.CylinderGeometry(0.16, 0.38, 2.1, 7), barkMat);
          root.position.set(Math.sin(ra) * 1.45, 0.55, Math.cos(ra) * 1.45);
          root.rotation.z = -Math.sin(ra) * 0.55;
          root.rotation.x = Math.cos(ra) * 0.55;
          group.add(root);
        }

        const canopy1 = new THREE.Mesh(new THREE.ConeGeometry(3.8, 4.6, 9), leafMat);
        canopy1.position.y = 7.4;
        group.add(canopy1);
        const canopy2 = new THREE.Mesh(new THREE.ConeGeometry(2.9, 3.8, 9), leafMat);
        canopy2.position.y = 9.6;
        group.add(canopy2);

        // Ağaç kovuğunun etrafında uçuşan 12 adet parlak Ateşböceği (Fireflies)
        const fireflyGroup = new THREE.Group();
        const flies = [];
        const ffGeo = new THREE.SphereGeometry(0.055, 6, 6);
        for (let f = 0; f < 12; f++) {
          const ffMat = new THREE.MeshBasicMaterial({
            color: f % 2 === 0 ? 0xccff33 : 0x88ff44,
            fog: false,
            transparent: true,
            opacity: 0.92
          });
          const ffMesh = new THREE.Mesh(ffGeo, ffMat);
          const baseA = (f / 12) * Math.PI * 2;
          const rad = 1.55 + (f % 3) * 0.45;
          const baseY = 0.75 + (f % 4) * 0.55;
          ffMesh.position.set(Math.cos(baseA) * rad, baseY, Math.sin(baseA) * rad);
          fireflyGroup.add(ffMesh);
          flies.push({
            mesh: ffMesh,
            baseA,
            rad,
            baseY,
            speed: 0.7 + (f % 5) * 0.22,
            phase: f * 1.1
          });
        }
        const ffLight = new THREE.PointLight(0xaaff33, 2.4, 8.5, 1.5);
        ffLight.position.set(0, 1.5, 1.45);
        fireflyGroup.add(ffLight);
        group.add(fireflyGroup);
        this.fireflyClusters.push({ flies, light: ffLight });
      } else if (spot.type === 'outhouse') {
        // Tahta Umumi Tuvalet + İçeride Çok Hafif Loş Işık
        const floor = new THREE.Mesh(new THREE.BoxGeometry(1.52, 0.06, 1.52), darkWoodMat);
        floor.position.y = 0.03;
        group.add(floor);

        const backWall = new THREE.Mesh(new THREE.BoxGeometry(1.46, 2.26, 0.07), plankMat);
        backWall.position.set(0, 1.13, -0.71);
        group.add(backWall);

        const leftWall = new THREE.Mesh(new THREE.BoxGeometry(0.07, 2.26, 1.46), plankMat);
        leftWall.position.set(-0.71, 1.13, 0);
        group.add(leftWall);

        const rightWall = new THREE.Mesh(new THREE.BoxGeometry(0.07, 2.26, 1.46), plankMat);
        rightWall.position.set(0.71, 1.13, 0);
        group.add(rightWall);

        [[-0.71, -0.71], [0.71, -0.71], [-0.71, 0.71], [0.71, 0.71]].forEach(([px, pz]) => {
          const post = new THREE.Mesh(new THREE.BoxGeometry(0.11, 2.34, 0.11), darkWoodMat);
          post.position.set(px, 1.17, pz);
          group.add(post);
        });

        [-0.56, 0.56].forEach((fx) => {
          const frame = new THREE.Mesh(new THREE.BoxGeometry(0.32, 2.26, 0.08), darkWoodMat);
          frame.position.set(fx, 1.13, 0.71);
          group.add(frame);
        });

        const lowerDoor = new THREE.Mesh(new THREE.BoxGeometry(0.84, 1.53, 0.06), plankMat);
        lowerDoor.position.set(0, 0.765, 0.71);
        group.add(lowerDoor);

        const upperDoor = new THREE.Mesh(new THREE.BoxGeometry(0.84, 0.48, 0.06), plankMat);
        upperDoor.position.set(0, 2.02, 0.71);
        group.add(upperDoor);

        [-0.34, 0.34].forEach((sx) => {
          const slat = new THREE.Mesh(new THREE.BoxGeometry(0.14, 0.25, 0.06), plankMat);
          slat.position.set(sx, 1.655, 0.71);
          group.add(slat);
        });

        const handle = new THREE.Mesh(new THREE.BoxGeometry(0.06, 0.16, 0.07), darkWoodMat);
        handle.position.set(0.28, 1.08, 0.76);
        group.add(handle);

        const roof = new THREE.Mesh(new THREE.BoxGeometry(1.74, 0.08, 1.78), roofMat);
        roof.position.set(0, 2.34, 0);
        roof.rotation.x = -0.14;
        group.add(roof);

        addDimInteriorLantern(group, 1.66, 0.35);
      } else if (spot.type === 'cabin') {
        // Ahşap Bekçi Kulübesi + İçeride Çok Hafif Loş Fener Işığı
        const floor = new THREE.Mesh(new THREE.BoxGeometry(1.94, 0.08, 1.94), darkWoodMat);
        floor.position.y = 0.04;
        group.add(floor);

        const back = new THREE.Mesh(new THREE.BoxGeometry(1.88, 2.38, 0.08), plankMat);
        back.position.set(0, 1.19, -0.91);
        group.add(back);

        const left = new THREE.Mesh(new THREE.BoxGeometry(0.08, 2.38, 1.88), plankMat);
        left.position.set(-0.91, 1.19, 0);
        group.add(left);

        const right = new THREE.Mesh(new THREE.BoxGeometry(0.08, 2.38, 1.88), plankMat);
        right.position.set(0.91, 1.19, 0);
        group.add(right);

        [-0.65, 0.65].forEach((fx) => {
          const fWall = new THREE.Mesh(new THREE.BoxGeometry(0.58, 2.38, 0.08), plankMat);
          fWall.position.set(fx, 1.19, 0.91);
          group.add(fWall);
        });

        const lowFront = new THREE.Mesh(new THREE.BoxGeometry(0.8, 1.46, 0.08), plankMat);
        lowFront.position.set(0, 0.73, 0.91);
        group.add(lowFront);

        const topFront = new THREE.Mesh(new THREE.BoxGeometry(0.8, 0.56, 0.08), plankMat);
        topFront.position.set(0, 2.1, 0.91);
        group.add(topFront);

        const midBar = new THREE.Mesh(new THREE.BoxGeometry(0.8, 0.08, 0.07), darkWoodMat);
        midBar.position.set(0, 1.50, 0.91);
        group.add(midBar);

        [-1, 1].forEach((side) => {
          const slope = new THREE.Mesh(new THREE.BoxGeometry(1.25, 0.08, 2.15), roofMat);
          slope.position.set(side * 0.54, 2.62, 0);
          slope.rotation.z = -side * 0.5;
          group.add(slope);
        });

        addDimInteriorLantern(group, 1.66, 0.45);
      } else {
        // Eski Kamp Çadırı + İçeride Çok Hafif Loş Kamp Lambası Işığı
        [-1, 1].forEach((side) => {
          const wall = new THREE.Mesh(new THREE.BoxGeometry(0.04, 1.98, 2.42), canvasMat);
          wall.position.set(side * 0.48, 0.86, 0);
          wall.rotation.z = side * 0.52;
          group.add(wall);
        });

        const backFlap = new THREE.Mesh(new THREE.ConeGeometry(1.18, 1.72, 3), canvasMat);
        backFlap.scale.set(0.95, 1, 0.12);
        backFlap.position.set(0, 0.86, -1.16);
        group.add(backFlap);

        [-0.46, 0.46].forEach((fx) => {
          const flap = new THREE.Mesh(new THREE.BoxGeometry(0.68, 1.55, 0.04), canvasMat);
          flap.position.set(fx, 0.78, 1.18);
          flap.rotation.z = fx < 0 ? 0.24 : -0.24;
          group.add(flap);
        });

        const ridge = new THREE.Mesh(new THREE.CylinderGeometry(0.03, 0.03, 2.52, 6), darkWoodMat);
        ridge.rotation.x = Math.PI / 2;
        ridge.position.set(0, 1.7, 0);
        group.add(ridge);

        [-1.18, 1.18].forEach((pz) => {
          const pole = new THREE.Mesh(new THREE.CylinderGeometry(0.03, 0.03, 1.72, 6), darkWoodMat);
          pole.position.set(0, 0.86, pz);
          group.add(pole);
        });

        addDimInteriorLantern(group, 1.15, 0.65);
      }

      this.worldColliders.push({ x: spot.x, z: spot.z, r: spot.colliderR });
      this.worldGroup.add(group);
      this.hidingSpotMeshes.push({ id: spot.id, group });
    });
  }

  _buildForestInstanced(rng, flagLocations, hidingSpots) {
    const clearZones = [
      { x: CAMP_POS.x, z: CAMP_POS.z, r: 9.0 },
      { x: PRISON_POS.x, z: PRISON_POS.z, r: 10.0 },
      { x: EXIT_POS.x, z: EXIT_POS.z, r: 19.0 },
      { x: CHASER_SPAWN.x, z: CHASER_SPAWN.z, r: 8.0 },
      ...flagLocations.map((p) => ({ x: p.x, z: p.z, r: 4.4 })),
      ...hidingSpots.map((s) => ({ x: s.x, z: s.z, r: 4.6 }))
    ];

    const trees = [];
    const rocks = [];
    const fallenLogs = [];
    let attempts = 0;

    while (trees.length < 320 && attempts < 12000) {
      attempts++;
      const x = (rng() - 0.5) * 248;
      const z = (rng() - 0.5) * 248;

      if (clearZones.some((c) => dist2D(x, z, c.x, c.z) < c.r)) continue;
      if (trees.some((t) => dist2D(x, z, t.x, t.z) < 4.2)) continue;

      const scale = 0.85 + rng() * 0.65;
      trees.push({ x, z, scale, rotY: rng() * Math.PI * 2 });
      this.worldColliders.push({ x, z, r: 0.45 * scale });
    }

    attempts = 0;
    while (rocks.length < 75 && attempts < 3000) {
      attempts++;
      const x = (rng() - 0.5) * 246;
      const z = (rng() - 0.5) * 246;
      if (clearZones.some((c) => dist2D(x, z, c.x, c.z) < c.r)) continue;
      if (trees.some((t) => dist2D(x, z, t.x, t.z) < 2.8)) continue;
      if (rocks.some((rk) => dist2D(x, z, rk.x, rk.z) < 5.0)) continue;

      const scale = 0.85 + rng() * 0.9;
      rocks.push({ x, z, scale, rotY: rng() * Math.PI * 2 });
      this.worldColliders.push({ x, z, r: 1.05 * scale });
    }

    // ~35 adet yere devrilmiş ağaç gövdesi
    attempts = 0;
    while (fallenLogs.length < 35 && attempts < 3000) {
      attempts++;
      const x = (rng() - 0.5) * 240;
      const z = (rng() - 0.5) * 240;
      if (clearZones.some((c) => dist2D(x, z, c.x, c.z) < c.r + 1.5)) continue;
      if (trees.some((t) => dist2D(x, z, t.x, t.z) < 3.6)) continue;
      if (rocks.some((rk) => dist2D(x, z, rk.x, rk.z) < 3.2)) continue;
      if (fallenLogs.some((fl) => dist2D(x, z, fl.x, fl.z) < 8.0)) continue;

      const len = 4.6 + rng() * 2.2;
      const r = 0.30 + rng() * 0.12;
      const rotY = rng() * Math.PI * 2;
      fallenLogs.push({ x, z, len, r, rotY });

      [-len * 0.3, 0, len * 0.3].forEach((off) => {
        this.worldColliders.push({
          x: x + Math.cos(rotY) * off,
          z: z - Math.sin(rotY) * off,
          r: r + 0.25
        });
      });
    }

    // Ağaç gövde ve 3 yaprak katmanı InstancedMesh
    const trunkMat = new THREE.MeshStandardMaterial({ color: 0x2b1d14, roughness: 0.95 });
    const leafMat = new THREE.MeshStandardMaterial({ color: 0x102719, roughness: 0.9 });

    const trunkMesh = new THREE.InstancedMesh(new THREE.CylinderGeometry(0.24, 0.44, 4.4, 7), trunkMat, trees.length);
    const cone1Mesh = new THREE.InstancedMesh(new THREE.ConeGeometry(2.35, 3.6, 7), leafMat, trees.length);
    const cone2Mesh = new THREE.InstancedMesh(new THREE.ConeGeometry(1.85, 3.2, 7), leafMat, trees.length);
    const cone3Mesh = new THREE.InstancedMesh(new THREE.ConeGeometry(1.25, 2.7, 7), leafMat, trees.length);

    const dummy = new THREE.Object3D();
    trees.forEach((t, i) => {
      dummy.rotation.set(0, t.rotY, 0);

      dummy.scale.set(t.scale, t.scale, t.scale);
      dummy.position.set(t.x, 2.2 * t.scale, t.z);
      dummy.updateMatrix();
      trunkMesh.setMatrixAt(i, dummy.matrix);

      dummy.position.set(t.x, 4.4 * t.scale, t.z);
      dummy.updateMatrix();
      cone1Mesh.setMatrixAt(i, dummy.matrix);

      dummy.position.set(t.x, 6.2 * t.scale, t.z);
      dummy.updateMatrix();
      cone2Mesh.setMatrixAt(i, dummy.matrix);

      dummy.position.set(t.x, 7.8 * t.scale, t.z);
      dummy.updateMatrix();
      cone3Mesh.setMatrixAt(i, dummy.matrix);
    });

    this.worldGroup.add(trunkMesh, cone1Mesh, cone2Mesh, cone3Mesh);

    const rockMat = new THREE.MeshStandardMaterial({ color: 0x3c434d, roughness: 0.92 });
    const rockMesh = new THREE.InstancedMesh(new THREE.DodecahedronGeometry(1.15, 0), rockMat, rocks.length);
    rocks.forEach((rk, i) => {
      dummy.position.set(rk.x, 0.55 * rk.scale, rk.z);
      dummy.rotation.set(0.2, rk.rotY, 0.15);
      dummy.scale.set(rk.scale * 1.15, rk.scale * 0.72, rk.scale);
      dummy.updateMatrix();
      rockMesh.setMatrixAt(i, dummy.matrix);
    });
    this.worldGroup.add(rockMesh);

    // Devrilmiş Ağaçlar InstancedMesh
    const fallenTrunkGeo = new THREE.CylinderGeometry(0.85, 1.0, 1.0, 8);
    const fallenMesh = new THREE.InstancedMesh(fallenTrunkGeo, trunkMat, fallenLogs.length);
    fallenLogs.forEach((fl, i) => {
      dummy.position.set(fl.x, fl.r * 0.72, fl.z);
      dummy.rotation.set(0, fl.rotY, Math.PI / 2);
      dummy.scale.set(fl.r, fl.len, fl.r);
      dummy.updateMatrix();
      fallenMesh.setMatrixAt(i, dummy.matrix);
    });
    this.worldGroup.add(fallenMesh);

    // --- ZEMİN ZENGİNLEŞTİRME: ~1400 Çimen Kümesi, ~260 Eğrelti Otu/Çalı ve ~260 Yosunlu Küçük Taş ---
    const grassCount = 1400;
    const grassGeo = new THREE.ConeGeometry(0.18, 0.58, 4);
    const grassMat = new THREE.MeshStandardMaterial({ color: 0x1a381d, roughness: 0.92 });
    const grassMesh = new THREE.InstancedMesh(grassGeo, grassMat, grassCount);
    for (let i = 0; i < grassCount; i++) {
      const gx = (rng() - 0.5) * 246;
      const gz = (rng() - 0.5) * 246;
      if (dist2D(gx, gz, EXIT_POS.x, EXIT_POS.z) < 16 || dist2D(gx, gz, PRISON_POS.x, PRISON_POS.z) < 4) {
        dummy.scale.set(0, 0, 0);
      } else {
        const gs = 0.65 + rng() * 0.95;
        dummy.position.set(gx, 0.24 * gs, gz);
        dummy.rotation.set((rng() - 0.5) * 0.35, rng() * Math.PI * 2, (rng() - 0.5) * 0.35);
        dummy.scale.set(gs * 0.9, gs, gs * 0.9);
      }
      dummy.updateMatrix();
      grassMesh.setMatrixAt(i, dummy.matrix);
    }
    this.worldGroup.add(grassMesh);

    const bushCount = 260;
    const bushGeo = new THREE.DodecahedronGeometry(0.52, 1);
    const bushMat = new THREE.MeshStandardMaterial({ color: 0x132c17, roughness: 0.94 });
    const bushMesh = new THREE.InstancedMesh(bushGeo, bushMat, bushCount);
    for (let i = 0; i < bushCount; i++) {
      const bx = (rng() - 0.5) * 244;
      const bz = (rng() - 0.5) * 244;
      if (dist2D(bx, bz, EXIT_POS.x, EXIT_POS.z) < 18 || dist2D(bx, bz, PRISON_POS.x, PRISON_POS.z) < 6) {
        dummy.scale.set(0, 0, 0);
      } else {
        const bs = 0.6 + rng() * 0.85;
        dummy.position.set(bx, 0.25 * bs, bz);
        dummy.rotation.set(0, rng() * Math.PI * 2, 0);
        dummy.scale.set(bs * 1.3, bs * 0.72, bs * 1.2);
      }
      dummy.updateMatrix();
      bushMesh.setMatrixAt(i, dummy.matrix);
    }
    this.worldGroup.add(bushMesh);

    const pebbleCount = 260;
    const pebbleGeo = new THREE.DodecahedronGeometry(0.28, 0);
    const pebbleMat = new THREE.MeshStandardMaterial({ color: 0x4b5358, roughness: 0.9 });
    const pebbleMesh = new THREE.InstancedMesh(pebbleGeo, pebbleMat, pebbleCount);
    for (let i = 0; i < pebbleCount; i++) {
      const px = (rng() - 0.5) * 244;
      const pz = (rng() - 0.5) * 244;
      if (dist2D(px, pz, EXIT_POS.x, EXIT_POS.z) < 17) {
        dummy.scale.set(0, 0, 0);
      } else {
        const ps = 0.5 + rng() * 1.15;
        dummy.position.set(px, 0.1 * ps, pz);
        dummy.rotation.set(rng() * 0.5, rng() * Math.PI * 2, rng() * 0.5);
        dummy.scale.set(ps * 1.25, ps * 0.6, ps);
      }
      dummy.updateMatrix();
      pebbleMesh.setMatrixAt(i, dummy.matrix);
    }
    this.worldGroup.add(pebbleMesh);
  }

  _buildAnatomicalHeadAssembly(bronzeMat, lightBronzeMat, unlitFace = false) {
    const faceCanvas = document.createElement('canvas');
    faceCanvas.width = 256;
    faceCanvas.height = 256;
    paintChaserFaceCanvas(faceCanvas, this.chaserImage);
    const faceTex = new THREE.CanvasTexture(faceCanvas);
    faceTex.colorSpace = THREE.SRGBColorSpace;
    faceTex.needsUpdate = true;

    const head = new THREE.Group();

    // Gerçekçi insan kafatası, elmacık kemikleri, çene hattı, burun ve kulaklar
    const cranium = new THREE.Mesh(new THREE.SphereGeometry(0.225, 22, 18), bronzeMat);
    cranium.scale.set(0.92, 1.14, 0.98);
    cranium.position.set(0, 0.04, -0.02);
    head.add(cranium);

    const jaw = new THREE.Mesh(new THREE.CylinderGeometry(0.165, 0.115, 0.21, 16), bronzeMat);
    jaw.scale.set(0.95, 1.0, 0.92);
    jaw.position.set(0, -0.11, 0.025);
    head.add(jaw);

    const chin = new THREE.Mesh(new THREE.SphereGeometry(0.072, 12, 10), lightBronzeMat);
    chin.scale.set(1.15, 0.85, 1.05);
    chin.position.set(0, -0.19, 0.11);
    head.add(chin);

    const brow = new THREE.Mesh(new THREE.BoxGeometry(0.25, 0.048, 0.09), lightBronzeMat);
    brow.position.set(0, 0.085, 0.165);
    head.add(brow);

    const nose = new THREE.Mesh(new THREE.ConeGeometry(0.036, 0.12, 8), lightBronzeMat);
    nose.rotation.x = 0.22;
    nose.position.set(0, 0.005, 0.205);
    head.add(nose);

    [-1, 1].forEach((side) => {
      const ear = new THREE.Mesh(new THREE.SphereGeometry(0.048, 10, 10), bronzeMat);
      ear.scale.set(0.38, 1.28, 0.72);
      ear.position.set(side * 0.205, 0.005, -0.01);
      head.add(ear);
    });

    const facePlateMat = unlitFace
      ? new THREE.MeshBasicMaterial({
          map: faceTex,
          transparent: true,
          alphaTest: 0.06,
          fog: false
        })
      : new THREE.MeshStandardMaterial({
          map: faceTex,
          transparent: true,
          alphaTest: 0.08,
          roughness: 0.45,
          metalness: 0.35
        });
    const facePlate = new THREE.Mesh(
      new THREE.CylinderGeometry(0.238, 0.220, 0.51, 22, 1, true, -0.82, 1.64),
      facePlateMat
    );
    facePlate.position.set(0, -0.005, 0.028);
    head.add(facePlate);

    return {
      head,
      updateFace: (img) => {
        paintChaserFaceCanvas(faceCanvas, img);
        faceTex.needsUpdate = true;
      }
    };
  }

  _buildJumpscare3DHead() {
    const group = new THREE.Group();
    const bronzeMat = new THREE.MeshStandardMaterial({ color: 0x8f7246, roughness: 0.55, metalness: 0.3 });
    const lightBronzeMat = new THREE.MeshStandardMaterial({ color: 0xad8d58, roughness: 0.5, metalness: 0.35 });

    // unlitFace = true ile flaş ışığı patlarken bile yüz dokusu parlayıp altın yuvarlağa dönüşmez, yüz net görünür!
    // Ayrıca kamera -Z'ye baktığı için head.rotation.y = 0 olduğunda yüz (+Z) doğrudan kameraya bakar!
    const { head, updateFace } = this._buildAnatomicalHeadAssembly(bronzeMat, lightBronzeMat, true);
    head.rotation.y = 0;
    group.add(head);

    // Boyun & Papyonlu üst yaka (oyun içi 3D kafa görünümü)
    const neck = new THREE.Mesh(new THREE.CylinderGeometry(0.125, 0.15, 0.24, 14), bronzeMat);
    neck.position.set(0, -0.25, 0);
    head.add(neck);

    const collar = new THREE.Mesh(new THREE.CylinderGeometry(0.16, 0.21, 0.16, 14), lightBronzeMat);
    collar.position.set(0, -0.34, 0.01);
    head.add(collar);

    const strobeLight = new THREE.PointLight(0xffffff, 14, 4.0, 1.2);
    strobeLight.position.set(0, 0.08, 0.52);
    group.add(strobeLight);

    group.position.set(0, -0.02, -0.56);
    group.visible = false;

    return {
      group,
      head,
      strobeLight,
      updateTextures: (img) => updateFace(img)
    };
  }

  buildChaserMesh() {
    const group = new THREE.Group();

    // Fotoğraftaki bronz heykel dokusuyla uyumlu metalik bronz materyaller
    const bronzeMat = new THREE.MeshStandardMaterial({
      color: 0x8f7246,
      roughness: 0.4,
      metalness: 0.64
    });
    const darkBronzeMat = new THREE.MeshStandardMaterial({
      color: 0x6f5734,
      roughness: 0.44,
      metalness: 0.6
    });
    const lightBronzeMat = new THREE.MeshStandardMaterial({
      color: 0xad8d58,
      roughness: 0.34,
      metalness: 0.7
    });

    // Gerçekçi insan anatomik hatları: ayakkabı, ayak bileği, baldır kası, diz kapağı, uyluk kası
    [-0.18, 0.18].forEach((lx) => {
      const heel = new THREE.Mesh(new THREE.CylinderGeometry(0.065, 0.07, 0.09, 12), darkBronzeMat);
      heel.position.set(lx, 0.045, -0.03);
      group.add(heel);

      const shoeFront = new THREE.Mesh(new THREE.SphereGeometry(0.082, 12, 10), darkBronzeMat);
      shoeFront.scale.set(0.95, 0.62, 1.85);
      shoeFront.position.set(lx, 0.05, 0.07);
      group.add(shoeFront);

      // Baldır (Calf)
      const calf = new THREE.Mesh(new THREE.CylinderGeometry(0.105, 0.072, 0.50, 14), darkBronzeMat);
      calf.position.set(lx, 0.33, -0.01);
      group.add(calf);

      const calfMuscle = new THREE.Mesh(new THREE.SphereGeometry(0.098, 12, 10), darkBronzeMat);
      calfMuscle.scale.set(0.92, 1.55, 1.08);
      calfMuscle.position.set(lx, 0.41, -0.025);
      group.add(calfMuscle);

      // Diz (Knee)
      const knee = new THREE.Mesh(new THREE.SphereGeometry(0.096, 12, 10), darkBronzeMat);
      knee.position.set(lx, 0.59, 0.01);
      group.add(knee);

      // Uyluk (Thigh)
      const thigh = new THREE.Mesh(new THREE.CylinderGeometry(0.142, 0.104, 0.54, 14), darkBronzeMat);
      thigh.position.set(lx, 0.87, 0);
      group.add(thigh);
    });

    // Anatomik Kalça, İnce Bel Oyuntusu ve Genişleyen V-Göğüs Kafesi (Lathe benzeri çok kademeli gövde)
    const hips = new THREE.Mesh(new THREE.SphereGeometry(0.32, 16, 12), darkBronzeMat);
    hips.scale.set(1.05, 0.68, 0.66);
    hips.position.set(0, 1.13, 0);
    group.add(hips);

    const waist = new THREE.Mesh(new THREE.CylinderGeometry(0.27, 0.29, 0.32, 16), bronzeMat);
    waist.scale.set(1.06, 1.0, 0.68);
    waist.position.set(0, 1.34, 0);
    group.add(waist);

    const ribcage = new THREE.Mesh(new THREE.CylinderGeometry(0.39, 0.27, 0.52, 16), bronzeMat);
    ribcage.scale.set(1.16, 1.0, 0.68);
    ribcage.position.set(0, 1.68, 0.01);
    group.add(ribcage);

    // Göğüs kasları / Ceket ön formu ve omuz başları (Deltoid)
    [-1, 1].forEach((side) => {
      const pec = new THREE.Mesh(new THREE.SphereGeometry(0.19, 14, 12), bronzeMat);
      pec.scale.set(1.15, 0.95, 0.72);
      pec.position.set(side * 0.16, 1.74, 0.11);
      group.add(pec);

      const deltoid = new THREE.Mesh(new THREE.SphereGeometry(0.165, 14, 12), bronzeMat);
      deltoid.scale.set(1.15, 0.95, 0.92);
      deltoid.position.set(side * 0.46, 1.88, 0);
      group.add(deltoid);

      // Trapez kası eğimi (boyun-omuz geçişi)
      const trap = new THREE.Mesh(new THREE.CylinderGeometry(0.08, 0.16, 0.26, 10), bronzeMat);
      trap.position.set(side * 0.22, 1.98, -0.01);
      trap.rotation.z = side * 0.68;
      group.add(trap);
    });

    // 3D Gömlek yakası, ceket yakaları ve bronz papyon
    const collar = new THREE.Mesh(new THREE.CylinderGeometry(0.155, 0.19, 0.16, 14), lightBronzeMat);
    collar.position.set(0, 2.00, 0.02);
    group.add(collar);

    [-1, 1].forEach((side) => {
      const lapel = new THREE.Mesh(new THREE.BoxGeometry(0.13, 0.48, 0.055), lightBronzeMat);
      lapel.position.set(side * 0.15, 1.72, 0.21);
      lapel.rotation.z = side * 0.22;
      group.add(lapel);

      const bowWing = new THREE.Mesh(new THREE.BoxGeometry(0.095, 0.072, 0.045), lightBronzeMat);
      bowWing.position.set(side * 0.068, 1.95, 0.225);
      bowWing.rotation.z = -side * 0.14;
      group.add(bowWing);
    });
    const bowKnot = new THREE.Mesh(new THREE.BoxGeometry(0.055, 0.052, 0.055), lightBronzeMat);
    bowKnot.position.set(0, 1.95, 0.235);
    group.add(bowKnot);

    const chestCanvas = document.createElement('canvas');
    chestCanvas.width = 512;
    chestCanvas.height = 320;
    paintChaserChestCanvas(chestCanvas, this.chaserImage);
    const chestTex = new THREE.CanvasTexture(chestCanvas);
    chestTex.colorSpace = THREE.SRGBColorSpace;
    chestTex.needsUpdate = true;

    const chestPlateMat = new THREE.MeshStandardMaterial({
      map: chestTex,
      transparent: true,
      alphaTest: 0.08,
      roughness: 0.42,
      metalness: 0.48
    });
    const chestPlate = new THREE.Mesh(new THREE.PlaneGeometry(0.74, 0.48), chestPlateMat);
    chestPlate.position.set(0, 1.74, 0.252);
    group.add(chestPlate);

    // Anatomik Boyun & Gerçekçi 3D Heykel Kafa
    const neck = new THREE.Mesh(new THREE.CylinderGeometry(0.125, 0.148, 0.25, 14), bronzeMat);
    neck.position.set(0, 2.09, 0);
    group.add(neck);

    const { head, updateFace } = this._buildAnatomicalHeadAssembly(bronzeMat, lightBronzeMat);
    head.position.set(0, 2.34, 0);
    group.add(head);

    // Gerçekçi İnsan Kolları ve 5 Parmaklı Eller (T-POSE: Pazı, Dirsek, Önkol, Bilek, Avuç ve 5 Parmak)
    const buildTPoseArm = (side) => {
      const armGroup = new THREE.Group();
      armGroup.position.set(side * 0.48, 1.88, 0);

      // Üst kol (Biceps / Triceps formu)
      const upperArm = new THREE.Mesh(new THREE.CylinderGeometry(0.115, 0.096, 0.42, 12), bronzeMat);
      upperArm.rotation.z = -side * (Math.PI / 2);
      upperArm.position.set(side * 0.21, 0, 0);
      armGroup.add(upperArm);

      // Dirsek eklemi
      const elbow = new THREE.Mesh(new THREE.SphereGeometry(0.094, 12, 10), bronzeMat);
      elbow.position.set(side * 0.43, 0, 0);
      armGroup.add(elbow);

      // Önkol (bileğe doğru incelen anatomik yapı)
      const foreArm = new THREE.Mesh(new THREE.CylinderGeometry(0.094, 0.072, 0.40, 12), bronzeMat);
      foreArm.rotation.z = -side * (Math.PI / 2);
      foreArm.position.set(side * 0.64, 0, 0);
      armGroup.add(foreArm);

      // Gömlek manşeti ve bilek
      const cuff = new THREE.Mesh(new THREE.CylinderGeometry(0.076, 0.076, 0.06, 12), lightBronzeMat);
      cuff.rotation.z = -side * (Math.PI / 2);
      cuff.position.set(side * 0.86, 0, 0);
      armGroup.add(cuff);

      // Avuç içi
      const palm = new THREE.Mesh(new THREE.BoxGeometry(0.11, 0.042, 0.105), lightBronzeMat);
      palm.position.set(side * 0.94, 0, 0);
      armGroup.add(palm);

      // 4 ayrı insan parmağı + başparmak
      [-0.038, -0.013, 0.013, 0.038].forEach((fz, fIdx) => {
        const fLen = fIdx === 1 || fIdx === 2 ? 0.105 : 0.092;
        const finger = new THREE.Mesh(new THREE.CylinderGeometry(0.011, 0.009, fLen, 8), lightBronzeMat);
        finger.rotation.z = -side * (Math.PI / 2);
        finger.position.set(side * (0.99 + fLen * 0.48), 0, fz);
        armGroup.add(finger);
      });

      const thumb = new THREE.Mesh(new THREE.CylinderGeometry(0.013, 0.010, 0.075, 8), lightBronzeMat);
      thumb.rotation.z = -side * (Math.PI / 2);
      thumb.rotation.y = side * 0.52;
      thumb.position.set(side * 0.96, -0.005, 0.072);
      armGroup.add(thumb);

      return armGroup;
    };

    const leftArm = buildTPoseArm(-1);
    const rightArm = buildTPoseArm(1);
    group.add(leftArm, rightArm);

    // Kovalayanı daha uzun ve heybetli (~3.48 metre boyunda) yap
    group.scale.set(1.34, 1.38, 1.34);

    // Kovalayanın yüzünü ve T-Pose vücudunu karanlıkta hafif aydınlatan kısa menzilli ışık
    const selfLight = new THREE.PointLight(0xffdfb0, 4.2, 5.5, 1.5);
    selfLight.position.set(0, 2.05, 0.95);
    group.add(selfLight);

    group.position.set(CHASER_SPAWN.x, 0, CHASER_SPAWN.z);
    group.visible = false;
    this.worldGroup.add(group);
    this.chaserVisual = {
      group,
      leftArm,
      rightArm,
      head,
      selfLight,
      updateTextures: (img) => {
        updateFace(img);
        paintChaserChestCanvas(chestCanvas, img);
        chestTex.needsUpdate = true;
      }
    };
  }

  _buildChaserEntity() {
    this.buildChaserMesh();
  }

  _createRemoteAvatar(playerState) {
    const group = new THREE.Group();
    const jacketColors = [0x1e4e79, 0x6d28d9, 0x047857, 0xb45309];
    const beanieColors = [0x991b1b, 0x1e293b, 0x065f46, 0x78350f];
    const colorIdx = Math.abs(playerState.id.split('').reduce((a, c) => a + c.charCodeAt(0), 0)) % jacketColors.length;

    const coatMat = new THREE.MeshStandardMaterial({ color: jacketColors[colorIdx], roughness: 0.76, metalness: 0.08 });
    const darkCoatMat = new THREE.MeshStandardMaterial({ color: 0x0f172a, roughness: 0.85 });
    const pantsMat = new THREE.MeshStandardMaterial({ color: 0x1e293b, roughness: 0.88 });
    const bootMat = new THREE.MeshStandardMaterial({ color: 0x291d16, roughness: 0.75, metalness: 0.15 });
    const skinMat = new THREE.MeshStandardMaterial({ color: 0xdab494, roughness: 0.68 });
    const packMat = new THREE.MeshStandardMaterial({ color: 0x3f3224, roughness: 0.86 });
    const beanieMat = new THREE.MeshStandardMaterial({ color: beanieColors[colorIdx], roughness: 0.85 });
    const eyeMat = new THREE.MeshBasicMaterial({ color: 0x111827 });

    // Anatomik Bacaklar + Botlar (Kalçadan mafsallı yürüyüş için pivotlu)
    const buildLegAssembly = (lx) => {
      const legPivot = new THREE.Group();
      legPivot.position.set(lx, 0.86, 0);

      // Uyluk
      const thigh = new THREE.Mesh(new THREE.CylinderGeometry(0.098, 0.082, 0.42, 12), pantsMat);
      thigh.position.set(0, -0.20, 0);
      legPivot.add(thigh);

      // Diz
      const knee = new THREE.Mesh(new THREE.SphereGeometry(0.080, 10, 10), pantsMat);
      knee.position.set(0, -0.41, 0.01);
      legPivot.add(knee);

      // Baldır
      const calf = new THREE.Mesh(new THREE.CylinderGeometry(0.080, 0.062, 0.36, 12), pantsMat);
      calf.position.set(0, -0.59, 0);
      legPivot.add(calf);

      // Outdoor Bot
      const bootAnkle = new THREE.Mesh(new THREE.CylinderGeometry(0.068, 0.072, 0.13, 10), bootMat);
      bootAnkle.position.set(0, -0.78, 0);
      legPivot.add(bootAnkle);

      const bootFoot = new THREE.Mesh(new THREE.SphereGeometry(0.074, 10, 8), bootMat);
      bootFoot.scale.set(0.95, 0.65, 1.75);
      bootFoot.position.set(0, -0.82, -0.045);
      legPivot.add(bootFoot);

      return legPivot;
    };

    const leftLeg = buildLegAssembly(-0.125);
    const rightLeg = buildLegAssembly(0.125);
    group.add(leftLeg, rightLeg);

    // Kalça ve Kemer
    const hips = new THREE.Mesh(new THREE.CylinderGeometry(0.21, 0.22, 0.18, 14), pantsMat);
    hips.scale.set(1.08, 1.0, 0.72);
    hips.position.y = 0.89;
    group.add(hips);

    const belt = new THREE.Mesh(new THREE.CylinderGeometry(0.22, 0.22, 0.055, 14), bootMat);
    belt.scale.set(1.1, 1.0, 0.74);
    belt.position.y = 0.96;
    group.add(belt);

    // Gövde (Outdoor Mont, Fermuar, Yaka ve Kapüşon)
    const torso = new THREE.Mesh(new THREE.CylinderGeometry(0.25, 0.21, 0.56, 16), coatMat);
    torso.scale.set(1.15, 1.0, 0.72);
    torso.position.y = 1.24;
    group.add(torso);

    const zipper = new THREE.Mesh(new THREE.BoxGeometry(0.035, 0.55, 0.025), darkCoatMat);
    zipper.position.set(0, 1.24, -0.182);
    group.add(zipper);

    const collar = new THREE.Mesh(new THREE.CylinderGeometry(0.135, 0.165, 0.12, 14), darkCoatMat);
    collar.position.set(0, 1.52, 0.01);
    group.add(collar);

    // Sırt Çantası (Gezgin Çantası + Uyku Tulumu Rulosu)
    const backpack = new THREE.Mesh(new THREE.BoxGeometry(0.36, 0.44, 0.18), packMat);
    backpack.position.set(0, 1.25, 0.23);
    group.add(backpack);

    const bedroll = new THREE.Mesh(new THREE.CylinderGeometry(0.065, 0.065, 0.38, 10), beanieMat);
    bedroll.rotation.z = Math.PI / 2;
    bedroll.position.set(0, 1.50, 0.22);
    group.add(bedroll);

    // Omuz Başları
    [-0.28, 0.28].forEach((sx) => {
      const shoulder = new THREE.Mesh(new THREE.SphereGeometry(0.095, 12, 10), coatMat);
      shoulder.position.set(sx, 1.46, 0);
      group.add(shoulder);
    });

    // Sol Kol (Yürürken doğal sallanan mafsallı kol ve el)
    const leftArm = new THREE.Group();
    leftArm.position.set(-0.29, 1.45, 0);
    const lUpper = new THREE.Mesh(new THREE.CylinderGeometry(0.068, 0.058, 0.30, 10), coatMat);
    lUpper.position.set(0, -0.15, 0);
    leftArm.add(lUpper);
    const lFore = new THREE.Mesh(new THREE.CylinderGeometry(0.056, 0.046, 0.28, 10), coatMat);
    lFore.position.set(0, -0.40, -0.03);
    lFore.rotation.x = 0.18;
    leftArm.add(lFore);
    const lHand = new THREE.Mesh(new THREE.SphereGeometry(0.048, 10, 8), skinMat);
    lHand.position.set(0, -0.55, -0.06);
    leftArm.add(lHand);
    group.add(leftArm);

    // Sağ Kol + El Feneri ve Gerçek Zamanlı Fener Işığı
    const flashPivot = new THREE.Group();
    flashPivot.position.set(0.29, 1.42, -0.02);

    const rUpper = new THREE.Mesh(new THREE.CylinderGeometry(0.068, 0.058, 0.26, 10), coatMat);
    rUpper.rotation.x = Math.PI / 2 - 0.35;
    rUpper.position.set(0, -0.05, -0.11);
    flashPivot.add(rUpper);

    const rFore = new THREE.Mesh(new THREE.CylinderGeometry(0.056, 0.048, 0.26, 10), coatMat);
    rFore.rotation.x = Math.PI / 2;
    rFore.position.set(0, -0.09, -0.32);
    flashPivot.add(rFore);

    const rHand = new THREE.Mesh(new THREE.SphereGeometry(0.048, 10, 8), skinMat);
    rHand.position.set(0, -0.09, -0.46);
    flashPivot.add(rHand);

    const torchMesh = new THREE.Mesh(
      new THREE.CylinderGeometry(0.034, 0.028, 0.24, 12),
      new THREE.MeshStandardMaterial({ color: 0x334155, metalness: 0.82, roughness: 0.3 })
    );
    torchMesh.rotation.x = Math.PI / 2;
    torchMesh.position.set(0, -0.09, -0.54);
    flashPivot.add(torchMesh);

    const remoteSpot = new THREE.SpotLight(0xfff1d6, 22, 34, Math.PI / 5.5, 0.58, 1.2);
    remoteSpot.position.set(0, -0.09, -0.64);
    flashPivot.add(remoteSpot);
    flashPivot.add(remoteSpot.target);
    remoteSpot.target.position.set(0, -0.09, -10);
    group.add(flashPivot);

    // Boyun, Yüz Hatlı Kafa (Burun, Gözler, Kulaklar) ve Bere (Beanie)
    const neck = new THREE.Mesh(new THREE.CylinderGeometry(0.072, 0.085, 0.14, 12), skinMat);
    neck.position.y = 1.57;
    group.add(neck);

    const headGroup = new THREE.Group();
    headGroup.position.y = 1.73;

    const headCore = new THREE.Mesh(new THREE.SphereGeometry(0.165, 16, 14), skinMat);
    headCore.scale.set(0.94, 1.12, 0.98);
    headGroup.add(headCore);

    // Kulaklar
    [-0.155, 0.155].forEach((ex) => {
      const ear = new THREE.Mesh(new THREE.SphereGeometry(0.032, 8, 8), skinMat);
      ear.scale.set(0.45, 1.2, 0.75);
      ear.position.set(ex, -0.01, 0);
      headGroup.add(ear);
    });

    // Burun ve Gözler (-Z yönüne bakar)
    const nose = new THREE.Mesh(new THREE.ConeGeometry(0.024, 0.075, 8), skinMat);
    nose.rotation.x = -Math.PI / 2 + 0.25;
    nose.position.set(0, -0.01, -0.165);
    headGroup.add(nose);

    [-0.058, 0.058].forEach((ex) => {
      const eye = new THREE.Mesh(new THREE.SphereGeometry(0.018, 8, 8), eyeMat);
      eye.position.set(ex, 0.025, -0.152);
      headGroup.add(eye);
    });

    // Bere (Beanie Şapka)
    const beanieDome = new THREE.Mesh(
      new THREE.SphereGeometry(0.172, 16, 12, 0, Math.PI * 2, 0, Math.PI * 0.58),
      beanieMat
    );
    beanieDome.position.y = 0.02;
    beanieDome.rotation.x = 0.15;
    headGroup.add(beanieDome);

    const beanieRim = new THREE.Mesh(new THREE.CylinderGeometry(0.172, 0.172, 0.06, 16), beanieMat);
    beanieRim.position.set(0, 0.055, 0.01);
    beanieRim.rotation.x = 0.15;
    headGroup.add(beanieRim);

    group.add(headGroup);

    // İsim Etiketi Sprite
    const tagTex = createNameTagTexture(playerState.name, !!playerState.imprisoned);
    const tagSprite = new THREE.Sprite(
      new THREE.SpriteMaterial({ map: tagTex, transparent: true, depthTest: false })
    );
    tagSprite.position.set(0, 2.28, 0);
    tagSprite.scale.set(1.85, 0.42, 1);
    group.add(tagSprite);

    this.scene.add(group);
    const entry = {
      group,
      leftLeg,
      rightLeg,
      leftArm,
      flashPivot,
      remoteSpot,
      tagSprite,
      lastTagState: !!playerState.imprisoned,
      lastName: playerState.name,
      renderX: playerState.x,
      renderZ: playerState.z,
      renderYaw: playerState.yaw || 0,
      walkPhase: 0
    };
    this.remoteAvatars.set(playerState.id, entry);
    return entry;
  }

  _clearRemoteAvatars() {
    for (const av of this.remoteAvatars.values()) {
      this.scene.remove(av.group);
      av.group.traverse((obj) => {
        if (obj.geometry) obj.geometry.dispose();
        if (obj.material) {
          if (obj.material.map) obj.material.map.dispose();
          obj.material.dispose();
        }
      });
    }
    this.remoteAvatars.clear();
  }

  // ---------------- LOBİ & UI OLAYLARI ----------------
  _bindUIEvents() {
    this.dom.btnHost.addEventListener('click', () => this.startHost());
    this.dom.btnJoin.addEventListener('click', () => this.startJoin());
    this.dom.joinInput.addEventListener('keydown', (e) => {
      if (e.key === 'Enter') this.startJoin();
    });

    document.querySelectorAll('.chip-btn').forEach((btn) => {
      btn.addEventListener('click', () => {
        this.dom.joinInput.value = btn.dataset.fill;
      });
    });

    this.dom.btnCopyCode.addEventListener('click', () => {
      copyText(this.roomCode, this.dom.btnCopyCode);
    });

    this.dom.btnStartGame.addEventListener('click', () => {
      if (this.role === 'host') this.hostStartRound();
    });

    this.dom.btnLeaveRoom.addEventListener('click', () => this.leaveRoom());
    this.dom.btnRestartRound.addEventListener('click', () => {
      if (this.role === 'host') this.hostStartRound();
    });
    this.dom.btnBackLobby.addEventListener('click', () => this.leaveRoom());

    this.dom.pointerLockOverlay.addEventListener('click', () => {
      this.sound.ensureContext();
      if (this.phase === 'PLAYING' && this.jumpscareTimer <= 0) {
        this.dom.canvas.requestPointerLock();
      }
    });

    document.addEventListener('pointerlockchange', () => {
      this.pointerLocked = document.pointerLockElement === this.dom.canvas;
      if (this.phase === 'PLAYING') {
        this.dom.pointerLockOverlay.classList.toggle('hidden', this.pointerLocked);
      }
    });

    window.addEventListener('beforeunload', () => this._cleanupNetwork());
  }

  _bindGameInputs() {
    window.addEventListener('keydown', (e) => {
      if (this.phase !== 'PLAYING') return;
      this.sound.ensureContext();

      if (this.lockpick.active && !e.repeat) {
        if (e.code === 'Space' || e.code === 'KeyE') {
          e.preventDefault();
          this._handleLockpickPress();
          return;
        }
        if (e.code === 'Escape') {
          this._closeLockpickMiniGame();
          return;
        }
      }

      if (e.code === 'KeyF' && !e.repeat) {
        this._toggleFlashlight();
      } else if (e.code === 'KeyE' && !e.repeat) {
        this._tryInteract();
      }
      this.keys.add(e.code);
    });

    window.addEventListener('keyup', (e) => {
      this.keys.delete(e.code);
    });

    window.addEventListener('blur', () => {
      this.keys.clear();
    });

    window.addEventListener('mousemove', (e) => {
      if (this.phase !== 'PLAYING' || !this.pointerLocked) return;
      const sens = 0.0022;
      this.localPlayer.yaw -= e.movementX * sens;
      this.localPlayer.pitch = clamp(
        this.localPlayer.pitch - e.movementY * sens,
        -Math.PI / 2 + 0.08,
        Math.PI / 2 - 0.08
      );
    });
  }

  // ---------------- AĞ KATMANI (HOST: WS + PEERJS) ----------------
  async startHost() {
    this.sound.ensureContext();
    this.dom.hostError.classList.add('hidden');
    this.dom.btnHost.disabled = true;

    try {
      const { wss, port } = await this._startWebSocketServer(DEFAULT_WS_PORT);
      this.wss = wss;
      this.wsPort = port;
    } catch (err) {
      this.dom.btnHost.disabled = false;
      this.dom.hostError.textContent = `WebSocket sunucusu başlatılamadı: ${err.message}`;
      this.dom.hostError.classList.remove('hidden');
      return;
    }

    this.role = 'host';
    this.phase = 'LOBBY';
    this.localId = 'host';
    this.hostClients.clear();
    this.players.clear();

    const hostName = this._getNickname();
    this.players.set(this.localId, this._makePlayerState(this.localId, hostName, true, 'Host'));

    this._initHostPeerJS();
    this._showWaitingRoom(true);
    this._renderWaitingRoomAddresses();
    this._renderLobbyPlayers();
  }

  _startWebSocketServer(port) {
    return new Promise((resolve, reject) => {
      const wss = new WebSocketServer({ host: '0.0.0.0', port });
      const onError = (err) => {
        if (err.code === 'EADDRINUSE' && port < MAX_WS_PORT) {
          wss.close();
          resolve(this._startWebSocketServer(port + 1));
        } else {
          reject(err);
        }
      };

      wss.once('error', onError);
      wss.once('listening', () => {
        wss.removeListener('error', onError);
        wss.on('connection', (ws) => this._handleIncomingWebSocket(ws));
        resolve({ wss, port });
      });
    });
  }

  _initHostPeerJS(retryCount = 0) {
    this.roomCode = String(Math.floor(10000 + Math.random() * 90000));
    this.dom.roomCodeDisplay.textContent = this.roomCode;
    this.dom.peerStatusBadge.className = 'peer-status';
    this.dom.peerStatusBadge.textContent = 'PeerJS bulut sunucusuna bağlanılıyor...';

    const peer = new PeerCtor(PEER_PREFIX + this.roomCode, {
      config: { iceServers: ICE_SERVERS }
    });
    this.peer = peer;

    peer.on('open', () => {
      if (this.peer !== peer) return;
      this.dom.peerStatusBadge.className = 'peer-status ready';
      this.dom.peerStatusBadge.textContent = `🟢 İnternet Odası Hazır (Kod: ${this.roomCode})`;
    });

    peer.on('connection', (conn) => {
      this._handleIncomingPeerConnection(conn);
    });

    peer.on('error', (err) => {
      if (this.peer !== peer) return;
      if (err.type === 'unavailable-id' && retryCount < 4) {
        try { peer.destroy(); } catch {}
        this._initHostPeerJS(retryCount + 1);
        return;
      }
      this.dom.peerStatusBadge.className = 'peer-status';
      this.dom.peerStatusBadge.textContent =
        `⚠️ PeerJS bağlantısı kurulamadı (${err.type || 'ağ'}) — Yerel Ağ / IP:Port bağlantısı aktif`;
    });
  }

  _handleIncomingWebSocket(ws) {
    let assignedId = null;

    ws.on('message', (raw) => {
      let msg;
      try {
        msg = JSON.parse(raw.toString());
      } catch {
        return;
      }
      if (!assignedId && msg.type === 'JOIN') {
        assignedId = this._registerClient(msg.name, 'LAN / WS', {
          send: (obj) => {
            if (ws.readyState === 1) ws.send(JSON.stringify(obj));
          },
          close: () => {
            try { ws.close(); } catch {}
          }
        });
        return;
      }
      if (assignedId) this._handleHostMessage(assignedId, msg);
    });

    ws.on('close', () => {
      if (assignedId) this._unregisterClient(assignedId);
    });
    ws.on('error', () => {
      if (assignedId) this._unregisterClient(assignedId);
    });
  }

  _handleIncomingPeerConnection(conn) {
    let assignedId = null;
    const pendingQueue = [];
    const safeSend = (obj) => {
      const payload = JSON.stringify(obj);
      if (conn.open) {
        conn.send(payload);
      } else {
        pendingQueue.push(payload);
      }
    };

    conn.on('open', () => {
      while (pendingQueue.length > 0 && conn.open) {
        conn.send(pendingQueue.shift());
      }
    });

    conn.on('data', (raw) => {
      let msg = raw;
      if (typeof raw === 'string') {
        try { msg = JSON.parse(raw); } catch { return; }
      }
      if (!msg || typeof msg !== 'object') return;

      if (!assignedId && msg.type === 'JOIN') {
        assignedId = this._registerClient(msg.name, 'PeerJS', {
          send: safeSend,
          close: () => {
            try { conn.close(); } catch {}
          }
        });
        return;
      }
      if (assignedId) this._handleHostMessage(assignedId, msg);
    });

    conn.on('close', () => {
      if (assignedId) this._unregisterClient(assignedId);
    });
    conn.on('error', () => {
      if (assignedId) this._unregisterClient(assignedId);
    });
  }

  _registerClient(rawName, transportLabel, adapter) {
    if (this.players.size >= MAX_PLAYERS || this.phase !== 'LOBBY') {
      adapter.send({
        type: 'ERROR',
        message: this.phase !== 'LOBBY' ? 'Oyun zaten devam ediyor!' : 'Oda dolu (maksimum 4 oyuncu).'
      });
      setTimeout(() => adapter.close(), 150);
      return null;
    }

    const id = `p_${Math.random().toString(36).slice(2, 8)}`;
    const cleanName = String(rawName || 'Oyuncu').trim().slice(0, 18) || 'Oyuncu';
    const playerState = this._makePlayerState(id, cleanName, false, transportLabel);

    this.hostClients.set(id, { id, name: cleanName, transport: adapter });
    this.players.set(id, playerState);

    adapter.send({
      type: 'WELCOME',
      playerId: id,
      hostId: this.localId,
      roomCode: this.roomCode,
      phase: this.phase,
      seed: this.seed,
      players: Array.from(this.players.values())
    });

    this._broadcastLobbyUpdate();
    this._renderLobbyPlayers();
    return id;
  }

  _unregisterClient(id) {
    const existed = this.players.has(id);
    this.hostClients.delete(id);
    this.players.delete(id);
    if (!existed) return;

    if (this.phase === 'LOBBY') {
      this._broadcastLobbyUpdate();
      this._renderLobbyPlayers();
    } else if (this.phase === 'PLAYING') {
      if (!this.allPlayersReady) {
        this._hostCheckAllPlayersReady();
      }
      this._checkAllImprisoned();
    }
  }

  _broadcast(obj, excludeId = null) {
    for (const [id, client] of this.hostClients.entries()) {
      if (id === excludeId) continue;
      try {
        client.transport.send(obj);
      } catch {}
    }
  }

  _broadcastLobbyUpdate() {
    this._broadcast({
      type: 'LOBBY_UPDATE',
      roomCode: this.roomCode,
      players: Array.from(this.players.values())
    });
  }

  // ---------------- AĞ KATMANI (CLIENT: WS VEYA PEERJS) ----------------
  startJoin() {
    this.sound.ensureContext();
    const raw = this.dom.joinInput.value.trim();
    if (!raw) {
      this._setJoinStatus('Lütfen 5 haneli Oda Kodu veya IP:Port girin.', true);
      return;
    }

    const clean = raw.replace(/^ws:\/\//i, '').trim();
    const isCode = /^\d{5}$/.test(clean) || new RegExp(`^${PEER_PREFIX}\\d{5}$`, 'i').test(clean);

    this.dom.btnJoin.disabled = true;
    this._setJoinStatus('Bağlanılıyor...', false);

    if (isCode) {
      const code = clean.slice(-5);
      this._connectViaPeerJS(code);
    } else {
      const wsTarget = clean.includes(':') ? clean : `${clean}:${DEFAULT_WS_PORT}`;
      this._connectViaWebSocket(wsTarget);
    }
  }

  _connectViaWebSocket(hostPort) {
    const ws = new window.WebSocket(`ws://${hostPort}`);
    let opened = false;

    const timeout = setTimeout(() => {
      if (!opened) {
        try { ws.close(); } catch {}
        this.dom.btnJoin.disabled = false;
        this._setJoinStatus(`Bağlantı zaman aşımına uğradı (${hostPort}).`, true);
      }
    }, 6500);

    ws.onopen = () => {
      opened = true;
      clearTimeout(timeout);
      this.role = 'client';
      this.roomCode = hostPort;
      this.clientSocket = {
        send: (obj) => {
          if (ws.readyState === window.WebSocket.OPEN) ws.send(JSON.stringify(obj));
        },
        close: () => {
          try { ws.close(); } catch {}
        }
      };
      this.clientSocket.send({ type: 'JOIN', name: this._getNickname() });
    };

    ws.onmessage = (ev) => {
      let msg;
      try { msg = JSON.parse(ev.data); } catch { return; }
      this._handleClientMessage(msg);
    };

    ws.onerror = () => {
      clearTimeout(timeout);
      this.dom.btnJoin.disabled = false;
      if (!opened) this._setJoinStatus(`WebSocket bağlantısı başarısız: ${hostPort}`, true);
    };

    ws.onclose = () => {
      clearTimeout(timeout);
      if (this.role === 'client') {
        this._handleDisconnectFromHost();
      }
    };
  }

  _connectViaPeerJS(code) {
    const targetPeerId = PEER_PREFIX + code;
    const peer = new PeerCtor({ config: { iceServers: ICE_SERVERS } });
    this.peer = peer;
    let connected = false;

    const timeout = setTimeout(() => {
      if (!connected) {
        try { peer.destroy(); } catch {}
        this.dom.btnJoin.disabled = false;
        this._setJoinStatus(`Oda bulunamadı veya bağlantı zaman aşımı (Kod: ${code}).`, true);
      }
    }, 11000);

    peer.on('open', () => {
      const conn = peer.connect(targetPeerId, { reliable: true });
      conn.on('open', () => {
        connected = true;
        clearTimeout(timeout);
        this.role = 'client';
        this.roomCode = code;
        this.clientSocket = {
          send: (obj) => {
            if (conn.open) conn.send(JSON.stringify(obj));
          },
          close: () => {
            try { conn.close(); } catch {}
          }
        };
        this.clientSocket.send({ type: 'JOIN', name: this._getNickname() });
      });

      conn.on('data', (raw) => {
        let msg = raw;
        if (typeof raw === 'string') {
          try { msg = JSON.parse(raw); } catch { return; }
        }
        if (msg && typeof msg === 'object') this._handleClientMessage(msg);
      });

      conn.on('close', () => {
        if (this.role === 'client') this._handleDisconnectFromHost();
      });

      conn.on('error', () => {
        if (!connected) {
          clearTimeout(timeout);
          this.dom.btnJoin.disabled = false;
          this._setJoinStatus('PeerJS veri kanalı açılamadı.', true);
        }
      });
    });

    peer.on('error', (err) => {
      clearTimeout(timeout);
      this.dom.btnJoin.disabled = false;
      this._setJoinStatus(`PeerJS hatası: ${err.type || err.message}`, true);
    });
  }

  _setJoinStatus(text, isError) {
    this.dom.joinStatus.textContent = text;
    this.dom.joinStatus.className = isError ? 'status-msg error' : 'status-msg';
    this.dom.joinStatus.classList.remove('hidden');
  }

  _handleDisconnectFromHost() {
    this.leaveRoom();
    this._setJoinStatus('Oda kurucusuyla bağlantı kesildi.', true);
  }

  // ---------------- HOST OYUN MANTIĞI & MESAJ İŞLEME ----------------
  _makePlayerState(id, name, isHost, transport) {
    return {
      id,
      name,
      isHost,
      transport,
      x: CAMP_POS.x,
      z: CAMP_POS.z,
      yaw: 0,
      pitch: 0,
      flashlightOn: true,
      sprinting: false,
      moving: false,
      imprisoned: false,
      hidden: false,
      ready: false,
      epoch: 0,
      collected: 0,
      rescues: 0,
      caughtCount: 0
    };
  }

  hostStartRound() {
    if (this.role !== 'host') return;
    if (this.pendingLoseTimer) {
      clearTimeout(this.pendingLoseTimer);
      this.pendingLoseTimer = null;
    }

    this.seed = Math.floor(100000 + Math.random() * 899999);
    const rng = mulberry32(this.seed);
    const relicLocs = this._generateRelicLocations(rng);
    this.items = relicLocs.map((pos, idx) => ({
      id: idx,
      kind: pos.kind || (idx < FLAG_TOTAL ? 'flag' : 'arrow'),
      x: pos.x,
      z: pos.z,
      collected: false
    }));

    // Oyuncuları kamp ateşinin etrafına yerleştir (ateşe dönük, herkes [E] basana kadar hazır beklenir)
    const playerList = Array.from(this.players.values());
    playerList.forEach((p, idx) => {
      const angle = (idx / Math.max(1, playerList.length)) * Math.PI * 2;
      p.x = CAMP_POS.x + Math.cos(angle) * 2.2;
      p.z = CAMP_POS.z + Math.sin(angle) * 2.2;
      p.yaw = Math.atan2(p.x - CAMP_POS.x, p.z - CAMP_POS.z); // Kamp ateşine dönük
      p.pitch = -0.12;
      p.flashlightOn = true;
      p.imprisoned = false;
      p.hidden = false;
      p.ready = false;
      p.epoch = (p.epoch || 0) + 1;
      p.collected = 0;
      p.rescues = 0;
      p.caughtCount = 0;
    });

    this.allPlayersReady = false;
    this.graceTimer = GRACE_SECONDS;
    this.roundElapsed = 0;
    this.stats = { catches: 0, rescues: 0 };
    this.chaser = {
      active: false,
      x: CHASER_SPAWN.x,
      z: CHASER_SPAWN.z,
      yaw: 0,
      targetX: CHASER_SPAWN.x,
      targetZ: CHASER_SPAWN.z,
      targetYaw: 0,
      targetPlayerId: null,
      lastSeenPos: null,
      memoryTimer: 0,
      abandonTimer: 0,
      wanderTarget: null,
      wanderTimer: 0,
      stuckDir: 1,
      stuckTimer: 0,
      retreatPause: 0,
      animPhase: 0
    };

    const payload = {
      type: 'GAME_START',
      seed: this.seed,
      items: this.items,
      players: playerList,
      allPlayersReady: false,
      graceTimer: this.graceTimer
    };
    this._broadcast(payload);
    this._enterPlayingPhase(payload);
  }

  _handleHostMessage(playerId, msg) {
    const p = this.players.get(playerId);
    if (!p) return;

    switch (msg.type) {
      case 'PLAYER_INPUT': {
        if (this.phase !== 'PLAYING') break;
        // Eğer istemci eski epoch'tan konum yolladıysa yoksay
        if (typeof msg.epoch === 'number' && msg.epoch < p.epoch) break;

        p.yaw = Number(msg.yaw) || 0;
        p.pitch = Number(msg.pitch) || 0;
        p.flashlightOn = p.hidden ? false : !!msg.flashlightOn;

        // Herkes kamp ateşinde [E] ile hazır olmadan hareket kilitlidir
        if (!this.allPlayersReady) {
          p.moving = false;
          p.sprinting = false;
          p.hidden = false;
          break;
        }

        let nx = Number(msg.x);
        let nz = Number(msg.z);
        if (!Number.isFinite(nx) || !Number.isFinite(nz)) break;

        if (p.imprisoned) {
          nx = clamp(nx, -PRISON_HALF + 0.45, PRISON_HALF - 0.45);
          nz = clamp(nz, -PRISON_HALF + 0.45, PRISON_HALF - 0.45);
          p.hidden = false;
        } else {
          nx = clamp(nx, -FENCE_LIMIT, FENCE_LIMIT);
          nz = clamp(nz, -FENCE_LIMIT, FENCE_LIMIT);
          const wasHidden = !!p.hidden;
          p.hidden = !!msg.hidden;
          if (!wasHidden && p.hidden) {
            this._onPlayerEnteredHiding(p);
          }
        }

        p.x = nx;
        p.z = nz;
        p.sprinting = p.hidden ? false : !!msg.sprinting;
        p.moving = p.hidden ? false : !!msg.moving;
        break;
      }
      case 'PLAYER_READY': {
        if (this.phase !== 'PLAYING') break;
        this._hostSetPlayerReady(p);
        break;
      }
      case 'COLLECT_ITEM': {
        if (this.phase !== 'PLAYING') break;
        this._hostProcessCollectItem(p, msg.itemId);
        break;
      }
      case 'RESCUE_PRISON': {
        if (this.phase !== 'PLAYING') break;
        this._hostProcessRescue(p);
        break;
      }
      default:
        break;
    }
  }

  _hostProcessCollectItem(player, itemId) {
    if (player.imprisoned) return;
    const item = this.items.find((it) => it.id === itemId);
    if (!item || item.collected) return;
    if (dist2D(player.x, player.z, item.x, item.z) > 4.2) return;

    item.collected = true;
    player.collected += 1;
    const collectedCount = this.items.filter((it) => it.collected).length;
    const flagCount = this.items.filter((it, idx) => (it.kind === 'flag' || idx < FLAG_TOTAL) && it.collected).length;
    const arrowCount = this.items.filter((it, idx) => (it.kind === 'arrow' || idx >= FLAG_TOTAL) && it.collected).length;

    const ev = {
      type: 'COLLECT_ITEM',
      itemId: item.id,
      itemKind: item.kind || (item.id < FLAG_TOTAL ? 'flag' : 'arrow'),
      playerId: player.id,
      playerName: player.name,
      collectedCount,
      flagCount,
      arrowCount
    };
    this._broadcast(ev);
    this._applyCollectEvent(ev);
  }

  _hostProcessRescue(rescuer) {
    if (rescuer.imprisoned) return;
    if (dist2D(rescuer.x, rescuer.z, PRISON_POS.x, PRISON_POS.z) > 5.4) return;

    const prisoners = Array.from(this.players.values()).filter((pl) => pl.imprisoned);
    if (prisoners.length === 0) return;

    prisoners.forEach((pl, idx) => {
      pl.imprisoned = false;
      pl.epoch += 1;
      // Kafesin hemen önündeki açık kapı önüne güvenli şekilde çıkar
      pl.x = -0.8 + (idx % 3) * 0.8;
      pl.z = PRISON_HALF + 1.1 + Math.floor(idx / 3) * 0.7;
    });
    rescuer.rescues += prisoners.length;
    this.stats.rescues += prisoners.length;

    const ev = {
      type: 'RESCUE_PRISON',
      rescuerId: rescuer.id,
      rescuerName: rescuer.name,
      freedPlayers: prisoners.map((pl) => ({ id: pl.id, x: pl.x, z: pl.z, epoch: pl.epoch }))
    };
    this._broadcast(ev);
    this._applyRescueEvent(ev);
  }

  _hostSetPlayerReady(player) {
    if (!player || player.ready || this.allPlayersReady) return;
    player.ready = true;
    this._hostCheckAllPlayersReady();
  }

  _hostCheckAllPlayersReady() {
    if (this.allPlayersReady || this.players.size === 0) return;
    const allReady = Array.from(this.players.values()).every((pl) => pl.ready);
    if (allReady) {
      this.allPlayersReady = true;
      const ev = { type: 'ALL_READY' };
      this._broadcast(ev);
      this._applyAllReadyEvent();
    }
  }

  _hostTickSimulation(dt) {
    if (this.phase !== 'PLAYING') return;

    // Herkes kamp ateşinde [E] tuşuna basıp hazır olmadan oyun ve sayaç başlamaz
    if (this.allPlayersReady) {
      this.roundElapsed += dt;

      // 1. Kovalayan Doğuş Sayacı (10 sn)
      if (!this.chaser.active) {
        this.graceTimer = Math.max(0, this.graceTimer - dt);
        if (this.graceTimer <= 0) {
          this.chaser.active = true;
          this.chaser.x = CHASER_SPAWN.x;
          this.chaser.z = CHASER_SPAWN.z;
          this._broadcastChaserSpawn();
        }
      } else {
        this._updateChaserAI(dt);
      }

      // 2. Zafer Kontrolü (15 Türk Bayrağı + 6 Ok toplanınca Anıtkabir (-102, 0, -102) ışıkları yanar)
      const collectedCount = this.items.filter((it) => it.collected).length;
      if (collectedCount >= RELIC_TOTAL) {
        for (const p of this.players.values()) {
          if (!p.imprisoned && !p.hidden && dist2D(p.x, p.z, EXIT_POS.x, EXIT_POS.z) <= 10.5) {
            this._hostFinishRound('WIN', `${p.name} ve ekibi ışıkları yanan Anıtkabir'e ulaşarak bölümü kazandı!`);
            break;
          }
        }
      }
    }

    // 3. STATE_SNAPSHOT Yayını (~20Hz)
    this.snapshotAccum += dt;
    if (this.snapshotAccum >= 0.05) {
      this.snapshotAccum = 0;
      this._broadcast({
        type: 'STATE_SNAPSHOT',
        allPlayersReady: this.allPlayersReady,
        graceTimer: this.graceTimer,
        roundElapsed: this.roundElapsed,
        chaser: {
          active: this.chaser.active,
          x: this.chaser.x,
          z: this.chaser.z,
          yaw: this.chaser.yaw
        },
        players: Array.from(this.players.values()),
        items: this.items
      });
    }
  }

  _broadcastChaserSpawn() {
    this.sound.playChaserSpawnHorn();
  }

  _onPlayerEnteredHiding(player) {
    if (!this.chaser.active) return;
    const nearChaser = dist2D(this.chaser.x, this.chaser.z, player.x, player.z) < 32;
    if (this.chaser.targetPlayerId === player.id || nearChaser) {
      this.chaser.targetPlayerId = null;
      this.chaser.lastSeenPos = null;
      this.chaser.memoryTimer = 0;
      this.chaser.abandonTimer = 4.5;
      this.chaser.wanderTarget = this._findWanderPointAwayFrom(player.x, player.z, 55, 95);
      this.chaser.wanderTimer = 7.0;
    }
  }

  _findWanderPointAwayFrom(ax, az, minR, maxR) {
    const awayBase = Math.atan2(this.chaser.z - az, this.chaser.x - ax);
    for (let i = 0; i < 36; i++) {
      const ang = awayBase + (Math.random() - 0.5) * 2.1;
      const rad = minR + Math.random() * (maxR - minR);
      const rx = clamp(ax + Math.cos(ang) * rad, -FENCE_LIMIT + 6, FENCE_LIMIT - 6);
      const rz = clamp(az + Math.sin(ang) * rad, -FENCE_LIMIT + 6, FENCE_LIMIT - 6);
      if (dist2D(rx, rz, ax, az) < 36) continue;
      if (dist2D(rx, rz, PRISON_POS.x, PRISON_POS.z) < 7) continue;
      const blocked = this.worldColliders.some((c) => dist2D(rx, rz, c.x, c.z) < c.r + 1.2);
      if (!blocked) return { x: rx, z: rz };
    }
    return this._findClearRetreatPoint(55, 95);
  }

  _updateChaserAI(dt) {
    if (this.chaser.retreatPause > 0) {
      this.chaser.retreatPause = Math.max(0, this.chaser.retreatPause - dt);
      return;
    }

    const collectedCount = this.items.filter((it) => it.collected).length;
    const baseSpeed = Math.min(6.5, 5.4 + collectedCount * 0.055);

    let goalX = null;
    let goalZ = null;
    let moveSpeed = baseSpeed;

    if (this.chaser.abandonTimer > 0) {
      this.chaser.abandonTimer = Math.max(0, this.chaser.abandonTimer - dt);
      if (
        !this.chaser.wanderTarget ||
        dist2D(this.chaser.x, this.chaser.z, this.chaser.wanderTarget.x, this.chaser.wanderTarget.z) < 3.5
      ) {
        this.chaser.wanderTarget = this._findWanderPointAwayFrom(this.chaser.x, this.chaser.z, 50, 90);
      }
      goalX = this.chaser.wanderTarget.x;
      goalZ = this.chaser.wanderTarget.z;
    } else {
      // FENER DUYARLI YAPAY ZEKA:
      // - Feneri AÇIK olan oyuncuyu çok uzaktan (95m, görüş açısındaysa 130m) fark eder ve öncelikli kovalar.
      // - Feneri KAPALI olan oyuncuyu zifiri karanlıkta bulması çok daha zordur:
      //   Yalnızca çok yaklaşırsa (yürürken 13m, görüş açısında 18m, koşarken ayak sesinden 23m) fark edebilir!
      const lookX = Math.sin(this.chaser.yaw);
      const lookZ = Math.cos(this.chaser.yaw);

      let target = null;
      let bestScore = Infinity;
      for (const p of this.players.values()) {
        if (p.imprisoned || p.hidden) continue;
        const d = dist2D(this.chaser.x, this.chaser.z, p.x, p.z);
        const toPX = (p.x - this.chaser.x) / (d || 1);
        const toPZ = (p.z - this.chaser.z) / (d || 1);
        const dot = toPX * lookX + toPZ * lookZ;
        const inFrontCone = dot > 0.2;

        let detectRange;
        if (p.flashlightOn) {
          detectRange = inFrontCone ? 130 : 95;
        } else if (p.sprinting) {
          detectRange = inFrontCone ? 25 : 21;
        } else {
          detectRange = inFrontCone ? 18 : 13;
        }

        if (d <= detectRange) {
          // Feneri açık olan oyuncu karanlıkta parladığı için kovalayanın dikkatini çok daha fazla çeker
          const score = p.flashlightOn ? d * 0.58 : d * 1.15;
          if (score < bestScore) {
            bestScore = score;
            target = p;
          }
        }
      }

      if (target) {
        this.chaser.targetPlayerId = target.id;
        this.chaser.lastSeenPos = { x: target.x, z: target.z };
        this.chaser.memoryTimer = 3.2;
        goalX = target.x;
        goalZ = target.z;
        if (target.flashlightOn) {
          moveSpeed = baseSpeed * 1.04;
        }
      } else if (this.chaser.lastSeenPos && this.chaser.memoryTimer > 0) {
        // Oyuncu fenerini kapatıp karanlığa karıştıysa son görüldüğü noktayı 3 saniye kontrol et, bulamazsa vazgeç
        this.chaser.memoryTimer = Math.max(0, this.chaser.memoryTimer - dt);
        goalX = this.chaser.lastSeenPos.x;
        goalZ = this.chaser.lastSeenPos.z;
        moveSpeed = baseSpeed * 0.92;
        if (
          this.chaser.memoryTimer <= 0 ||
          dist2D(this.chaser.x, this.chaser.z, goalX, goalZ) < 2.6
        ) {
          this.chaser.lastSeenPos = null;
          this.chaser.memoryTimer = 0;
          this.chaser.targetPlayerId = null;
        }
      } else {
        // Görünürde kimse yoksa (herkes fenerini kapatıp uzakta gizlendiyse veya saklanıyorsa) ormanda devriye gez
        this.chaser.targetPlayerId = null;
        this.chaser.wanderTimer -= dt;
        if (
          !this.chaser.wanderTarget ||
          this.chaser.wanderTimer <= 0 ||
          dist2D(this.chaser.x, this.chaser.z, this.chaser.wanderTarget.x, this.chaser.wanderTarget.z) < 3.5
        ) {
          this.chaser.wanderTarget = this._findWanderPointAwayFrom(this.chaser.x, this.chaser.z, 45, 95);
          this.chaser.wanderTimer = 7.0;
        }
        goalX = this.chaser.wanderTarget.x;
        goalZ = this.chaser.wanderTarget.z;
        moveSpeed = baseSpeed * 0.86;
      }
    }

    let dx = goalX - this.chaser.x;
    let dz = goalZ - this.chaser.z;
    const len = Math.hypot(dx, dz) || 1;
    dx /= len;
    dz /= len;

    // Merkez kafes etrafından dolaşma yönlendirmesi
    const prisonDist = dist2D(this.chaser.x, this.chaser.z, PRISON_POS.x, PRISON_POS.z);
    if (prisonDist < 4.6) {
      const awayX = (this.chaser.x - PRISON_POS.x) / (prisonDist || 1);
      const awayZ = (this.chaser.z - PRISON_POS.z) / (prisonDist || 1);
      dx += awayX * 0.9;
      dz += awayZ * 0.9;
      const n = Math.hypot(dx, dz) || 1;
      dx /= n;
      dz /= n;
    }

    if (this.chaser.stuckTimer > 0.25) {
      const perpX = -dz * this.chaser.stuckDir;
      const perpZ = dx * this.chaser.stuckDir;
      dx = dx * 0.45 + perpX * 0.85;
      dz = dz * 0.45 + perpZ * 0.85;
      const n = Math.hypot(dx, dz) || 1;
      dx /= n;
      dz /= n;
    }

    const prevX = this.chaser.x;
    const prevZ = this.chaser.z;
    const nextX = prevX + dx * moveSpeed * dt;
    const nextZ = prevZ + dz * moveSpeed * dt;

    // Ağaç, kaya, saklanma yeri ve sınır çarpışmaları
    const resolved = this._resolveWorldCollisions(nextX, nextZ, 0.55, false);
    const moved = dist2D(prevX, prevZ, resolved.x, resolved.z);
    if (moved < moveSpeed * dt * 0.22) {
      this.chaser.stuckTimer += dt;
      if (this.chaser.stuckTimer > 1.4) {
        this.chaser.stuckDir *= -1;
        this.chaser.stuckTimer = 0.3;
        if (!this.chaser.targetPlayerId) {
          this.chaser.wanderTarget = this._findWanderPointAwayFrom(prevX, prevZ, 45, 95);
        }
      }
    } else {
      this.chaser.stuckTimer = Math.max(0, this.chaser.stuckTimer - dt * 2);
    }

    this.chaser.x = resolved.x;
    this.chaser.z = resolved.z;
    this.chaser.yaw = Math.atan2(dx, dz);

    // Yakalama Kontrolü (< 2.2 birim, saklanan oyuncular yakalanmaz)
    for (const p of this.players.values()) {
      if (p.imprisoned || p.hidden) continue;
      if (dist2D(this.chaser.x, this.chaser.z, p.x, p.z) < 2.2) {
        this._hostCatchPlayer(p);
        break;
      }
    }
  }

  _hostCatchPlayer(player) {
    const prisonerCount = Array.from(this.players.values()).filter((pl) => pl.imprisoned).length;
    player.imprisoned = true;
    player.hidden = false;
    player.caughtCount += 1;
    player.epoch += 1;
    player.x = -0.8 + (prisonerCount % 3) * 0.8;
    player.z = -0.5 + Math.floor(prisonerCount / 3) * 0.9;
    this.stats.catches += 1;

    // Kovalayan hapishaneyi beklemesin: 55-85 birim uzağa çekilsin
    const retreatSpot = this._findClearRetreatPoint(55, 85);
    this.chaser.x = retreatSpot.x;
    this.chaser.z = retreatSpot.z;
    this.chaser.targetPlayerId = null;
    this.chaser.abandonTimer = 0;
    this.chaser.retreatPause = 1.5;

    const ev = {
      type: 'PLAYER_CAUGHT',
      playerId: player.id,
      playerName: player.name,
      x: player.x,
      z: player.z,
      epoch: player.epoch,
      chaserX: this.chaser.x,
      chaserZ: this.chaser.z
    };
    this._broadcast(ev);
    this._applyCaughtEvent(ev);
    this._checkAllImprisoned();
  }

  _findClearRetreatPoint(minR, maxR) {
    for (let i = 0; i < 40; i++) {
      const ang = Math.random() * Math.PI * 2;
      const rad = minR + Math.random() * (maxR - minR);
      const rx = clamp(Math.cos(ang) * rad, -FENCE_LIMIT + 4, FENCE_LIMIT - 4);
      const rz = clamp(Math.sin(ang) * rad, -FENCE_LIMIT + 4, FENCE_LIMIT - 4);
      if (dist2D(rx, rz, 0, 0) < 40) continue;
      const blocked = this.worldColliders.some((c) => dist2D(rx, rz, c.x, c.z) < c.r + 1.2);
      if (!blocked) return { x: rx, z: rz };
    }
    return { x: 0, z: -90 };
  }

  _checkAllImprisoned() {
    if (this.phase !== 'PLAYING' || this.players.size === 0) return;
    const anyFree = Array.from(this.players.values()).some((p) => !p.imprisoned);
    if (!anyFree && !this.pendingLoseTimer) {
      // Son yakalanan oyuncu 3.5 sn jumpscare + MP3 sesini tamamlasın
      this.pendingLoseTimer = setTimeout(() => {
        this.pendingLoseTimer = null;
        if (this.phase === 'PLAYING') {
          this._hostFinishRound('LOSE', 'Ekibin tüm üyeleri merkez hapishaneye kapatıldı.');
        }
      }, 3650);
    }
  }

  _hostFinishRound(outcome, subtitle) {
    if (this.phase === 'GAME_OVER') return;
    const payload = {
      type: 'GAME_OVER',
      outcome,
      subtitle,
      stats: {
        duration: this.roundElapsed,
        collected: this.items.filter((it) => it.collected).length,
        catches: this.stats.catches,
        rescues: this.stats.rescues,
        players: Array.from(this.players.values()).map((p) => ({
          name: p.name,
          collected: p.collected,
          rescues: p.rescues,
          caughtCount: p.caughtCount,
          imprisoned: p.imprisoned
        }))
      }
    };
    this._broadcast(payload);
    this._applyGameOver(payload);
  }

  // ---------------- İSTEMCİ MESAJ İŞLEYİCİ ----------------
  _handleClientMessage(msg) {
    switch (msg.type) {
      case 'ERROR': {
        this.dom.btnJoin.disabled = false;
        this._setJoinStatus(msg.message || 'Odaya katılınamadı.', true);
        this.leaveRoom(false);
        break;
      }
      case 'WELCOME': {
        this.localId = msg.playerId;
        this.roomCode = msg.roomCode || this.roomCode;
        this.seed = msg.seed;
        this.players.clear();
        (msg.players || []).forEach((pl) => this.players.set(pl.id, pl));
        this._showWaitingRoom(false);
        this._renderLobbyPlayers();
        break;
      }
      case 'LOBBY_UPDATE': {
        this.players.clear();
        (msg.players || []).forEach((pl) => this.players.set(pl.id, pl));
        this._renderLobbyPlayers();
        break;
      }
      case 'GAME_START': {
        this._enterPlayingPhase(msg);
        break;
      }
      case 'STATE_SNAPSHOT': {
        if (this.phase !== 'PLAYING') break;
        const wasActive = this.chaser.active;
        const wasReady = this.allPlayersReady;
        this.allPlayersReady = !!msg.allPlayersReady;
        if (!wasReady && this.allPlayersReady) {
          this._applyAllReadyEvent();
        }
        this.graceTimer = msg.graceTimer;
        this.roundElapsed = msg.roundElapsed;
        this.chaser.active = !!msg.chaser.active;
        this.chaser.targetX = msg.chaser.x;
        this.chaser.targetZ = msg.chaser.z;
        this.chaser.targetYaw = msg.chaser.yaw;
        if (!wasActive && this.chaser.active) {
          this.chaser.x = msg.chaser.x;
          this.chaser.z = msg.chaser.z;
          this._broadcastChaserSpawn();
        }
        if (Array.isArray(msg.items)) {
          this.items = msg.items;
        }
        (msg.players || []).forEach((srvP) => {
          this.players.set(srvP.id, srvP);
          if (srvP.id === this.localId && srvP.epoch > this.localPlayer.epoch) {
            this.localPlayer.epoch = srvP.epoch;
            this.localPlayer.imprisoned = !!srvP.imprisoned;
            this.localPlayer.hidden = false;
            this.localPlayer.hidingSpotId = -1;
            this.localPlayer.x = srvP.x;
            this.localPlayer.z = srvP.z;
          }
        });
        break;
      }
      case 'ALL_READY': {
        if (!this.allPlayersReady) {
          this.allPlayersReady = true;
          this._applyAllReadyEvent();
        }
        break;
      }
      case 'COLLECT_ITEM': {
        this._applyCollectEvent(msg);
        break;
      }
      case 'PLAYER_CAUGHT': {
        this._applyCaughtEvent(msg);
        break;
      }
      case 'RESCUE_PRISON': {
        this._applyRescueEvent(msg);
        break;
      }
      case 'GAME_OVER': {
        this._applyGameOver(msg);
        break;
      }
      default:
        break;
    }
  }

  // ---------------- ORTAK OYUN OLAYLARI ----------------
  _enterPlayingPhase(msg) {
    this.phase = 'PLAYING';
    this.seed = msg.seed;
    this.items = (msg.items || []).map((it) => ({ ...it }));
    this.players.clear();
    (msg.players || []).forEach((pl) => this.players.set(pl.id, pl));

    this._clearRemoteAvatars();
    this.buildWorld(this.seed);

    const me = this.players.get(this.localId);
    this.localPlayer.x = me ? me.x : CAMP_POS.x;
    this.localPlayer.z = me ? me.z : CAMP_POS.z + 2.2;
    this.localPlayer.yaw = me ? me.yaw : 0;
    this.localPlayer.pitch = -0.12;
    this.localPlayer.flashlightOn = true;
    this.localPlayer.battery = 100;
    this.localPlayer.stamina = 100;
    this.localPlayer.exhausted = false;
    this.localPlayer.imprisoned = false;
    this.localPlayer.hidden = false;
    this.localPlayer.hidingSpotId = -1;
    this.localPlayer.hideTimer = 0;
    this.localPlayer.hideCooldown = 0;
    this.localPlayer.breathSoundAccum = 0;
    this.localPlayer.savedExitPos = null;
    this.localPlayer.epoch = me ? me.epoch : 1;
    this.allPlayersReady = !!msg.allPlayersReady;
    this._closeLockpickMiniGame();

    this.graceTimer = msg.graceTimer ?? GRACE_SECONDS;
    this.chaser.active = false;
    this.chaser.x = CHASER_SPAWN.x;
    this.chaser.z = CHASER_SPAWN.z;
    this.chaser.targetX = CHASER_SPAWN.x;
    this.chaser.targetZ = CHASER_SPAWN.z;
    this.chaser.targetPlayerId = null;
    this.chaser.lastSeenPos = null;
    this.chaser.memoryTimer = 0;
    this.chaser.abandonTimer = 0;
    this.chaser.wanderTarget = null;
    this.chaser.wanderTimer = 0;
    this.jumpscareTimer = 0;
    this.ambientSoundTimer = 4.0;
    this.animalSoundTimer = 14 + Math.random() * 10;
    this._stopJumpscareAudio();

    this.dom.lobbyScreen.classList.add('hidden');
    this.dom.gameoverModal.classList.add('hidden');
    this.dom.prisonOverlay.classList.add('hidden');
    this.dom.jumpscareOverlay.classList.add('hidden');
    if (this.dom.suffocationVignette) this.dom.suffocationVignette.style.opacity = '0';
    this.dom.gameHud.classList.remove('hidden');
    this.dom.pointerLockOverlay.classList.remove('hidden');

    this.sound.startWind();
    this._startChaseMusic();
  }

  _applyAllReadyEvent() {
    this.sound.playGrassRustle(1.1);
  }

  _applyCollectEvent(ev) {
    const item = this.items.find((it) => it.id === ev.itemId);
    if (item) item.collected = true;
    this.sound.playRelicCollect();

    if (ev.collectedCount >= RELIC_TOTAL) {
      this._showAlert('🏛️ Anıtkabir\'in ışıkları yandı!', 4500);
    }
  }

  _applyCaughtEvent(ev) {
    const p = this.players.get(ev.playerId);
    if (p) {
      p.imprisoned = true;
      p.hidden = false;
      p.x = ev.x;
      p.z = ev.z;
      p.epoch = ev.epoch;
    }

    if (typeof ev.chaserX === 'number') {
      this.chaser.x = ev.chaserX;
      this.chaser.z = ev.chaserZ;
      this.chaser.targetX = ev.chaserX;
      this.chaser.targetZ = ev.chaserZ;
    }

    if (ev.playerId === this.localId) {
      this.localPlayer.imprisoned = true;
      this.localPlayer.hidden = false;
      this.localPlayer.hidingSpotId = -1;
      this.localPlayer.hideTimer = 0;
      this.localPlayer.x = ev.x;
      this.localPlayer.z = ev.z;
      this.localPlayer.epoch = ev.epoch;
      this._closeLockpickMiniGame();
      if (this.dom.suffocationVignette) this.dom.suffocationVignette.style.opacity = '0';
      this.triggerJumpscare();
    } else {
      this._showAlert(`⛓️ ${ev.playerName} yakalandı ve merkez kafese atıldı!`, 4200);
    }
  }

  _applyRescueEvent(ev) {
    this._closeLockpickMiniGame();
    this.sound.playPrisonUnlock();
    (ev.freedPlayers || []).forEach((fp) => {
      const p = this.players.get(fp.id);
      if (p) {
        p.imprisoned = false;
        p.x = fp.x;
        p.z = fp.z;
        p.epoch = fp.epoch;
      }
      if (fp.id === this.localId) {
        this.localPlayer.imprisoned = false;
        this.localPlayer.x = fp.x;
        this.localPlayer.z = fp.z;
        this.localPlayer.epoch = fp.epoch;
        this.dom.prisonOverlay.classList.add('hidden');
      }
    });

    this._showAlert(`🔓 ${ev.rescuerName} hapishane kilidini kırdı! Herkes özgür!`, 4200);
  }

  _applyGameOver(msg) {
    this.phase = 'GAME_OVER';
    this.keys.clear();
    this.jumpscareTimer = 0;
    this.localPlayer.hidden = false;
    this.localPlayer.hidingSpotId = -1;
    this.localPlayer.hideTimer = 0;
    this._closeLockpickMiniGame();
    this.sound.stopWind();
    this._stopChaseMusic();
    this._stopJumpscareAudio();
    if (this.jumpscareHeadVisual) this.jumpscareHeadVisual.group.visible = false;
    this.dom.prisonOverlay.classList.add('hidden');
    this.dom.jumpscareOverlay.classList.add('hidden');
    this.dom.dangerVignette.style.opacity = '0';
    if (this.dom.suffocationVignette) this.dom.suffocationVignette.style.opacity = '0';
    this.dom.pointerLockOverlay.classList.add('hidden');

    if (document.pointerLockElement) {
      try { document.exitPointerLock(); } catch {}
    }

    const isWin = msg.outcome === 'WIN';
    if (isWin) this.sound.playVictory();

    this.dom.gameoverBadge.textContent = isWin ? 'ZAFER' : 'YENİLGİ';
    this.dom.gameoverBadge.className = isWin ? 'gameover-badge' : 'gameover-badge lose';
    this.dom.gameoverTitle.textContent = isWin ? 'ANITKABİR\'E ULAŞTINIZ!' : 'TÜM EKİP HAPSE ATILDI!';
    this.dom.gameoverSubtitle.textContent = msg.subtitle || '';

    const s = msg.stats || {};
    const rows = [
      `<div class="stat-row"><span>Geçen Süre</span><strong>${formatDuration(s.duration || 0)}</strong></div>`,
      `<div class="stat-row"><span>Toplanan Bayrak & Ok</span><strong>${s.collected || 0} / ${RELIC_TOTAL}</strong></div>`,
      `<div class="stat-row"><span>Toplam Yakalanma</span><strong>${s.catches || 0}</strong></div>`,
      `<div class="stat-row"><span>Kafesten Kurtarma</span><strong>${s.rescues || 0}</strong></div>`
    ];
    (s.players || []).forEach((pl) => {
      rows.push(
        `<div class="stat-row"><span>${escapeHtml(pl.name)}</span><span>Toplanan: ${pl.collected} • Kurtarma: ${pl.rescues} • Yakalanma: ${pl.caughtCount}</span></div>`
      );
    });
    this.dom.gameoverStats.innerHTML = rows.join('');

    this.dom.btnRestartRound.classList.toggle('hidden', this.role !== 'host');
    this.dom.clientRestartNote.classList.toggle('hidden', this.role === 'host');
    this.dom.gameoverModal.classList.remove('hidden');
  }

  _startChaseMusic() {
    if (this.chaseMusicAudio) {
      try {
        this.chaseMusicAudio.currentTime = 0;
        this.chaseMusicAudio.volume = 0;
        const p = this.chaseMusicAudio.play();
        if (p && p.catch) p.catch(() => {});
      } catch {}
    }
    this._startCloseMarchTrack();
  }

  _startCloseMarchTrack() {
    this._stopCloseMarchTrack();
    if (!this.closeMarchTracks || this.closeMarchTracks.length === 0) return;
    const track = this.closeMarchTracks[this.closeMarchIndex % this.closeMarchTracks.length];
    this.activeCloseMarchAudio = track;
    try {
      track.currentTime = 0;
      track.volume = 0;
      const p = track.play();
      if (p && p.catch) p.catch(() => {});
    } catch {}
  }

  _advanceCloseMarchTrack() {
    this.closeMarchIndex = (this.closeMarchIndex + 1) % this.closeMarchTracks.length;
    this._startCloseMarchTrack();
  }

  _stopCloseMarchTrack() {
    if (!this.closeMarchTracks) return;
    this.closeMarchTracks.forEach((a) => {
      try {
        a.pause();
        a.currentTime = 0;
        a.volume = 0;
      } catch {}
    });
    this.activeCloseMarchAudio = null;
  }

  _stopChaseMusic() {
    if (this.chaseMusicAudio) {
      try {
        this.chaseMusicAudio.pause();
        this.chaseMusicAudio.currentTime = 0;
      } catch {}
    }
    this._stopCloseMarchTrack();
    if (this.animalAmbientTracks) {
      this.animalAmbientTracks.forEach((a) => {
        try {
          a.pause();
          a.currentTime = 0;
        } catch {}
      });
    }
    if (this.dom.canvas) this.dom.canvas.style.transform = '';
    if (this.dom.gameHud) this.dom.gameHud.style.transform = '';
  }

  // Gençliğe Hitabe: 95 metreden itibaren duyulmaya başlar (95m dışında 0)
  _computeChaseMusicVolume(d) {
    if (!this.chaser.active || d >= 95) return 0;
    if (d >= 62) return 0.22 * ((95 - d) / 33);
    if (d >= 34) return 0.22 + (0.55 - 0.22) * ((62 - d) / 28);
    if (d >= 12) return 0.55 + (0.88 - 0.55) * ((34 - d) / 22);
    if (d >= 4) return 0.88 + (1.0 - 0.88) * ((12 - d) / 8);
    return 1.0;
  }

  // Diğer 3 Marş (10yıl1, 10yıl2, izmir): SADECE Atatürk çok yaklaştığında (< 24m) duyulabilir
  _computeCloseMarchVolume(d) {
    if (!this.chaser.active || d >= 24) return 0;
    if (d >= 14) return 0.32 * ((24 - d) / 10);
    if (d >= 4) return 0.32 + (0.96 - 0.32) * ((14 - d) / 10);
    return 0.98;
  }

  _tickAmbientForestSounds(dt, elapsed) {
    // 1) Sürekli rüzgar uğultusu
    this.sound.updateWind(elapsed);

    // 2) Doğal rüzgar esintisi ve çimen hışırtısı (8-bit sesler kaldırıldı)
    this.ambientSoundTimer -= dt;
    if (this.ambientSoundTimer <= 0) {
      this.ambientSoundTimer = 6.0 + Math.random() * 5.0;
      if (Math.random() < 0.55) {
        this.sound.playGrassRustle(0.85);
      } else {
        this.sound.playWindGust();
      }
    }

    // 3) music/ klasöründeki gerçek Wolf Howling ve Horror Crow MP3 sesleri (arada sırada, çok sık değil: 20-34 sn)
    this.animalSoundTimer -= dt;
    if (this.animalSoundTimer <= 0) {
      this.animalSoundTimer = 20.0 + Math.random() * 14.0;
      if (this.animalAmbientTracks && this.animalAmbientTracks.length > 0 && this.jumpscareTimer <= 0) {
        const track = this.animalAmbientTracks[this.animalAmbientIndex % this.animalAmbientTracks.length];
        this.animalAmbientIndex = (this.animalAmbientIndex + 1) % this.animalAmbientTracks.length;
        try {
          track.currentTime = 0;
          track.volume = 0.58;
          const p = track.play();
          if (p && p.catch) p.catch(() => {});
        } catch {}
      }
    }
  }

  _stopJumpscareAudio() {
    if (this.jumpscareAudioTimer) {
      clearTimeout(this.jumpscareAudioTimer);
      this.jumpscareAudioTimer = null;
    }
    if (this.activeJumpscareAudio) {
      try {
        this.activeJumpscareAudio.pause();
        this.activeJumpscareAudio.currentTime = 0;
      } catch {}
      this.activeJumpscareAudio = null;
    }
  }

  triggerJumpscare() {
    this._stopJumpscareAudio();
    this.jumpscareTimer = JUMPSCARE_DURATION;
    this.shakeTimer = JUMPSCARE_DURATION;
    this.shakePower = 0.26;
    if (this.dom.jumpscareFlash) this.dom.jumpscareFlash.style.opacity = '0';
    this.dom.jumpscareOverlay.classList.remove('hidden');

    const track = this.jumpscareTracks[this.jumpscareTrackIndex % this.jumpscareTracks.length];
    this.jumpscareTrackIndex = (this.jumpscareTrackIndex + 1) % this.jumpscareTracks.length;
    if (track) {
      this.activeJumpscareAudio = track;
      try {
        track.currentTime = 0;
        track.volume = 1.0;
        const p = track.play();
        if (p && p.catch) p.catch(() => {});
      } catch {}
      this.jumpscareAudioTimer = setTimeout(() => {
        this._stopJumpscareAudio();
      }, JUMPSCARE_AUDIO_MS);
    }
  }

  _triggerJumpscare() {
    this.triggerJumpscare();
  }

  _showAlert(text, durationMs = 3500) {
    this.dom.alertBanner.textContent = text;
    this.dom.alertBanner.classList.remove('hidden');
    if (this.alertTimer) clearTimeout(this.alertTimer);
    this.alertTimer = setTimeout(() => {
      this.dom.alertBanner.classList.add('hidden');
    }, durationMs);
  }

  // ---------------- LOBİ EKRANI GÜNCELLEMELERİ ----------------
  _showWaitingRoom(isHost) {
    this.dom.lobbyMain.classList.add('hidden');
    this.dom.waitingRoom.classList.remove('hidden');
    this.dom.hostConnInfo.classList.toggle('hidden', !isHost);
    this.dom.clientConnInfo.classList.toggle('hidden', isHost);
    this.dom.btnStartGame.classList.toggle('hidden', !isHost);
    this.dom.clientWaitMsg.classList.toggle('hidden', isHost);

    if (!isHost) {
      this.dom.clientRoomBadge.textContent = `Odaya Bağlanıldı: ${this.roomCode}`;
    }
  }

  _renderWaitingRoomAddresses() {
    const addrs = getLocalNetworkAddresses(this.wsPort);
    this.dom.wsAddressesList.innerHTML = '';
    addrs.forEach((item) => {
      const row = document.createElement('div');
      row.className = 'ws-address-item';

      const meta = document.createElement('div');
      meta.className = 'ws-addr-meta';
      const lbl = document.createElement('span');
      lbl.className = 'ws-addr-label';
      lbl.textContent = item.label;
      const val = document.createElement('span');
      val.className = 'ws-addr-value';
      val.textContent = item.address;
      meta.append(lbl, val);

      const btn = document.createElement('button');
      btn.className = 'btn btn-sm btn-secondary';
      btn.textContent = 'Kopyala';
      btn.addEventListener('click', () => copyText(item.address, btn));

      row.append(meta, btn);
      this.dom.wsAddressesList.appendChild(row);
    });
  }

  _renderLobbyPlayers() {
    const list = Array.from(this.players.values());
    this.dom.playerCountBadge.textContent = `${list.length} / ${MAX_PLAYERS} Oyuncu`;
    this.dom.lobbyPlayerList.innerHTML = '';

    list.forEach((p) => {
      const li = document.createElement('li');
      li.className = 'lobby-player-item';
      const nameSpan = document.createElement('span');
      nameSpan.textContent = p.name + (p.id === this.localId ? ' (Sen)' : '');
      const tag = document.createElement('span');
      tag.className = p.isHost ? 'player-tag host' : 'player-tag';
      tag.textContent = p.isHost ? 'Kurucu' : (p.transport || 'Oyuncu');
      li.append(nameSpan, tag);
      this.dom.lobbyPlayerList.appendChild(li);
    });
  }

  leaveRoom(clearJoinStatus = true) {
    this._cleanupNetwork();
    this.role = null;
    this.phase = 'LOBBY';
    this.localId = null;
    this.players.clear();
    this._clearRemoteAvatars();
    this.jumpscareTimer = 0;
    this.localPlayer.hidden = false;
    this.localPlayer.hidingSpotId = -1;
    this.localPlayer.hideTimer = 0;
    this._closeLockpickMiniGame();
    this.sound.stopWind();
    this._stopChaseMusic();
    this._stopJumpscareAudio();
    if (this.jumpscareHeadVisual) this.jumpscareHeadVisual.group.visible = false;

    if (document.pointerLockElement) {
      try { document.exitPointerLock(); } catch {}
    }

    this.dom.gameHud.classList.add('hidden');
    this.dom.gameoverModal.classList.add('hidden');
    this.dom.prisonOverlay.classList.add('hidden');
    this.dom.jumpscareOverlay.classList.add('hidden');
    this.dom.dangerVignette.style.opacity = '0';
    if (this.dom.suffocationVignette) this.dom.suffocationVignette.style.opacity = '0';
    this.dom.waitingRoom.classList.add('hidden');
    this.dom.lobbyMain.classList.remove('hidden');
    this.dom.lobbyScreen.classList.remove('hidden');
    this.dom.btnHost.disabled = false;
    this.dom.btnJoin.disabled = false;
    if (clearJoinStatus) this.dom.joinStatus.classList.add('hidden');
  }

  _cleanupNetwork() {
    if (this.pendingLoseTimer) {
      clearTimeout(this.pendingLoseTimer);
      this.pendingLoseTimer = null;
    }
    for (const c of this.hostClients.values()) {
      c.transport.close();
    }
    this.hostClients.clear();

    if (this.wss) {
      try { this.wss.close(); } catch {}
      this.wss = null;
    }
    if (this.clientSocket) {
      this.clientSocket.close();
      this.clientSocket = null;
    }
    if (this.peer) {
      try { this.peer.destroy(); } catch {}
      this.peer = null;
    }
  }

  // ---------------- YEREL OYUNCU & ETKİLEŞİM ----------------
  _toggleFlashlight() {
    if (this.localPlayer.hidden) {
      this._showAlert('🚪 Saklanırken el fenerini açamazsın!', 1600);
      return;
    }
    if (!this.localPlayer.flashlightOn && this.localPlayer.battery < 6) {
      this._showAlert('🔋 Pil çok düşük! Şarj olması için biraz bekle.', 1800);
      return;
    }
    this.localPlayer.flashlightOn = !this.localPlayer.flashlightOn;
    this.sound.playFlashlightClick();
  }

  _getCurrentInteraction() {
    if (this.localPlayer.imprisoned || this.lockpick.active) return null;

    // Kamp ateşinde herkes [E] tuşuna basıp hazır olmadan harita gezilemez
    if (!this.allPlayersReady) {
      const total = Math.max(1, this.players.size);
      const readyCount = Array.from(this.players.values()).filter((p) => p.ready).length;
      const me = this.players.get(this.localId);
      if (me && me.ready) {
        return {
          type: 'CAMP_WAITING',
          label: `Hazır (${readyCount} / ${total})`
        };
      }
      return {
        type: 'CAMP_READY',
        label: `[E] Hazır Ol (${readyCount} / ${total})`
      };
    }

    if (this.localPlayer.hidden) {
      return {
        type: 'EXIT_HIDE',
        label: '[E] Dışarı Çık'
      };
    }

    // 1. Yakın Türk Bayrağı veya Ok (<= 3.3 birim)
    for (const item of this.items) {
      if (item.collected) continue;
      if (dist2D(this.localPlayer.x, this.localPlayer.z, item.x, item.z) <= 3.3) {
        const isArrow = item.kind === 'arrow' || item.id >= FLAG_TOTAL;
        return {
          type: 'ITEM',
          itemId: item.id,
          label: isArrow ? '[E] Oku Topla' : '[E] Türk Bayrağını Topla'
        };
      }
    }

    // 2. Saklanma Noktası (<= 3.3 birim)
    for (const spot of this.hidingSpots) {
      if (dist2D(this.localPlayer.x, this.localPlayer.z, spot.x, spot.z) <= 3.3) {
        if (this.localPlayer.hideCooldown > 0) {
          return {
            type: 'COOLDOWN_HIDE',
            label: `Nefesleniyorsun (${Math.ceil(this.localPlayer.hideCooldown)}s)`
          };
        }
        return {
          type: 'ENTER_HIDE',
          spotId: spot.id,
          label: '[E] Saklan'
        };
      }
    }

    // 3. Merkez Kafeste Hapiste Arkadaş Kurtarma (<= 4.8 birim)
    const hasPrisoner = Array.from(this.players.values()).some((p) => p.imprisoned);
    if (hasPrisoner && dist2D(this.localPlayer.x, this.localPlayer.z, PRISON_POS.x, PRISON_POS.z) <= 4.8) {
      return { type: 'RESCUE', label: '[E] Hapishanenin Kilidini Aç' };
    }

    return null;
  }

  _syncLocalPlayerState(sendImmediate = false) {
    const lp = this.localPlayer;
    const selfEntry = this.players.get(this.localId);
    if (selfEntry) {
      const wasHidden = !!selfEntry.hidden;
      selfEntry.x = lp.x;
      selfEntry.z = lp.z;
      selfEntry.yaw = lp.yaw;
      selfEntry.pitch = lp.pitch;
      selfEntry.flashlightOn = lp.flashlightOn;
      selfEntry.sprinting = lp.sprinting;
      selfEntry.moving = lp.moving;
      selfEntry.hidden = !!lp.hidden;
      if (this.role === 'host' && !wasHidden && selfEntry.hidden) {
        this._onPlayerEnteredHiding(selfEntry);
      }
    }

    if (sendImmediate && this.role === 'client' && this.clientSocket) {
      this.netSendAccum = 0;
      this.clientSocket.send({
        type: 'PLAYER_INPUT',
        seq: ++this.seqCounter,
        epoch: lp.epoch,
        x: lp.x,
        z: lp.z,
        yaw: lp.yaw,
        pitch: lp.pitch,
        flashlightOn: lp.flashlightOn,
        sprinting: lp.sprinting,
        moving: lp.moving,
        hidden: !!lp.hidden
      });
    }
  }

  _exitHidingSpot(forcedByBreath = false) {
    const lp = this.localPlayer;
    if (!lp.hidden) return;
    const spot = this.hidingSpots[lp.hidingSpotId];
    if (spot) {
      const exitDist = spot.colliderR + 0.72;
      const ex = spot.x + Math.sin(spot.rotY) * exitDist;
      const ez = spot.z + Math.cos(spot.rotY) * exitDist;
      const resolved = this._resolveWorldCollisions(ex, ez, 0.45, false);
      lp.x = resolved.x;
      lp.z = resolved.z;
      lp.yaw = spot.rotY + Math.PI;
    } else if (lp.savedExitPos) {
      const resolved = this._resolveWorldCollisions(lp.savedExitPos.x, lp.savedExitPos.z, 0.45, false);
      lp.x = resolved.x;
      lp.z = resolved.z;
    }
    lp.hidden = false;
    lp.hidingSpotId = -1;
    lp.hideTimer = 0;
    lp.savedExitPos = null;
    if (this.dom.suffocationVignette) this.dom.suffocationVignette.style.opacity = '0';

    if (forcedByBreath) {
      lp.hideCooldown = 3.8;
      this.sound.playGaspBreath();
      this._showAlert('🫁 NEFESİN TÜKENDİ! Havasız kaldığın için dışarı fırladın!', 3400);
    }
    this._syncLocalPlayerState(true);
  }

  _startLockpickMiniGame() {
    this.lockpick.active = true;
    this.lockpick.stage = 0;
    this.lockpick.cursor = 0.08;
    this.lockpick.dir = 1;
    this.lockpick.speed = 1.22;
    this._randomizeLockpickZone();
    this._renderLockpickUI();
    if (this.dom.lockpickModal) {
      this.dom.lockpickModal.classList.remove('hidden', 'fail-shake');
    }
  }

  _closeLockpickMiniGame() {
    this.lockpick.active = false;
    if (this.dom.lockpickModal) {
      this.dom.lockpickModal.classList.add('hidden');
      this.dom.lockpickModal.classList.remove('fail-shake');
    }
  }

  _randomizeLockpickZone() {
    this.lockpick.zoneWidth = Math.max(0.16, 0.23 - this.lockpick.stage * 0.025);
    this.lockpick.zoneStart = 0.14 + Math.random() * (0.72 - this.lockpick.zoneWidth);
  }

  _renderLockpickUI() {
    if (!this.dom.lockpickModal) return;
    if (this.dom.lockpickTitle) {
      this.dom.lockpickTitle.textContent = `Hapishanenin Kilidini Aç (${this.lockpick.stage} / 3)`;
    }
    if (this.dom.lockpickZone) {
      this.dom.lockpickZone.style.left = `${(this.lockpick.zoneStart * 100).toFixed(1)}%`;
      this.dom.lockpickZone.style.width = `${(this.lockpick.zoneWidth * 100).toFixed(1)}%`;
    }
    if (this.dom.lockpickCursor) {
      this.dom.lockpickCursor.style.left = `${(this.lockpick.cursor * 100).toFixed(1)}%`;
    }
    if (this.dom.lockpickPips) {
      this.dom.lockpickPips.forEach((pip, idx) => {
        pip.classList.toggle('done', idx < this.lockpick.stage);
      });
    }
  }

  _handleLockpickPress() {
    if (!this.lockpick.active) return;
    const c = this.lockpick.cursor;
    const hit = c >= this.lockpick.zoneStart - 0.015 && c <= this.lockpick.zoneStart + this.lockpick.zoneWidth + 0.015;

    if (hit) {
      this.lockpick.stage += 1;
      this.sound.playLockpickTick(true);
      if (this.lockpick.stage >= 3) {
        this._closeLockpickMiniGame();
        if (this.role === 'host') {
          const hostPlayer = this.players.get(this.localId);
          if (hostPlayer) this._hostProcessRescue(hostPlayer);
        } else if (this.clientSocket) {
          this.clientSocket.send({ type: 'RESCUE_PRISON' });
        }
        return;
      }
      this.lockpick.speed += 0.22;
      this._randomizeLockpickZone();
      this._renderLockpickUI();
    } else {
      this.sound.playLockpickTick(false);
      this.lockpick.stage = Math.max(0, this.lockpick.stage - 1);
      if (this.dom.lockpickModal) {
        this.dom.lockpickModal.classList.add('fail-shake');
        setTimeout(() => {
          if (this.dom.lockpickModal) this.dom.lockpickModal.classList.remove('fail-shake');
        }, 260);
      }
      this._randomizeLockpickZone();
      this._renderLockpickUI();
    }
  }

  _updateLockpickMiniGame(dt) {
    if (!this.lockpick.active) return;
    const hasPrisoner = Array.from(this.players.values()).some((p) => p.imprisoned);
    if (
      this.localPlayer.imprisoned ||
      !hasPrisoner ||
      dist2D(this.localPlayer.x, this.localPlayer.z, PRISON_POS.x, PRISON_POS.z) > 5.4
    ) {
      this._closeLockpickMiniGame();
      return;
    }

    this.lockpick.cursor += this.lockpick.dir * this.lockpick.speed * dt;
    if (this.lockpick.cursor >= 0.98) {
      this.lockpick.cursor = 0.98;
      this.lockpick.dir = -1;
    } else if (this.lockpick.cursor <= 0.02) {
      this.lockpick.cursor = 0.02;
      this.lockpick.dir = 1;
    }
    if (this.dom.lockpickCursor) {
      this.dom.lockpickCursor.style.left = `${(this.lockpick.cursor * 100).toFixed(1)}%`;
    }
  }

  _tryInteract() {
    const action = this._getCurrentInteraction();
    if (!action) return;

    if (action.type === 'CAMP_READY') {
      if (this.role === 'host') {
        const me = this.players.get(this.localId);
        if (me) this._hostSetPlayerReady(me);
      } else if (this.clientSocket) {
        const me = this.players.get(this.localId);
        if (me) me.ready = true;
        this.clientSocket.send({ type: 'PLAYER_READY' });
      }
      return;
    }
    if (action.type === 'CAMP_WAITING') {
      return;
    }

    const lp = this.localPlayer;
    if (action.type === 'COOLDOWN_HIDE') {
      this._showAlert('🫁 Henüz nefesin düzelmedi, birkaç saniye bekle!', 1600);
      return;
    }
    if (action.type === 'ENTER_HIDE') {
      const spot = this.hidingSpots[action.spotId];
      if (!spot) return;
      lp.savedExitPos = { x: lp.x, z: lp.z };
      lp.hidden = true;
      lp.hidingSpotId = spot.id;
      lp.hideTimer = 0;
      lp.breathSoundAccum = 0.6;
      lp.moving = false;
      lp.sprinting = false;
      if (lp.flashlightOn) {
        lp.flashlightOn = false;
        this.sound.playFlashlightClick();
      }
      lp.x = spot.x;
      lp.z = spot.z;
      lp.yaw = spot.rotY + Math.PI;
      lp.pitch = 0;
      this._syncLocalPlayerState(true);
    } else if (action.type === 'EXIT_HIDE') {
      this._exitHidingSpot(false);
    } else if (action.type === 'ITEM') {
      if (this.role === 'host') {
        const hostPlayer = this.players.get(this.localId);
        if (hostPlayer) this._hostProcessCollectItem(hostPlayer, action.itemId);
      } else if (this.clientSocket) {
        this.clientSocket.send({ type: 'COLLECT_ITEM', itemId: action.itemId });
      }
    } else if (action.type === 'RESCUE') {
      this._startLockpickMiniGame();
    }
  }

  _resolveWorldCollisions(x, z, radius, isImprisoned) {
    let rx = clamp(x, -FENCE_LIMIT, FENCE_LIMIT);
    let rz = clamp(z, -FENCE_LIMIT, FENCE_LIMIT);

    if (isImprisoned) {
      const limit = PRISON_HALF - radius;
      return {
        x: clamp(rx, -limit, limit),
        z: clamp(rz, -limit, limit)
      };
    }

    // Dışarıdaki oyuncular 5x5 kafes duvarlarından geçemez
    const boxHalf = PRISON_HALF + radius;
    if (Math.abs(rx) < boxHalf && Math.abs(rz) < boxHalf) {
      const penX = boxHalf - Math.abs(rx);
      const penZ = boxHalf - Math.abs(rz);
      if (penX < penZ) rx = rx >= 0 ? boxHalf : -boxHalf;
      else rz = rz >= 0 ? boxHalf : -boxHalf;
    }

    // Ağaç, kaya ve sunak çarpışmaları (2 iterasyonlu pürüzsüz kayma)
    for (let pass = 0; pass < 2; pass++) {
      for (let i = 0; i < this.worldColliders.length; i++) {
        const c = this.worldColliders[i];
        const minD = c.r + radius;
        const dx = rx - c.x;
        const dz = rz - c.z;
        const dSq = dx * dx + dz * dz;
        if (dSq < minD * minD) {
          const d = Math.sqrt(dSq) || 0.001;
          const push = minD - d;
          rx += (dx / d) * push;
          rz += (dz / d) * push;
        }
      }
    }

    return {
      x: clamp(rx, -FENCE_LIMIT, FENCE_LIMIT),
      z: clamp(rz, -FENCE_LIMIT, FENCE_LIMIT)
    };
  }

  _updateLocalMovement(dt) {
    const lp = this.localPlayer;
    if (lp.hideCooldown > 0) {
      lp.hideCooldown = Math.max(0, lp.hideCooldown - dt);
    }
    this._updateLockpickMiniGame(dt);

    if (!this.allPlayersReady) {
      // Kamp ateşinde herkes hazır olana kadar haritayı gezme kapalı (sadece etrafa bakılabilir ve fener açılıp kapatılabilir)
      lp.moving = false;
      lp.sprinting = false;
      lp.bobPhase = 0;
      lp.footstepAccum = 0.65;
    } else if (lp.hidden) {
      lp.moving = false;
      lp.sprinting = false;
      lp.flashlightOn = false;
      lp.bobPhase = 0;
      lp.footstepAccum = 0.65;
      lp.stamina = Math.min(100, lp.stamina + 16 * dt);
      if (lp.exhausted && lp.stamina >= 16) lp.exhausted = false;
      lp.battery = Math.min(100, lp.battery + 4.5 * dt);

      // Saklanma Yeri Nefes Sınırı (Havasızlık, kırmızı ekran ve derin nefes sesi)
      lp.hideTimer += dt;
      const suffocation = clamp((lp.hideTimer - 2.0) / (MAX_HIDE_SECONDS - 2.0), 0, 1);
      if (this.dom.suffocationVignette) {
        const pulse = 0.7 + 0.3 * Math.sin(lp.hideTimer * 7.5);
        this.dom.suffocationVignette.style.opacity = (suffocation * 0.94 * pulse).toFixed(2);
      }
      if (lp.hideTimer > 2.0) {
        lp.breathSoundAccum += dt;
        const breathInterval = clamp(1.25 - suffocation * 0.45, 0.72, 1.25);
        if (lp.breathSoundAccum >= breathInterval) {
          lp.breathSoundAccum = 0;
          this.sound.playHeavyBreathing(suffocation);
        }
      }
      if (lp.hideTimer >= MAX_HIDE_SECONDS) {
        this._exitHidingSpot(true);
        return;
      }
    } else {
      lp.hideTimer = Math.max(0, lp.hideTimer - dt * 2.5);
      if (this.dom.suffocationVignette && this.dom.suffocationVignette.style.opacity !== '0') {
        this.dom.suffocationVignette.style.opacity = '0';
      }
      let fwd = 0;
      let strafe = 0;

      if (this.keys.has('KeyW') || this.keys.has('ArrowUp')) fwd += 1;
      if (this.keys.has('KeyS') || this.keys.has('ArrowDown')) fwd -= 1;
      if (this.keys.has('KeyD') || this.keys.has('ArrowRight')) strafe += 1;
      if (this.keys.has('KeyA') || this.keys.has('ArrowLeft')) strafe -= 1;

      lp.moving = fwd !== 0 || strafe !== 0;

      const wantSprint = (this.keys.has('ShiftLeft') || this.keys.has('ShiftRight')) && lp.moving && !lp.imprisoned;
      if (wantSprint && !lp.exhausted && lp.stamina > 0) {
        lp.sprinting = true;
        lp.stamina = Math.max(0, lp.stamina - 24 * dt);
        if (lp.stamina <= 0) lp.exhausted = true;
      } else {
        lp.sprinting = false;
        lp.stamina = Math.min(100, lp.stamina + 16 * dt);
        if (lp.exhausted && lp.stamina >= 16) lp.exhausted = false;
      }

      if (lp.moving) {
        const len = Math.hypot(fwd, strafe) || 1;
        fwd /= len;
        strafe /= len;

        const sinY = Math.sin(lp.yaw);
        const cosY = Math.cos(lp.yaw);
        const moveX = (-sinY * fwd + cosY * strafe);
        const moveZ = (-cosY * fwd - sinY * strafe);

        const speed = lp.imprisoned ? 2.8 : (lp.sprinting ? 8.4 : 4.9);
        const nextX = lp.x + moveX * speed * dt;
        const nextZ = lp.z + moveZ * speed * dt;
        const resolved = this._resolveWorldCollisions(nextX, nextZ, 0.45, lp.imprisoned);
        lp.x = resolved.x;
        lp.z = resolved.z;

        lp.bobPhase += dt * (lp.sprinting ? 14 : 9);
        lp.footstepAccum += dt * (lp.sprinting ? 2.85 : 1.75);
        if (lp.footstepAccum >= 1) {
          lp.footstepAccum = 0;
          this.sound.playFootstep(lp.sprinting);
        }
      } else {
        lp.bobPhase = 0;
        lp.footstepAccum = 0.65;
      }

      // Pil tüketimi / dolumu
      if (lp.flashlightOn) {
        lp.battery = Math.max(0, lp.battery - 2.6 * dt);
        if (lp.battery <= 0) {
          lp.flashlightOn = false;
          this.sound.playFlashlightClick();
        }
      } else {
        lp.battery = Math.min(100, lp.battery + 4.5 * dt);
      }
    }

    // Host yerel oyuncuyu doğrudan state'e yazar; istemci ağdan yollar
    this._syncLocalPlayerState(false);

    if (this.role === 'client' && this.clientSocket) {
      this.netSendAccum += dt;
      if (this.netSendAccum >= 0.04) {
        this.netSendAccum = 0;
        this.clientSocket.send({
          type: 'PLAYER_INPUT',
          seq: ++this.seqCounter,
          epoch: lp.epoch,
          x: lp.x,
          z: lp.z,
          yaw: lp.yaw,
          pitch: lp.pitch,
          flashlightOn: lp.flashlightOn,
          sprinting: lp.sprinting,
          moving: lp.moving,
          hidden: !!lp.hidden
        });
      }
    }
  }

  // ---------------- GÖRSEL GÜNCELLEME & HUD ----------------
  _updateVisualsAndHUD(dt, elapsed) {
    const lp = this.localPlayer;

    const chaserDist = this.chaser.active
      ? dist2D(lp.x, lp.z, this.chaser.x, this.chaser.z)
      : 999;

    // Orman Ortam Sesleri (karga, çimen hışırtısı, rüzgar uğultusu, ağaç çatırdısı)
    this._tickAmbientForestSounds(dt, elapsed);

    // Kamera & Yakınlık Sarsıntısı (Atatürk yaklaştıkça ekran titremeye başlar)
    let shakeX = 0;
    let shakeY = 0;
    let shakeRoll = 0;
    if (this.shakeTimer > 0) {
      this.shakeTimer = Math.max(0, this.shakeTimer - dt);
      shakeX += (Math.random() - 0.5) * this.shakePower;
      shakeY += (Math.random() - 0.5) * this.shakePower;
    }

    if (this.chaser.active && !lp.imprisoned && chaserDist < 32) {
      const prox = clamp((32 - chaserDist) / 29, 0, 1);
      const intensity = prox * prox;
      const camAmp = intensity * 0.14;
      shakeX += (Math.random() - 0.5) * camAmp;
      shakeY += (Math.random() - 0.5) * camAmp;
      shakeRoll = (Math.random() - 0.5) * intensity * 0.045;

      // Ekran & HUD titremesi
      const pxAmp = intensity * 11;
      const tx = ((Math.random() - 0.5) * pxAmp).toFixed(1);
      const ty = ((Math.random() - 0.5) * pxAmp).toFixed(1);
      if (this.dom.canvas) this.dom.canvas.style.transform = `translate(${tx}px, ${ty}px) scale(1.012)`;
      if (this.dom.gameHud) this.dom.gameHud.style.transform = `translate(${(tx * 0.6).toFixed(1)}px, ${(ty * 0.6).toFixed(1)}px)`;
    } else {
      if (this.dom.canvas && this.dom.canvas.style.transform) this.dom.canvas.style.transform = '';
      if (this.dom.gameHud && this.dom.gameHud.style.transform) this.dom.gameHud.style.transform = '';
    }

    let camY = lp.y;
    if (lp.hidden && lp.hidingSpotId >= 0) {
      const spot = this.hidingSpots[lp.hidingSpotId];
      if (spot) camY = spot.eyeY;
    }
    const bobOffset = lp.moving ? Math.sin(lp.bobPhase) * (lp.sprinting ? 0.065 : 0.038) : 0;
    this.camera.position.set(lp.x + shakeX, camY + bobOffset + shakeY, lp.z);
    this.camera.rotation.set(lp.pitch, lp.yaw, shakeRoll);

    // Oyuncu ayak dibi ışığı (~1 - 1.5m görüş sınırı, y = 0.6)
    this.playerAura.position.set(lp.x, 0.6, lp.z);
    this.playerAura.intensity = 0.6;

    // El Feneri Işığı & Düşük Pil Titremesi

    let flashIntensity = 0;
    if (lp.flashlightOn && !lp.hidden) {
      flashIntensity = 42;
      if (lp.battery < 16 && Math.random() < 0.14) flashIntensity = 6;
      if (chaserDist < 14 && Math.random() < 0.16) flashIntensity = 8;
    }
    this.flashlightSpot.intensity = flashIntensity;
    this.flashlightModel.visible = !lp.hidden;
    this.flashlightModel.userData.lensMat.color.setHex(lp.flashlightOn ? 0xfff3d0 : 0x22262e);
    this.flashlightModel.position.y = -0.22 + bobOffset * 0.45;

    // Jumpscare Animasyonu (Yüklenen siyah arka planlı fotoğraf + beyaz flaş ışıkları)
    if (this.jumpscareTimer > 0) {
      this.jumpscareTimer = Math.max(0, this.jumpscareTimer - dt);
      const tJ = JUMPSCARE_DURATION - this.jumpscareTimer;
      const strobeOn = Math.sin(tJ * 54) > 0.05;
      if (this.jumpscareHeadVisual) this.jumpscareHeadVisual.group.visible = false;
      if (this.dom.jumpscareFlash) {
        this.dom.jumpscareFlash.style.opacity = strobeOn ? '0.88' : '0';
      }
      if (this.dom.jumpscareOverlay) {
        this.dom.jumpscareOverlay.style.backgroundColor = strobeOn ? '#ffffff' : '#000000';
      }
      if (this.dom.jumpscarePhoto) {
        const sx = (Math.random() - 0.5) * 42;
        const sy = (Math.random() - 0.5) * 42;
        const sc = 1.04 + Math.abs(Math.sin(tJ * 28)) * 0.14;
        const rot = (Math.random() - 0.5) * 5;
        this.dom.jumpscarePhoto.style.transform = `translate(${sx}px, ${sy}px) scale(${sc.toFixed(3)}) rotate(${rot.toFixed(2)}deg)`;
      }
      if (this.jumpscareTimer <= 0) {
        this.dom.jumpscareOverlay.classList.add('hidden');
        if (this.dom.jumpscareFlash) this.dom.jumpscareFlash.style.opacity = '0';
      }
    }

    // 1) Çok uzaktan duyulan Gençliğe Hitabe (gencligehitabe.mp3)
    if (this.chaseMusicAudio) {
      if (this.jumpscareTimer > 0) {
        this.chaseMusicAudio.volume = 0;
      } else {
        const targetVol = this._computeChaseMusicVolume(chaserDist);
        const curVol = this.chaseMusicAudio.volume;
        this.chaseMusicAudio.volume = clamp(curVol + (targetVol - curVol) * Math.min(1, dt * 4.5), 0, 1);
      }
    }

    // 2) Sadece çok yaklaştığında (< 24m) duyulan Marş (10yıl1 / 10yıl2 / izmir)
    if (this.activeCloseMarchAudio) {
      if (this.jumpscareTimer > 0) {
        this.activeCloseMarchAudio.volume = 0;
      } else {
        const targetMarchVol = this._computeCloseMarchVolume(chaserDist);
        const curMarchVol = this.activeCloseMarchAudio.volume;
        this.activeCloseMarchAudio.volume = clamp(
          curMarchVol + (targetMarchVol - curMarchVol) * Math.min(1, dt * 6.0),
          0,
          1
        );
      }
    }

    // Hapishane Efekti
    const showPrison = lp.imprisoned && this.jumpscareTimer <= 0;
    this.dom.prisonOverlay.classList.toggle('hidden', !showPrison);

    // Tehlike Vignette + Kalp Atışı Sesi
    if (this.chaser.active && !lp.imprisoned && chaserDist < 26) {
      const danger = clamp((26 - chaserDist) / 22, 0, 1);
      this.dom.dangerVignette.style.opacity = (danger * (0.45 + 0.3 * Math.sin(elapsed * 9))).toFixed(2);
      const beatInterval = clamp(0.95 - danger * 0.56, 0.36, 0.95);
      this.heartbeatAccum += dt;
      if (this.heartbeatAccum >= beatInterval) {
        this.heartbeatAccum = 0;
        this.sound.playHeartbeat(danger);
      }
    } else {
      this.dom.dangerVignette.style.opacity = '0';
      this.heartbeatAccum = 0.4;
    }

    // Kovalayan 3D Güncellemesi (Sabit T-Pose heykel gibi kayma)
    if (this.chaserVisual) {
      this.chaserVisual.group.visible = this.chaser.active;
      if (this.chaser.active) {
        if (this.role === 'client') {
          const t = 1 - Math.exp(-12 * dt);
          this.chaser.x += (this.chaser.targetX - this.chaser.x) * t;
          this.chaser.z += (this.chaser.targetZ - this.chaser.z) * t;
          this.chaser.yaw = lerpAngle(this.chaser.yaw, this.chaser.targetYaw, t);
        }
        this.chaserVisual.group.position.set(this.chaser.x, 0, this.chaser.z);
        this.chaserVisual.group.rotation.y = this.chaser.yaw;
      }
    }

    // Uzak Oyuncular 3D Avatar Senkronizasyonu
    const activeRemoteIds = new Set();
    for (const [id, p] of this.players.entries()) {
      if (id === this.localId) continue;
      activeRemoteIds.add(id);
      let av = this.remoteAvatars.get(id);
      if (!av) av = this._createRemoteAvatar(p);

      const t = 1 - Math.exp(-14 * dt);
      av.renderX += (p.x - av.renderX) * t;
      av.renderZ += (p.z - av.renderZ) * t;
      av.renderYaw = lerpAngle(av.renderYaw, p.yaw || 0, t);

      av.group.visible = !p.hidden;
      av.group.position.set(av.renderX, 0, av.renderZ);
      av.group.rotation.y = av.renderYaw;
      av.flashPivot.rotation.x = p.pitch || 0;
      av.remoteSpot.intensity = (!p.hidden && p.flashlightOn) ? 22 : 0;

      if (p.moving && !p.hidden) {
        av.walkPhase += dt * (p.sprinting ? 14 : 9);
        const swing = Math.sin(av.walkPhase) * 0.55;
        av.leftLeg.rotation.x = swing;
        av.rightLeg.rotation.x = -swing;
        if (av.leftArm) av.leftArm.rotation.x = -swing * 0.7;
      } else {
        av.leftLeg.rotation.x = 0;
        av.rightLeg.rotation.x = 0;
        if (av.leftArm) av.leftArm.rotation.x = 0;
      }

      if (av.lastTagState !== !!p.imprisoned || av.lastName !== p.name) {
        av.lastTagState = !!p.imprisoned;
        av.lastName = p.name;
        if (av.tagSprite.material.map) av.tagSprite.material.map.dispose();
        av.tagSprite.material.map = createNameTagTexture(p.name, !!p.imprisoned);
        av.tagSprite.material.needsUpdate = true;
      }
    }
    for (const [id, av] of this.remoteAvatars.entries()) {
      if (!activeRemoteIds.has(id)) {
        this.scene.remove(av.group);
        this.remoteAvatars.delete(id);
      }
    }

    // Dünya Efektleri: 20 Bayrak + 6 Ok = 26 Öğe için 3 Aşamalı Parlama Sistemi
    // - İlk 16 öğede (0..15): Sadece karanlıkta (fener kapalıyken) Ay-Yıldız / Ok parlar.
    // - 16 öğe toplandıktan sonra (16..20): Karanlıkta kırmızı kısımlar da parlamaya başlar.
    // - 5 tane daha toplandıktan sonra (21+ öğe): Öğeler doğrudan etrafa ışık saçar!
    const collectedCount = this.items.filter((it) => it.collected).length;
    const stage2RedGlow = collectedCount >= 16;
    const stage3RadiateLight = collectedCount >= 21;

    this.flagMeshes.forEach((fm, idx) => {
      const item = this.items[idx];
      const active = !!(item && !item.collected);
      fm.flagMesh.visible = active;

      if (!active) {
        fm.crescentStarMesh.visible = false;
        if (fm.redGlowMesh) fm.redGlowMesh.visible = false;
        if (fm.haloSprite) fm.haloSprite.visible = false;
        if (fm.beaconMesh) fm.beaconMesh.visible = false;
        if (fm.glowLight) fm.glowLight.intensity = 0;
        return;
      }

      const pulse = 0.5 + 0.5 * Math.sin(elapsed * 3.6 + idx * 1.3);

      // 1) Ay-Yıldız / Beyaz Ok katmanı: Fener kapalıyken (veya 21+ aşamasında sürekli) parlar
      const showWhiteGlow = !lp.flashlightOn || stage3RadiateLight;
      fm.crescentStarMesh.visible = showWhiteGlow;
      if (showWhiteGlow) {
        fm.crescentStarMesh.material.opacity = stage3RadiateLight
          ? 0.92 + 0.08 * pulse
          : 0.72 + 0.28 * pulse;
      }

      // 2) Kırmızı kısımların parlaması: 16 öğe toplandıktan sonra devreye girer
      if (fm.redGlowMesh) {
        const showRedGlow = stage2RedGlow && (!lp.flashlightOn || stage3RadiateLight);
        fm.redGlowMesh.visible = showRedGlow;
        if (showRedGlow) {
          fm.redGlowMesh.material.opacity = stage3RadiateLight
            ? 0.90 + 0.10 * pulse
            : 0.74 + 0.22 * pulse;
        }
      }
      if (fm.itemMat) {
        fm.itemMat.emissiveIntensity = stage3RadiateLight
          ? 0.95 + 0.25 * pulse
          : (stage2RedGlow ? 0.45 + 0.20 * pulse : 0);
      }

      // 3) 21 öğe toplandıktan sonra (16 + 5): Öğeler doğrudan ışık saçar (PointLight + Hale + Işık Huzmesi)
      if (fm.glowLight) {
        fm.glowLight.intensity = stage3RadiateLight ? 18 + 6 * pulse : 0;
      }
      if (fm.haloSprite) {
        fm.haloSprite.visible = stage3RadiateLight;
        if (stage3RadiateLight) {
          const hs = 4.2 + pulse * 1.1;
          fm.haloSprite.scale.set(hs, hs, 1);
          fm.haloSprite.material.opacity = 0.78 + 0.22 * pulse;
        }
      }
      if (fm.beaconMesh) {
        fm.beaconMesh.visible = stage3RadiateLight;
        if (stage3RadiateLight) {
          fm.beaconMesh.material.opacity = 0.26 + 0.14 * pulse;
        }
      }
    });

    if (this.campLight) {
      this.campLight.intensity = 13 + Math.sin(elapsed * 14) * 2.2 + Math.cos(elapsed * 23) * 1.1;
    }

    const anyPrisoner = Array.from(this.players.values()).some((p) => p.imprisoned);
    if (this.prisonVisual.torchLight) {
      this.prisonVisual.torchLight.intensity = 22 + Math.sin(elapsed * 11) * 3.0;
    }
    if (this.prisonVisual.padlockMesh) {
      this.prisonVisual.padlockMesh.visible = anyPrisoner;
    }
    if (this.prisonVisual.gateGroup) {
      const targetGateAngle = anyPrisoner ? 0 : -Math.PI * 0.48;
      this.prisonVisual.gateGroup.rotation.y += (targetGateAngle - this.prisonVisual.gateGroup.rotation.y) * Math.min(1, dt * 6);
    }

    // Ağaç Kovukları Etrafındaki Ateşböcekleri Animasyonu
    if (this.fireflyClusters && this.fireflyClusters.length > 0) {
      this.fireflyClusters.forEach((cluster, cIdx) => {
        if (cluster.light) {
          cluster.light.intensity = 2.0 + Math.sin(elapsed * 4.5 + cIdx) * 0.65;
        }
        cluster.flies.forEach((ff) => {
          const a = ff.baseA + elapsed * ff.speed;
          const r = ff.rad + Math.sin(elapsed * 2.2 + ff.phase) * 0.25;
          const y = ff.baseY + Math.sin(elapsed * 3.1 + ff.phase) * 0.28;
          ff.mesh.position.set(Math.cos(a) * r, y, Math.sin(a) * r);
          ff.mesh.material.opacity = 0.55 + 0.45 * (0.5 + 0.5 * Math.sin(elapsed * 6.5 + ff.phase));
        });
      });
    }

    const exitUnlocked = collectedCount >= RELIC_TOTAL;
    if (this.exitVisual.lightsGroup) {
      this.exitVisual.lightsGroup.visible = exitUnlocked;
      (this.exitVisual.litMats || []).forEach((mat) => {
        mat.emissive.setHex(exitUnlocked ? 0xd99b26 : 0x000000);
        mat.emissiveIntensity = exitUnlocked ? 0.55 + 0.15 * Math.sin(elapsed * 3.5) : 0;
      });
      if (exitUnlocked && this.exitVisual.beaconSprite) {
        const s = 22 + Math.sin(elapsed * 4.2) * 3.0;
        this.exitVisual.beaconSprite.scale.set(s, s, 1);
      }
    }

    // HUD Güncelleme
    this._renderHUD(collectedCount, exitUnlocked, anyPrisoner);
  }

  _renderHUD(collectedCount, exitUnlocked, anyPrisoner) {
    const lp = this.localPlayer;
    const flagCount = this.items.filter((it, idx) => (it.kind === 'flag' || idx < FLAG_TOTAL) && it.collected).length;
    const arrowCount = this.items.filter((it, idx) => (it.kind === 'arrow' || idx >= FLAG_TOTAL) && it.collected).length;

    this.dom.relicCounter.textContent = exitUnlocked
      ? `🏛️ ANITKABİR IŞIKLARI YANDI! (${flagCount} / ${FLAG_TOTAL})`
      : `Türk Bayrağı: ${flagCount} / ${FLAG_TOTAL}`;
    if (this.dom.flagProgressBar) {
      this.dom.flagProgressBar.style.width = `${Math.round((flagCount / FLAG_TOTAL) * 100)}%`;
    }
    if (this.dom.arrowCounter) {
      this.dom.arrowCounter.textContent = `Altı Ok: ${arrowCount} / ${ARROW_TOTAL}`;
    }
    this.dom.relicPips.forEach((pip, idx) => {
      pip.classList.toggle('collected', idx < arrowCount);
    });

    // Oyuncu durumları
    const playerHtml = [];
    for (const p of this.players.values()) {
      const meMark = p.id === this.localId ? ' (Sen)' : '';
      let cls = 'free';
      let stText = '🟢 Ormanda';
      if (!this.allPlayersReady) {
        cls = p.ready ? 'free' : 'prison';
        stText = p.ready ? '✅ Hazır' : '⏳ Bekliyor';
      } else if (p.imprisoned) {
        cls = 'prison';
        stText = '⛓️ Hapiste';
      } else if (p.hidden) {
        stText = '🚪 Saklanıyor';
      }
      playerHtml.push(
        `<li class="hud-player-row"><span class="hud-player-name">${escapeHtml(p.name)}${meMark}</span><span class="hud-player-state ${cls}">${stText}</span></li>`
      );
    }
    this.dom.hudPlayers.innerHTML = playerHtml.join('');

    // Fener, Kondisyon ve Saklanma Nefesi
    this.dom.flashlightStatus.textContent = lp.flashlightOn
      ? '🔦 [F] El Feneri: AÇIK'
      : '🔦 [F] El Feneri: KAPALI';
    const batInt = Math.round(lp.battery);
    this.dom.batteryPct.textContent = `${batInt}%`;
    this.dom.batteryBar.style.width = `${batInt}%`;
    this.dom.batteryBar.classList.toggle('low', batInt < 20);

    const stamInt = Math.round(lp.stamina);
    this.dom.staminaPct.textContent = `${stamInt}%`;
    this.dom.staminaBar.style.width = `${stamInt}%`;

    if (this.dom.breathRow) {
      const showBreath = lp.hidden || lp.hideTimer > 0.05 || lp.hideCooldown > 0;
      this.dom.breathRow.classList.toggle('hidden', !showBreath);
      if (showBreath) {
        const breathRatio = clamp(1 - lp.hideTimer / MAX_HIDE_SECONDS, 0, 1);
        const breathInt = Math.round(breathRatio * 100);
        this.dom.breathPct.textContent = `${breathInt}%`;
        this.dom.breathBar.style.width = `${breathInt}%`;
      }
    }

    // Etkileşim istemi
    const interaction = this._getCurrentInteraction();
    if (interaction) {
      this.dom.interactPrompt.textContent = interaction.label;
      this.dom.interactPrompt.classList.remove('hidden');
      this.dom.interactPrompt.classList.toggle('hiding', interaction.type === 'EXIT_HIDE');
      this.dom.crosshair.classList.toggle('active', interaction.type !== 'EXIT_HIDE');
    } else if (!lp.imprisoned && !lp.hidden && !exitUnlocked && dist2D(lp.x, lp.z, EXIT_POS.x, EXIT_POS.z) <= 13.5) {
      this.dom.interactPrompt.textContent =
        `🔒 Anıtkabir Işıkları İçin: ${FLAG_TOTAL - flagCount} Bayrak ve ${ARROW_TOTAL - arrowCount} Ok Daha Topla`;
      this.dom.interactPrompt.classList.remove('hidden', 'hiding');
      this.dom.crosshair.classList.remove('active');
    } else {
      this.dom.interactPrompt.classList.add('hidden');
      this.dom.interactPrompt.classList.remove('hiding');
      this.dom.crosshair.classList.remove('active');
    }

    // Yön ve Mesafe Göstergeleri (Hapishane kurtarma / Anıtkabir)
    const pills = [];
    if (!lp.imprisoned && anyPrisoner) {
      pills.push(this._formatDirectionPill('⛓️ Hapishane', PRISON_POS.x, PRISON_POS.z, false));
    }
    if (!lp.imprisoned && exitUnlocked) {
      pills.push(this._formatDirectionPill('🏛️ Anıtkabir', EXIT_POS.x, EXIT_POS.z, true));
    }
    this.dom.directionIndicators.innerHTML = pills.join('');
  }

  _formatDirectionPill(title, tx, tz, isExit) {
    const dx = tx - this.localPlayer.x;
    const dz = tz - this.localPlayer.z;
    const dist = Math.round(Math.hypot(dx, dz));

    // Kameranın baktığı yöne göre göreceli açı
    const fwdX = -Math.sin(this.localPlayer.yaw);
    const fwdZ = -Math.cos(this.localPlayer.yaw);
    const rightX = Math.cos(this.localPlayer.yaw);
    const rightZ = -Math.sin(this.localPlayer.yaw);

    const dotFwd = (dx * fwdX + dz * fwdZ) / (dist || 1);
    const dotRight = (dx * rightX + dz * rightZ) / (dist || 1);
    const angleDeg = (Math.atan2(dotRight, dotFwd) * 180) / Math.PI;

    let arrow = '⬆️';
    if (angleDeg > 25 && angleDeg <= 65) arrow = '↗️';
    else if (angleDeg > 65 && angleDeg <= 115) arrow = '➡️';
    else if (angleDeg > 115 && angleDeg <= 155) arrow = '↘️';
    else if (angleDeg > 155 || angleDeg < -155) arrow = '⬇️';
    else if (angleDeg < -25 && angleDeg >= -65) arrow = '↖️';
    else if (angleDeg < -65 && angleDeg >= -115) arrow = '⬅️';
    else if (angleDeg < -115 && angleDeg >= -155) arrow = '↙️';

    return `<div class="dir-pill ${isExit ? 'exit' : ''}">${arrow} ${title}: ${dist}m</div>`;
  }

  // ---------------- ANA DÖNGÜ ----------------
  _loop(now) {
    requestAnimationFrame((t) => this._loop(t));
    const dt = Math.min(0.05, Math.max(0.001, (now - this.lastFrameTime) / 1000));
    this.lastFrameTime = now;
    const elapsed = now / 1000;

    if (this.phase === 'LOBBY') {
      // Lobi arkaplanında orman üstünden yavaş sinematik kamera dönüşü
      const t = elapsed * 0.08;
      this.camera.position.set(Math.sin(t) * 26, 6.2, Math.cos(t) * 26);
      this.camera.lookAt(0, 2.0, 0);
      this.flashlightSpot.intensity = 0;
      if (this.playerAura) this.playerAura.intensity = 0;
      if (this.campLight) this.campLight.intensity = 14 + Math.sin(elapsed * 11) * 2;
      if (this.prisonVisual.torchLight) this.prisonVisual.torchLight.intensity = 22 + Math.sin(elapsed * 9) * 3;
      this.renderer.render(this.scene, this.camera);
      return;
    }

    if (this.phase === 'PLAYING') {
      this._updateLocalMovement(dt);
      if (this.role === 'host') {
        this._hostTickSimulation(dt);
      }
      this._updateVisualsAndHUD(dt, elapsed);
    }

    this.renderer.render(this.scene, this.camera);
  }
}

window.addEventListener('DOMContentLoaded', () => {
  window.__ormanKacis = new ForestEscapeGame();
});
