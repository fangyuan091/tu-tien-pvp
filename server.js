// Server nhỏ: phục vụ index.html + WebSocket. Server giữ toàn bộ trạng thái trận (authoritative).
const http = require('http'), fs = require('fs'), path = require('path');
const { WebSocketServer } = require('ws');

// ---- Thông số dễ chỉnh ----
const W = 1200, H = 700, R = 18, SPEED = 220, MAXHP = 100, CD = 5000, RESPAWN = 3000;
const STEP = 1000 / 60;     // bước mô phỏng cố định (ms)
const SNAP_EVERY = 2;       // gửi trạng thái mỗi 2 bước (30 lần/giây)
const INPUT_TIMEOUT = 500;  // không nhận được lệnh di chuyển quá lâu thì đứng lại (ms)
const CHEST = { x: 600, y: 350 }, CHEST_RANGE = 110;
const SPAWN = [{ x: 150, y: 350 }, { x: 1050, y: 350 }];
// Phòng tập (PvE): hình nộm đứng giữa đấu trường nên rương được dời lên phía trên
const PVE_SPAWN = { x: 350, y: 350 }, PVE_DUMMY = { x: W / 2, y: H / 2 }, PVE_CHEST = { x: 600, y: 130 };
// Lướt (dash): đi nhanh DASH_DIST đơn vị trong DASH_STEPS bước mô phỏng (9 bước = 150ms), hồi chiêu đúng 3 giây
const DASH_DIST = 200, DASH_STEPS = 9, DASH_CD = 3000;
const NAME_MAX = 12, CHAR_COUNT = 7; // tên tối đa 12 ký tự; số kiểu nhân vật (khớp với client)
// Lôi Trạch: đánh xuống vùng mặt đất do người chơi chọn. Sát thương 50; bán kính vùng (= nửa bề rộng 75 của tia cũ) và tầm 450 (= độ dài tia cũ) giữ nguyên.
// Tia sét rơi sau THUNDER_DELAY ms (đủ để thấy tia giáng xuống và là lúc tính sát thương); hiệu ứng kéo dài tổng cộng THUNDER_MS.
// Nhanh hơn trước một chút: delay 300 -> 220 ms, tổng 700 -> 600 ms (client đọc cả hai qua gói 'hello').
const THUNDER_R = 37.5, THUNDER_RANGE = 450, THUNDER_DMG = 50, THUNDER_DELAY = 220, THUNDER_MS = 600;
const POISON_HITS_OWNER = false; // Độc Địa có gây sát thương cho chính người dùng không
const DEFAULT_SK = ['thunder', 'fireball', 'ice', 'vitality', 'wind'];
const SK = {
  thunder:  { name: 'Lôi Trạch', desc: 'Giữ nút rồi kéo để chọn vùng, thả ra để sét giáng xuống vùng đó (trong tầm 450). Sát thương 50.' },
  fireball: { name: 'Hỏa Cầu',   desc: 'Bắn quả cầu lửa theo hướng ngắm. Sát thương 20.' },
  ice:      { name: 'Băng Tỏa',  desc: 'Vùng băng quanh bạn, đóng băng đối thủ trong vùng 3 giây.' },
  vitality: { name: 'Sinh Mộc',  desc: 'Hồi 30 HP (tối đa 100).' },
  wind:     { name: 'Phong Trảm', desc: 'Lưỡi gió rộng hơn Lôi Trạch, theo hướng ngắm. Sát thương 12.' },
  poison:   { name: 'Độc Địa',   desc: 'Vùng độc kéo dài 5 giây, gây sát thương dần cho đối thủ trong vùng.' }
};

// ---- HTTP ----
const html = fs.readFileSync(path.join(__dirname, 'index.html'));
const server = http.createServer((q, s) => {
  s.writeHead(200, { 'Content-Type': 'text/html; charset=utf-8' });
  s.end(html);
});
const wss = new WebSocketServer({ server });
const PORT = process.env.PORT || 3000;
server.listen(PORT, () => console.log('Chạy tại http://localhost:' + PORT));

// ---- Phòng ----
const rooms = new Map();
// Hồ sơ người chơi do client gửi: tên chỉ gồm A-Z, a-z, 0-9; kiểu nhân vật là số nguyên hợp lệ
const cleanName = v => String(v == null ? '' : v).replace(/[^A-Za-z0-9]/g, '').slice(0, NAME_MAX);
const profile = m => ({ name: cleanName(m.name) || 'Player', ch: Number.isInteger(m.ch) && m.ch >= 0 && m.ch < CHAR_COUNT ? m.ch : 0 });
const roster = room => room.players.map(q => ({ n: q.name, c: q.ch }));
const send = (ws, o) => { if (ws.readyState === 1) ws.send(JSON.stringify(o)); };

function mkRoom(pub) {
  let c;
  do { c = String(1000 + Math.floor(Math.random() * 9000)); } while (rooms.has(c));
  const r = { code: c, pub, players: [], proj: [], zones: [], fx: [], ev: [], acc: 0, steps: 0, simT: 0, nextId: 1, chest: CHEST };
  rooms.set(c, r);
  return r;
}
function spawn(p) {
  const s = p.home || SPAWN[p.i];
  p.x = s.x; p.y = s.y; p.hp = MAXHP; p.frozen = 0; p.dead = 0; p.dash = null; p.mx = p.my = 0; p.next = null;
}
function join(ws, room, prof) {
  const i = room.players.length;
  const p = { ws, i, x: 0, y: 0, hp: MAXHP, dx: i ? -1 : 1, dy: 0, mx: 0, my: 0,
              frozen: 0, dead: 0, sk: [...DEFAULT_SK], cdAt: {}, atkAt: 0,
              next: null, ack: 0, age: 0, inAt: Date.now(),  // dx, dy = hướng ngắm
              name: prof.name, ch: prof.ch, dash: null, dashAt: 0, dashId: 0 };
  spawn(p);
  room.players.push(p);
  ws.room = room; ws.p = p;
  if (room.players.length === 2) {
    room.players.forEach(q => send(q.ws, { t: 'init', me: q.i, code: room.code, pl: roster(room) }));
  } else send(ws, { t: 'wait', code: room.code });
}
// Phòng tập: 1 người chơi + 1 hình nộm. Hình nộm nằm ở ô người chơi thứ 2 để dùng lại toàn bộ hệ thống chiến đấu.
function joinPve(ws, prof) {
  const room = mkRoom(false);
  room.chest = PVE_CHEST;
  const mk = (i, sock, home, pr) => ({ ws: sock, i, home, x: 0, y: 0, hp: MAXHP, dx: i ? -1 : 1, dy: 0, mx: 0, my: 0,
    frozen: 0, dead: 0, sk: [...DEFAULT_SK], cdAt: {}, atkAt: 0, next: null, ack: 0, age: 0, inAt: Date.now(),
    name: pr.name, ch: pr.ch, dash: null, dashAt: 0, dashId: 0 });
  const p = mk(0, ws, PVE_SPAWN, prof);
  const dummy = mk(1, { readyState: 0 }, PVE_DUMMY, { name: '', ch: 0 }); // không có kết nối: không gửi lệnh, không tấn công
  dummy.dummy = true;
  [p, dummy].forEach(spawn);
  room.players.push(p, dummy);
  ws.room = room; ws.p = p;
  send(ws, { t: 'init', me: 0, code: room.code, pve: true, chest: room.chest, pl: roster(room) });
}
function leave(ws) {
  const r = ws.room;
  if (!r) return;
  ws.room = null; ws.p = null;
  rooms.delete(r.code);
  r.players.forEach(q => { if (q.ws !== ws) { q.ws.room = null; q.ws.p = null; send(q.ws, { t: 'left' }); } });
}

// ---- Chiến đấu ----
function dmg(room, p, v, k) {   // k: loại đòn, để client chọn đúng hiệu ứng
  if (!p.dummy) p.hp = Math.max(0, p.hp - v); // hình nộm bất tử: chỉ hiện số sát thương
  room.ev.push({ x: p.x, y: p.y - R, v, c: 'd', k });
  if (p.hp === 0) { p.dead = Date.now() + RESPAWN; p.frozen = 0; p.mx = p.my = 0; p.dash = null; }
}
function dSeg(px, py, x1, y1, x2, y2) {
  const vx = x2 - x1, vy = y2 - y1, l2 = vx * vx + vy * vy;
  let t = l2 ? ((px - x1) * vx + (py - y1) * vy) / l2 : 0;
  t = Math.max(0, Math.min(1, t));
  return Math.hypot(px - (x1 + t * vx), py - (y1 + t * vy));
}
// Đường thẳng tức thời (dùng cho Lôi Trạch, Phong Trảm, đánh thường)
function line(room, p, len, w, d, c) {
  const x2 = p.x + p.dx * len, y2 = p.y + p.dy * len;
  room.fx.push({ id: room.nextId++, o: p.i, x1: p.x, y1: p.y, x2, y2, w, c, end: Date.now() + 200 });
  room.players.forEach(q => {
    if (q !== p && !q.dead && dSeg(q.x, q.y, p.x, p.y, x2, y2) <= w / 2 + R) dmg(room, q, d);
  });
}
// Vị trí sét do client gửi (tx, ty): chỉ nhận số hữu hạn, giới hạn trong tầm đánh quanh người tung và trong đấu trường (cả vùng nằm trọn trong tường)
function thunderAt(p, m) {
  const cl = (x, y) => [Math.max(THUNDER_R, Math.min(W - THUNDER_R, x)), Math.max(THUNDER_R, Math.min(H - THUNDER_R, y))];
  let tx = +m.tx, ty = +m.ty;
  if (!Number.isFinite(tx) || !Number.isFinite(ty)) { tx = p.x + p.dx * THUNDER_RANGE / 2; ty = p.y + p.dy * THUNDER_RANGE / 2; } // client cũ không gửi mục tiêu: lấy theo hướng ngắm
  [tx, ty] = cl(tx, ty);
  const vx = tx - p.x, vy = ty - p.y, d = Math.hypot(vx, vy);
  if (d > THUNDER_RANGE) [tx, ty] = cl(p.x + vx / d * THUNDER_RANGE, p.y + vy / d * THUNDER_RANGE);
  return { x: tx, y: ty };
}
function cast(room, p, id, m) {
  const now = Date.now();
  if (id === 'thunder') {
    const t = thunderAt(p, m);
    room.zones.push({ k: 'thunder', o: p, x: t.x, y: t.y, r: THUNDER_R, end: now + THUNDER_MS, hit: now + THUNDER_DELAY });
  } else if (id === 'wind') line(room, p, 350, 90, 12, '#a8e6ff');
  else if (id === 'fireball') {
    room.proj.push({ id: room.nextId++, o: p, x: p.x + p.dx * (R + 10), y: p.y + p.dy * (R + 10),
                     vx: p.dx * 450, vy: p.dy * 450, end: now + 1500 });
  } else if (id === 'ice') {
    room.zones.push({ k: 'ice', o: p, x: p.x, y: p.y, r: 150, end: now + 800 });
    room.players.forEach(q => {
      if (q !== p && !q.dead && Math.hypot(q.x - p.x, q.y - p.y) <= 150 + R) q.frozen = now + 3000;
    });
  } else if (id === 'vitality') {
    const h = Math.min(30, MAXHP - p.hp);
    p.hp += h;
    room.ev.push({ x: p.x, y: p.y - R, v: h, c: 'h' });
  } else if (id === 'poison') {
    room.zones.push({ k: 'poison', o: p, x: p.x, y: p.y, r: 120, end: now + 5000, next: now + 500 });
  }
}

// Một bước mô phỏng với thời gian cố định. Chỉ server quyết định vị trí thật.
function step(room) {
  const now = Date.now(), dt = STEP / 1000;
  room.simT += STEP;
  room.players.forEach(p => {
    if (p.dummy) return; // hình nộm đứng yên
    if (p.next) { p.mx = p.next.mx; p.my = p.next.my; p.ack = p.next.seq; p.age = 0; p.next = null; }
    p.age += STEP;
    if (now - p.inAt > INPUT_TIMEOUT) p.mx = p.my = 0;
    if (p.dead) { if (now >= p.dead) spawn(p); return; }
    if (now < p.frozen) { p.dash = null; return; } // bị đóng băng thì ngắt lướt
    if (p.dash) { // đang lướt: đi đúng DASH_DIST chia đều các bước, vẫn bị chặn bởi biên đấu trường
      const k = DASH_DIST / DASH_STEPS;
      p.x = Math.max(R, Math.min(W - R, p.x + p.dash.dx * k));
      p.y = Math.max(R, Math.min(H - R, p.y + p.dash.dy * k));
      if (--p.dash.left <= 0) p.dash = null;
      return;
    }
    if (!(p.mx || p.my)) return;
    p.x = Math.max(R, Math.min(W - R, p.x + p.mx * SPEED * dt));
    p.y = Math.max(R, Math.min(H - R, p.y + p.my * SPEED * dt));
  });
  room.proj = room.proj.filter(b => {
    b.x += b.vx * dt; b.y += b.vy * dt;
    if (now > b.end || b.x < 0 || b.x > W || b.y < 0 || b.y > H) return false;
    for (const q of room.players) {
      if (q !== b.o && !q.dead && Math.hypot(q.x - b.x, q.y - b.y) <= R + 70) { dmg(room, q, 20); return false; }
    }
    return true;
  });
  room.zones = room.zones.filter(z => {
    if (z.k === 'thunder' && z.hit && now >= z.hit) { // sét chạm đất: tính sát thương một lần, đúng vị trí người chơi lúc này
      z.hit = 0;
      room.players.forEach(q => {
        if (q !== z.o && !q.dead && Math.hypot(q.x - z.x, q.y - z.y) <= z.r + R) dmg(room, q, THUNDER_DMG);
      });
    }
    if (now >= z.end) return false;
    if (z.k === 'poison' && now >= z.next) {
      z.next += 500;
      room.players.forEach(q => {
        if ((POISON_HITS_OWNER || q !== z.o) && !q.dead && Math.hypot(q.x - z.x, q.y - z.y) <= z.r + R) dmg(room, q, 5, 'poison');
      });
    }
    return true;
  });
  room.fx = room.fx.filter(f => now < f.end);
}

function snapshot(room) {
  const now = Date.now();
  const S = {
    t: 's',
    st: Math.round(room.simT),   // đồng hồ mô phỏng, client dùng để nội suy
    p: room.players.map(p => ({
      x: +p.x.toFixed(1), y: +p.y.toFixed(1), hp: p.hp,
      ack: p.ack, age: Math.round(p.age),   // lệnh di chuyển đã áp dụng và đã chạy bao lâu
      di: p.dashId, dl: p.dash ? p.dash.left : 0, dc: Math.max(0, p.dashAt - now),  // lướt: mã lệnh gần nhất, số bước còn lại, hồi chiêu (ms)
      dx: +p.dx.toFixed(2), dy: +p.dy.toFixed(2),
      fz: Math.max(0, p.frozen - now),
      rs: p.dead ? Math.max(0, p.dead - now) : 0,
      sk: p.sk,
      cd: p.sk.map(id => id ? Math.max(0, (p.cdAt[id] || 0) - now) : 0),
      ps: room.zones.some(z => z.k === 'poison' && z.o !== p && Math.hypot(p.x - z.x, p.y - z.y) <= z.r + R)
    })),
    b: room.proj.map(b => [Math.round(b.x), Math.round(b.y), b.id]),
    z: room.zones.map(z => ({ k: z.k, o: z.o.i, x: z.x, y: z.y, r: z.r, l: z.end - now })),
    f: room.fx,
    ev: room.ev
  };
  room.ev = [];
  room.players.forEach(p => send(p.ws, S));
}
// Vòng lặp tích lũy: timer có trễ thế nào thì tốc độ trong game vẫn không đổi
let lastLoop = performance.now();
setInterval(() => {
  const t = performance.now(), elapsed = t - lastLoop;
  lastLoop = t;
  rooms.forEach(r => {
    if (r.players.length !== 2) return;
    r.acc = Math.min(r.acc + elapsed, 250);
    while (r.acc >= STEP) {
      r.acc -= STEP;
      step(r);
      if (++r.steps % SNAP_EVERY === 0) snapshot(r);
    }
  });
}, 8);

// ---- Nhận lệnh từ người chơi ----
// Hướng ngắm: chỉ nhận vector hữu hạn, khác 0, rồi tự chuẩn hóa
function setAim(p, m) {
  const x = +m.ax, y = +m.ay, n = Math.hypot(x, y);
  if (!Number.isFinite(n) || n < 0.01) return;
  p.dx = x / n; p.dy = y / n;
}
function game(ws, m) {
  const p = ws.p, room = ws.room, now = Date.now();
  if (!room || room.players.length < 2) return;
  if (m.t === 'in') {
    let x = +m.mx || 0, y = +m.my || 0;
    if (!Number.isFinite(x) || !Number.isFinite(y)) x = y = 0;
    const n = Math.hypot(x, y);
    if (n > 1) { x /= n; y /= n; }
    p.next = { mx: x, my: y, seq: Number.isSafeInteger(m.seq) ? m.seq : 0 };
    p.inAt = now;
    setAim(p, m);
  } else if (m.t === 'dash') {
    // hướng lướt do client gửi (hướng di chuyển, hoặc hướng ngắm nếu đứng yên); server tự chuẩn hóa và kiểm tra
    const id = Number.isSafeInteger(m.id) ? m.id : 0, x = +m.dx, y = +m.dy, n = Math.hypot(x, y);
    if (p.dead || now < p.frozen || now < p.dashAt || p.dash || !Number.isFinite(n) || n < 0.01) return send(ws, { t: 'dr', id });
    p.dashAt = now + DASH_CD; p.dashId = id;
    p.dash = { dx: x / n, dy: y / n, left: DASH_STEPS };
    setAim(p, m);
  } else if (p.dead) return;
  else if (m.t === 'equip') {
    if (!Array.isArray(m.sk) || Math.hypot(p.x - room.chest.x, p.y - room.chest.y) > CHEST_RANGE + 30) return;
    const used = new Set();
    p.sk = [0, 1, 2, 3, 4].map(i => {
      const id = m.sk[i];
      if (SK[id] && !used.has(id)) { used.add(id); return id; }
      return null;
    });
  } else if (now < p.frozen) return;
  else if (m.t === 'atk') {
    if (now < p.atkAt) return;
    p.atkAt = now + 600;
    setAim(p, m);
    line(room, p, 75, 44, 5, '#ffffff');
  } else if (m.t === 'skill') {
    const id = p.sk[m.i | 0];
    if (!id || now < (p.cdAt[id] || 0)) return;
    p.cdAt[id] = now + CD;
    setAim(p, m);
    cast(room, p, id, m);
  }
}

wss.on('connection', ws => {
  send(ws, { t: 'hello', W, H, R, SPEED, MAXHP, CD, CHEST, CHEST_RANGE, SK, DASH_DIST, DASH_MS: DASH_STEPS * STEP, DASH_CD, THUNDER_R, THUNDER_RANGE, THUNDER_DELAY, THUNDER_MS });
  ws.on('message', raw => {
    let m; try { m = JSON.parse(raw); } catch { return; }
    if (!m || typeof m !== 'object') return;
    if (m.t === 'create') { leave(ws); join(ws, mkRoom(false), profile(m)); }
    else if (m.t === 'pve') { leave(ws); joinPve(ws, profile(m)); }
    else if (m.t === 'exit') leave(ws);
    else if (m.t === 'quick') {
      leave(ws);
      join(ws, [...rooms.values()].find(r => r.pub && r.players.length === 1) || mkRoom(true), profile(m));
    } else if (m.t === 'join') {
      leave(ws);
      const r = rooms.get(String(m.code));
      if (!r) return send(ws, { t: 'err', m: 'Không tìm thấy phòng.' });
      if (r.players.length >= 2) return send(ws, { t: 'err', m: 'Phòng đã đầy.' });
      join(ws, r, profile(m));
    } else if (ws.p) game(ws, m);
  });
  ws.on('close', () => leave(ws));
});
