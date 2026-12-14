// Server nhỏ: phục vụ index.html + WebSocket. Server giữ toàn bộ trạng thái trận (authoritative).
const http = require('http'), fs = require('fs'), path = require('path'), crypto = require('crypto');
const { WebSocketServer } = require('ws');

// ---- Thông số dễ chỉnh ----
let W = 1200, H = 700; // kích thước thế giới của phòng đang xử lý (useGrid đổi theo phòng)
const R = 18, SPEED = 220, MAXHP = 100, CD = 5000, RESPAWN = 3000;
const STEP = 1000 / 60;     // bước mô phỏng cố định (ms)
const SNAP_EVERY = 2;       // gửi trạng thái mỗi 2 bước (30 lần/giây)
const INPUT_TIMEOUT = 500;  // không nhận được lệnh di chuyển quá lâu thì đứng lại (ms)
const CHEST = { x: 600, y: 350 }, CHEST_RANGE = 110;
const SPAWN = [{ x: 150, y: 350 }, { x: 1050, y: 350 }];
// Phòng tập (PvE): hình nộm đứng giữa đấu trường nên rương được dời lên phía trên
const PVE_SPAWN = { x: 350, y: 350 }, PVE_DUMMY = { x: W / 2, y: H / 2 }, PVE_CHEST = { x: 600, y: 130 };
// ---- Vật cản của bản đồ (cây thông, người tuyết, hộp quà, đèn, vòng chuông, bụi cây, hàng rào, dây đèn, viền tuyết) ----
// Lưới ô OB_CELL x OB_CELL đơn vị: 1 = vật cản. Server gửi nguyên lưới cho client (hello.OBM) nên hai bên luôn dùng đúng một bản.
// OBP = ô mà TÂM người chơi không được đứng (vật cản nở thêm bán kính R). Mọi di chuyển dùng obMove nên server và dự đoán của client cho cùng kết quả.
const OB_CELL = 4;
let OBW = 0, OBH = 0, OB = null, OBP = null;
function obInit(bytes, w, h, r) {
  OBW = Math.ceil(w / OB_CELL); OBH = Math.ceil(h / OB_CELL);
  OB = new Uint8Array(OBW * OBH);
  for (let i = 0; i < OB.length; i++) OB[i] = (bytes[i >> 3] >> (i & 7)) & 1;
  OBP = OB.slice();
  const rc = Math.ceil(r / OB_CELL) + 1, hc = OB_CELL / 2;
  for (let cy = 0; cy < OBH; cy++) for (let cx = 0; cx < OBW; cx++) {
    const i = cy * OBW + cx;
    if (!OB[i]) continue;
    if (cx > 0 && cx < OBW - 1 && cy > 0 && cy < OBH - 1 && OB[i - 1] && OB[i + 1] && OB[i - OBW] && OB[i + OBW]) continue; // ô bên trong: đã được ô biên phủ
    const ox = cx * OB_CELL + hc, oy = cy * OB_CELL + hc;
    for (let ty = Math.max(0, cy - rc); ty <= Math.min(OBH - 1, cy + rc); ty++) for (let tx = Math.max(0, cx - rc); tx <= Math.min(OBW - 1, cx + rc); tx++) {
      const dx = Math.max(Math.abs(tx * OB_CELL + hc - ox) - hc, 0), dy = Math.max(Math.abs(ty * OB_CELL + hc - oy) - hc, 0);
      if (dx * dx + dy * dy <= r * r) OBP[ty * OBW + tx] = 1;
    }
  }
}
const obCell = (g, x, y) => { const cx = Math.floor(x / OB_CELL), cy = Math.floor(y / OB_CELL); return cx < 0 || cy < 0 || cx >= OBW || cy >= OBH ? 1 : g[cy * OBW + cx]; };
const obAt = (x, y) => OB ? obCell(OB, x, y) : 0;   // điểm (đạn) nằm trong vật cản?
const obPB = (x, y) => OBP ? obCell(OBP, x, y) : 0; // tâm người chơi đứng ở đây có chạm vật cản?
// Điểm đứng được gần nhất (dùng khi bị đẩy / dịch chuyển / sinh ra sát vật cản)
function obFree(x, y) {
  if (!OBP || !obPB(x, y)) return [x, y];
  const c0x = Math.floor(x / OB_CELL), c0y = Math.floor(y / OB_CELL); let best = null, bd = 1e18;
  for (let r = 1; r < 60 && !best; r++) for (let dy = -r; dy <= r; dy++) for (let dx = -r; dx <= r; dx++) {
    if (Math.max(Math.abs(dx), Math.abs(dy)) !== r) continue;
    const cx = c0x + dx, cy = c0y + dy; if (cx < 0 || cy < 0 || cx >= OBW || cy >= OBH || OBP[cy * OBW + cx]) continue;
    const px = cx * OB_CELL + OB_CELL / 2, py = cy * OB_CELL + OB_CELL / 2, d = (px - x) * (px - x) + (py - y) * (py - y);
    if (d < bd) { bd = d; best = [px, py]; }
  }
  return best || [x, y];
}
// Đi từ (x, y) tới (nx, ny), bị vật cản chặn và trượt dọc mặt vật cản; chia nhỏ để không xuyên qua. Trả về [x, y] mới.
function obMove(x, y, nx, ny) {
  if (!OBP) return [nx, ny];
  if (obPB(x, y)) { const f = obFree(x, y); x = f[0]; y = f[1]; }
  const n = Math.max(1, Math.ceil(Math.hypot(nx - x, ny - y) / 2)), sx = (nx - x) / n, sy = (ny - y) / n;
  let cx = x, cy = y;
  for (let i = 0; i < n; i++) {
    const tx = cx + sx, ty = cy + sy;
    if (!obPB(tx, ty)) { cx = tx; cy = ty; }
    else if (!obPB(tx, cy)) cx = tx;
    else if (!obPB(cx, ty)) cy = ty;
    else break;
  }
  return [cx, cy];
}
// Tỉ lệ (0..1) của đoạn (x0, y0) -> (x1, y1) đi được trước khi chạm vật cản; 1 = không chạm. lead > 0: lấy điểm cách tâm lead đơn vị phía trước (đạn có lõi);
// lead = 0: đạn xuất phát bên trong vật cản thì được phép bay ra ngoài (không bị chết ngay).
function obClip(x0, y0, x1, y1, lead) {
  if (!OB) return 1;
  const dx = x1 - x0, dy = y1 - y0, len = Math.hypot(dx, dy); if (len < 1e-9) return 1;
  lead = lead || 0;
  const lx = dx / len * lead, ly = dy / len * lead, n = Math.max(1, Math.ceil(len));
  let inside = !lead && obAt(x0, y0), last = 0;
  if (lead && obAt(x0 + lx, y0 + ly)) return 0;
  for (let i = 1; i <= n; i++) {
    const t = i / n, hit = obAt(x0 + dx * t + lx, y0 + dy * t + ly);
    if (inside) { if (!hit) inside = false; last = t; continue; }
    if (hit) return last;
    last = t;
  }
  return 1;
}
// Lưới vật cản (300 x 175 ô, mỗi ô 4 đơn vị, bit nhỏ trước, base64) dựng từ ảnh bản đồ Giáng Sinh; ảnh được co giãn vừa đúng W x H.
const OB_B64 = '/////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////w/+//////////////8H////////////////////////////////8P////////////////H9////////////////////////////nw////9//////8///88fn/////////////////////+P////8//x8Pf/8ff//////P///Pn5+Pj5fz4f//////////////g/nz//Hw8/fx5//v///8//548fj5+PH5/n8/H///////////+Pn/H48f/g4PPj8+f9//9//P78+fD4+fnxMD4f/v////////////MAAB8/DgYAP35+zP//P8fvjx8ADs8fHwDg8eH///////////9/BgDg8GMAAPDj5wf8//8D+Pz4AADg/PABABwf3P///////////wcAAAAeAAAAfj4cgP//HwDHBwcAAIAHAAAAYADw//////////9/AAAAAAAAAAAeAAD4//8BAAAAAAAAAAAAAAAAAP7//////////w8AAAAAAAAAAAAAAP//HwAAAAAAAAAAAAAAAADg////////////AQAAAAAAAAAAAADg//8AAAAAAAAAAAAAAAAAAP///////////x8AAAAAAAAAAAAAAPz/AwAAAAAAAAAAAAAAAADg////////////AQAAAAAAAAAAAAAA/w8AAAAAAAAAAAAAAAAA/////////////x8AAAAAAAAAAAAAAIAfAAAAAAAAAAAAAAAAAP//////////////AQAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAD4//////////////8AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAgP//////////////DwAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAADA/////////////z8AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAPj/////////////AwAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA/////////////z8AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAPD/////////////AwAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA/////////////z8AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAPD/////////////AwAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA/////////////z8AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAPD/////////////AQAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAACA/////////////w8AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAPz///////////8PAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAADA////////////PwAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAPj///////////8AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA/P//////////AwAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAID//////////wcAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA4P////////8HAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAD8////////DwAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAIf//////yEAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA8P////8PAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAD//////wAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA8P////8HAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAD+////HwAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAP7//z8AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAADg////AQAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAP7//wMAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAACA//8/AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAMD//wMAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA+P8/AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAMD//w8AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA/v//AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAPD//x8AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAACA////AQAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAPj//z8AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAACA////AwAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAPj//z8AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAACA////AwAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAPj//z8AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAACA////AwAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAPj//z8AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAACA////AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAPj//x8AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAACA////AwAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAPj//z8AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAADA////AwAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAPz//z8AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAADA////AwAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAPz//z8AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAADA////AwAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAPz//z8AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAACA////AwAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAPD//z8AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA/v//AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAMD//wcAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA/v9/AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAOD//wcAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA/v9/AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAOD//wMAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA/P8fAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAID//wEAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA+P8fAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAID//wEAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA+P8fAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAOD//wMAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAADA//8fAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAP7//wEAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAADA//8PAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAID//wMAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA+P9/AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAMD//w8AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA/P//AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAOD//w8AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA/v//AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAPD//w8AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAACA////AQAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAPj//z8AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAACA////AwAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAPj//z8AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAACA////AwAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAPj//z8AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAADA////AwAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAPz//w8AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAACA////AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAPD//x8AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAACA////AwAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAPj//z8AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAADA////AwAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAPz//z8AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAADA////AwAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAPz//38AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAADA////HwAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAPz//z8AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAACA////AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA8Pn//wcAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAMD//P8/AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA/M///wMAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAf/P9/AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAQOD//wMAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA/P8/AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAID//wEAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA+P8fAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAID//wEAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA+P9/AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAMD//wcAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA/P9/AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAMD//wcAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA/v//AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAPD//x8AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA////AQAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAPj//x8AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAD4////AwAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAwP///z8AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAD+////AwAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA/v/////gAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAPD/////nx8AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAACA////////AwAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAP////////8BAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAD4/////////wAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAwP////////8fAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAD8/////////wEAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAgP////////8fAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAADA/////3/APwAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAHjg////B3AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAP7//z8AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAADA////AwAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAPj//x8AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA/v//AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAOD//w8AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA////AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAPD//z8AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAADA////BwAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAP7//38AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAD4////h3EAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAADA8P//////DwAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAP7///////8AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAADw////////HwAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAP////////8fAAAAAAAAAAAAAAAAAHjgAQAAAAAAAAAAAAAAAID//////////wcA4AMAAAAAAAAAAACEjz8GAAAAAAAAAAAAAAAA/v//////////AQD/AAAAAAAAAAAA4P//ewAAAAAAAAAAAIAPAPj//////////79z/B8AAAAAAAAAAAD+//8HAAAAAAAAAAAA/OP8////////////////AQAAAAAAgA8A/////wcA+AAAAAAAAOD//////////////////x8AAAAAAAD8A/j/////AeAfAAAAAAAA/v//////////////////PwAAAAAA4H+A/////x8A/wMAAAAAAP////////////////////8HAAAAAAD+B/j/////AfB/AAAAfwD4/////////////////////wAAAAAA8P/8//////+H/wcAAPgPwP////////////////////8/AAAAAID/7///////f/j/AADA/wH//////////////////////x8AAAAA/P/////////P/w8AgP8//P//////////////////////9wcAAP7/////////////wQf///////////////////////////////P//////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////w8=';
obInit(Buffer.from(OB_B64, 'base64'), W, H, R);
// ---- Lưới vật cản theo phòng ----
// Lưới OB/OBP/OBW/OBH ở trên là biến chung; mỗi phòng có thể dùng lưới riêng (phòng không khai báo grid = lưới đấu trường như cũ).
// useGrid() được gọi ở đầu step() và game(): chỉ chạy đồng bộ trong một luồng, và mọi lời gọi ob* đều nằm trong hai hàm này (không có timer / async nào gọi ob*).
// Nếu sau này thêm mã gọi ob* ngoài step()/game() thì phải gọi useGrid(room.grid || ARENA_GRID) trước.
const getGrid = () => ({ OB, OBP, OBW, OBH, W, H });
const useGrid = g => { OB = g.OB; OBP = g.OBP; OBW = g.OBW; OBH = g.OBH; W = g.W; H = g.H; };
const ARENA_GRID = getGrid();
// ---- Sảnh (lobby riêng của từng người chơi) ----
// Thị trấn tu tiên 2800 x 2000 (lớn hơn đấu trường), mọi số là bội của 4. Nền sảnh là ảnh (LOBIMG trong index.html); vật cản `so` được đo khớp theo ảnh đó, client nhận lưới vật cản dựng từ nó.
// so = vật cản [x, y, w, h, loại, kiểu]: b tường thành, H đại điện, h nhà, s sạp chợ, f hàng rào, p trụ, l đèn đá (hình chữ nhật); t cây, w ao, r đá (hình elip).
// fl = trang trí đi qua được [x, y, w, h, loại]: road, plaza, yy (thái cực), sand, pave, flower, portal.
const LOBBY = {
  W: 2800, H: 2000,
  // Cây / đèn / nhà / quầy / bảng: chỉ vật cản phần CHÂN (gốc cây, đế đèn, nửa dưới nhà); tán cây + mái nhà do client vẽ đè lên nhân vật đứng phía sau (lớp chiều sâu)
  so: [
    // Tường thành bao quanh (vạch theo ảnh nền sảnh)
    [0, 0, 2800, 80, 'b'], [0, 1876, 2800, 124, 'b'], [0, 80, 80, 1796, 'b'], [2720, 80, 80, 1796, 'b'],
    // Bắc: đại điện tông môn (mái + thân), sư tử đá hai bên bậc thềm
    [1048, 20, 704, 296, 'H'], [1104, 316, 592, 64, 'H'],
    [1088, 388, 188, 212, 'p'], [1536, 388, 216, 212, 'p'],
    // Đông bắc: võ đài (nhà có kiếm chéo), cờ, bảng hiệu, bụi cây
    [1960, 304, 448, 156, 'h', 2], [1840, 432, 60, 48, 'p'],
    [2456, 432, 56, 48, 'p'],
    // Bảng xếp hạng (giữa hai đèn đá phía đông và bụi cây)
    [1596, 716, 124, 40, 'p'],
    // Nhà (cúp, nhà phụ, hai nhà phía nam)
    [224, 300, 380, 144, 'h', 1], [652, 296, 320, 136, 'h', 1],
    [276, 1608, 224, 132, 'h', 1], [1856, 1644, 408, 148, 'h', 1],
    // Tây: chợ + cột đèn
    [208, 896, 208, 100, 's', 0], [492, 896, 208, 100, 's', 1], [760, 896, 200, 100, 's', 2],
    [204, 1252, 208, 80, 's', 2], [492, 1252, 204, 80, 's', 1], [988, 936, 48, 52, 'p'],
    // Đông: sân luyện võ (hàng rào, hở phía tây và hai khe bắc/nam)
    [1948, 816, 264, 44, 'f'], [2360, 816, 308, 44, 'f'], [1948, 1284, 264, 44, 'f'],
    [2364, 1284, 304, 44, 'f'], [2636, 860, 36, 424, 'f'],
    // Tường đá thấp
    [236, 644, 292, 144, 'f'], [532, 732, 420, 56, 'f'], [588, 1332, 404, 48, 'f'],
    [1868, 1356, 724, 104, 'f'],
    // Đèn đá
    [1040, 368, 48, 28, 'l'], [1708, 368, 52, 28, 'l'], [1232, 616, 48, 32, 'l'],
    [1512, 612, 64, 36, 'l'], [1232, 808, 56, 28, 'l'], [1504, 808, 68, 28, 'l'],
    [1036, 1200, 64, 32, 'l'], [1696, 1200, 64, 32, 'l'], [1244, 1352, 48, 28, 'l'],
    [1504, 1352, 56, 28, 'l'], [992, 1784, 64, 36, 'l'], [1744, 1784, 72, 36, 'l'],
    // Nam: bệ cổng truyền tống (hai bên lối vào)
    [1248, 1596, 80, 88, 'p'], [1136, 1684, 192, 160, 'p'],
    [1472, 1596, 76, 88, 'p'], [1472, 1684, 192, 160, 'p'],
    // Ao và đá
    [1744, 568, 692, 268, 'w'], [500, 1376, 596, 352, 'w'], [2336, 1444, 356, 268, 'w'],
    [108, 1740, 112, 92, 'r'], [2468, 696, 68, 68, 'r'],
    // Cây (xanh, hoa hồng) và bụi cây
    [192, 244, 40, 36, 't', 1], [140, 712, 40, 36, 't', 1], [2592, 328, 40, 36, 't', 1],
    [184, 1624, 40, 36, 't', 1], [1748, 1524, 40, 36, 't', 1], [584, 156, 48, 40, 't', 0],
    [132, 532, 48, 40, 't', 0], [1912, 140, 48, 40, 't', 0], [2472, 160, 48, 40, 't', 0],
    [2564, 708, 48, 40, 't', 0], [2624, 1424, 48, 40, 't', 0], [2344, 1832, 48, 40, 't', 0],
    [2624, 1832, 48, 40, 't', 0], [592, 380, 84, 84, 't', 2], [944, 396, 100, 104, 't', 2],
    [912, 504, 84, 80, 't', 2], [76, 836, 92, 88, 't', 2], [80, 1204, 84, 84, 't', 2],
    [868, 1232, 84, 84, 't', 2], [992, 1340, 152, 104, 't', 2], [496, 1712, 92, 84, 't', 2],
    [604, 1788, 152, 96, 't', 2], [1048, 1712, 88, 84, 't', 2], [1800, 1304, 56, 60, 't', 2],
    [2504, 1804, 84, 60, 't', 2], [1728, 744, 72, 76, 't', 2], [1796, 156, 60, 56, 't', 2],
    [524, 652, 64, 96, 't', 2], [960, 740, 136, 96, 't', 2],
  ],
  fl: [
    [1320, 440, 160, 1400, 'road'], [480, 980, 1840, 160, 'road'],
    [160, 760, 800, 600, 'pave'], [1960, 824, 680, 472, 'sand'],
    [1120, 440, 560, 120, 'pave'], [1200, 1620, 400, 220, 'pave'],
    [1040, 700, 720, 720, 'plaza'], [1260, 920, 280, 280, 'yy'], [1304, 1676, 192, 120, 'portal'],
    ...[[520, 440], [880, 420], [2240, 420], [2640, 520], [520, 1580], [240, 1760], [1040, 1600], [1640, 1780], [2200, 1560], [1800, 440]].map(([x, y]) => [x, y, 112, 72, 'flower']),
  ],
  spawn: { x: 1400, y: 1280 }, dummy: { x: 2300, y: 1060 }, chest: { x: 2100, y: 940 }, // rương đặt trong sân luyện, cạnh hình nộm (ngoài tầm trùng nút)
  leash: 420, // người chơi rời quá xa chỗ hình nộm thì buổi luyện tự kết thúc (hình nộm không đuổi khắp thị trấn)
};
(function () {
  const { W: LW, H: LH } = LOBBY, cw = LW / OB_CELL, ch = LH / OB_CELL, bytes = Buffer.alloc(Math.ceil(cw * ch / 8));
  for (const [x, y, w, h, k] of LOBBY.so) for (let cy = y / OB_CELL; cy < (y + h) / OB_CELL; cy++) for (let cx = x / OB_CELL; cx < (x + w) / OB_CELL; cx++) {
    if ('twr'.includes(k) && ((cx * OB_CELL + 2 - x - w / 2) / (w / 2)) ** 2 + ((cy * OB_CELL + 2 - y - h / 2) / (h / 2)) ** 2 > 1) continue;
    const i = cy * cw + cx; bytes[i >> 3] |= 1 << (i & 7);
  }
  obInit(bytes, LW, LH, R); W = LW; H = LH; LOBBY.grid = getGrid(); // dựng OBP cho lưới sảnh bằng chính obInit
  LOBBY.msg = { OBM: bytes.toString('base64'), W: LW, H: LH, so: LOBBY.so, fl: LOBBY.fl };
  useGrid(ARENA_GRID);
})();
// Lướt (dash): đi nhanh DASH_DIST đơn vị trong DASH_STEPS bước mô phỏng (9 bước = 150ms), hồi chiêu đúng 3 giây
const DASH_DIST = 200, DASH_STEPS = 9, DASH_CD = 3000;
const NAME_MAX = 12, CHAR_COUNT = 10; // tên tối đa 12 ký tự; số kiểu nhân vật (khớp với client)
// Lôi Trạch: đánh xuống vùng mặt đất do người chơi chọn. Sát thương 35; bán kính vùng (= nửa bề rộng 75 của tia cũ) và tầm 450 (= độ dài tia cũ) giữ nguyên.
// Tia sét rơi sau THUNDER_DELAY ms (đủ để thấy tia giáng xuống và là lúc tính sát thương); hiệu ứng kéo dài tổng cộng THUNDER_MS.
// Nhanh hơn trước một chút: delay 300 -> 220 ms, tổng 700 -> 600 ms (client đọc cả hai qua gói 'hello').
const THUNDER_R = 37.5, THUNDER_RANGE = 450, THUNDER_DMG = 35, THUNDER_DELAY = 220, THUNDER_MS = 600;
// Lăng Ba Vi Bộ (Thân Pháp): dịch chuyển tức thời 3 lần theo đường chữ Z. Mỗi bước tiến TP_DIST/3 về phía trước, lệch ngang lần lượt +TP_W, -TP_W, 0
// (điểm cuối luôn nằm đúng trên trục hướng đi, cách điểm xuất phát TP_DIST). Mỗi điểm bị kẹp trong đấu trường. Bước đầu xảy ra ở bước mô phỏng kế tiếp, các bước sau cách nhau TP_HOP_STEPS (5 bước ≈ 83ms).
const TP_DIST = 270, TP_W = 70, TP_HOP_STEPS = 5, TP_CD = 5000, TP_FX_MS = 450;
// Kiếm Ảnh: mỗi lần dùng sinh 1 thanh kiếm ma xoay quanh người tung và bám theo họ. Tối đa KA_MAX thanh cùng lúc (đầy thì thanh cũ nhất bị thay tại chỗ), mỗi thanh tồn tại đúng KA_LIFE ms.
// Mỗi thanh gây KA_DMG sát thương khi chạm đối thủ (chạm liên tục thì lặp lại sau KA_HIT_GAP ms; rời ra rồi chạm lại thì tính ngay). Hồi chiêu 1,5 giây (SK.kiemanh.cd).
// Hình học: kiếm nằm dọc theo bán kính, tâm kiếm cách người tung r = KA_R0 + KA_RN*(n-1) (n = số kiếm đang có), dài KA_LEN, nửa bề rộng KA_HALFW. Góc = pha chung (quay đều KA_SPIN rad/s) + độ lệch riêng của từng kiếm;
// độ lệch và bán kính được làm mượt (KA_EASE) để khi số kiếm đổi thì đội hình tự dàn lại đều nhau, không nhảy.
const KA_MAX = 7, KA_LIFE = 12000, KA_DMG = 7, KA_HIT_GAP = 600, KA_SPIN = 3.4, KA_R0 = 84, KA_RN = 4, KA_LEN = 104, KA_HALFW = 10, KA_EASE = 9;
// Hỏa Cầu: tốc độ bay (đơn vị/giây). Khống Kiếm lấy tốc độ này làm chuẩn.
const FIREBALL_SPEED = 450;
// Khống Kiếm: phóng lần lượt các Kiếm Ảnh đang xoay lúc bấm, thanh cũ nhất trước. Thanh đầu rời đội hình ngay, các thanh sau cách nhau đúng KK_GAP_STEPS bước mô phỏng (18 bước = 300ms).
// Lúc rời đội hình, vị trí xuất phát và hướng bay được chốt MỘT lần (nhắm vào vị trí đối thủ lúc đó). Kiếm đứng tại chỗ KK_WINDUP_STEPS bước (9 bước = 150ms, hoạt ảnh phóng)
// rồi bay thẳng nhanh hơn Hỏa Cầu 30%, trúng người đầu tiên thì biến mất, trượt thì bay tới khi ra khỏi đấu trường. Vùng trúng = thân kiếm (KA_LEN, KA_HALFW).
const KK_DMG = 8, KK_CD = 5000, KK_SPEED = FIREBALL_SPEED * 13 / 10, KK_GAP_STEPS = 18, KK_WINDUP_STEPS = 9;
// Huyết Tiễn: mũi tên máu bay thẳng, cứ đúng HT_TURN_STEPS bước mô phỏng (30 bước = 500ms) lại đổi hướng MỘT lần về vị trí mới nhất của đối thủ; giữa hai lần không lái.
// Sống tối đa HT_LIFE_STEPS bước (300 bước = 5 giây). Chạm mặt trong của tường (dày HT_WALL, đúng bằng tường được vẽ) hoặc trúng người thì biến mất ngay.
// Tốc độ dùng chung mốc Hỏa Cầu (đổi HT_SPEED nếu muốn nhanh / chậm hơn). Vị trí đạn là ĐẦU mũi tên; vùng trúng = đường đầu tên đi qua, nửa bề rộng HT_HALFW.
// Sau khi kết thúc, đường bay còn được gửi thêm HT_LINGER ms (đồng hồ mô phỏng) để client vẽ nốt điểm kết thúc và vệt máu mờ dần (HT_TRAIL ms).
const HT_DMG = 20, HT_CD = 8000, HT_SPEED = FIREBALL_SPEED, HT_TURN_STEPS = 30, HT_LIFE_STEPS = 300, HT_HALFW = 8, HT_WALL = 12, HT_TRAIL = 900, HT_LINGER = HT_TRAIL + 400;
// Tuyết Tẫn Phá Thiên (Nguyên Tố > Băng): kỹ năng kéo-để-ngắm. Bấm nút = triệu hồi nỏ băng và vào chế độ ngắm (đứng yên, server chặn đi lại / lướt / dịch chuyển), thả ra = bắn NGAY một mũi tên băng.
// Tên bay thẳng đúng hướng ngắm lúc thả, tốc độ đúng gấp 4,8 lần Huyết Tiễn (nhanh hơn 20% so với mức 4 lần cũ: TT_SPEED = HT_SPEED * 24 / 5), không đổi hướng, biến mất ngay khi trúng người hoặc chạm tường (HT_WALL, cùng tường với Huyết Tiễn).
// Vùng trúng hẹp và dài: đoạn thẳng từ đuôi (TT_TAIL sau đầu tên) tới đầu tên, nửa bề rộng TT_HALFW; mỗi bước quét cả đoạn tên đi qua nên không xuyên người dù bay rất nhanh. Sát thương 45, hồi chiêu 15 giây (tính lúc bắn, huỷ ngắm thì không tốn).
// Trúng người (không bị Khí Thuẫn chặn) thì sinh một "băng giam" TT_TRAP_MS (khối băng + gai băng quanh mục tiêu) và mục tiêu bị đóng băng thật đúng bằng thời gian đó: không đi lại, lướt, đánh thường hay dùng kỹ năng được. Server gửi đường bay + hiệu ứng lặp trong các gói để mọi máy tự vẽ giống nhau, mỗi mã chỉ phát một lần.
// Ngắm bị huỷ (không bắn, không hồi chiêu) khi: chết, choáng, bị băng, bị đẩy lùi, đổi trang bị, hoặc mất lệnh từ client quá TT_AIM_TIMEOUT ms.
const TT_DMG = 45, TT_CD = 15000, TT_SPEED = HT_SPEED * 24 / 5, TT_HALFW = 5, TT_TAIL = 48, TT_LIFE_STEPS = 120, TT_TRAIL = 450, TT_LINGER = TT_TRAIL + 400, TT_TRAP_MS = 1500, TT_TRAP_LINGER = TT_TRAP_MS + 500, TT_AIM_TIMEOUT = 2000;
// Khí Thuẫn: một lớp khiên khí (buff 'khi_thuan'), tồn tại KT_MS, hồi chiêu KT_CD. Chặn trọn ĐÚNG MỘT lần sát thương (mọi đòn đi qua dmg()) rồi nổ ngay.
// Vụ nổ tức thời, không gây sát thương: đối thủ trong bán kính KT_R bị đẩy ra KT_KB đơn vị (qua KT_KB_STEPS bước mô phỏng = 200ms, nhanh lúc đầu rồi chậm dần) và bị choáng STUN_MS.
// Dùng lại khi khiên còn: làm mới thời gian của đúng lớp khiên đó (quy ước chung của applyFx: không cộng dồn).
// Phòng tập: hình nộm bị đẩy sẽ trượt về chỗ cũ (KT_RETURN đơn vị mỗi bước) sau khi hết choáng. KT_LINGER: thời gian còn gửi thông tin vụ nổ cho client vẽ.
const KT_MS = 45000, KT_CD = 30000, KT_R = 180, KT_KB = 160, KT_KB_STEPS = 12, STUN_MS = 1500, KT_LINGER = 1300, KT_RETURN = 6;
// Phòng tập, chế độ Active của hình nộm (bật/tắt bằng nút khi đứng trong tầm DUM_RANGE): có DUM_HP máu, đuổi theo với tốc độ DUM_SPEED, dừng ở khoảng cách DUM_STOP,
// và khi đối thủ trong khoảng DUM_REACH thì đánh thường gây DUM_DMG sát thương mỗi DUM_ATK_MS (lần đầu cũng chờ ngần đó sau khi bật). Hết máu thì về lại chế độ thường ngay.
const DUM_RANGE = 110, DUM_HP = 100, DUM_DMG = 1, DUM_SPEED = 150, DUM_STOP = 60, DUM_REACH = 80, DUM_ATK_MS = 1000;
// Tinh Vẫn Hỏa (Nguyên Tố > Hỏa): triệu hồi MỘT ngọn lửa quỷ đỏ thẫm lơ lửng bên cạnh người tung, bám theo họ đúng TV_MS (10 giây) rồi tự tan. Hồi chiêu đúng TV_CD (22 giây, tính từ lúc tung).
// Mọi mốc thời gian đếm theo BƯỚC mô phỏng (1 bước = STEP ms) nên chính xác và dừng cùng trận khi Ranked tạm dừng: 10s = 600 bước, 0,5s = 30 bước, 1,2s = 72 bước, 3,5s = 210 bước, 1s = 60 bước.
// Trong lúc có hiệu ứng: cứ đúng TV_SHOOT_STEPS bước ngọn lửa bắn 1 đạn lửa về phía đối thủ (mốc đầu tiên sau 0,5s; mốc rơi đúng lúc hết hạn vẫn bắn nên tổng 20 đạn). Mỗi đạn có đồng hồ riêng: cứ đúng TV_TURN_STEPS bước kể từ lúc bắn lại chốt MỘT lần hướng mới theo vị trí mới nhất của đối thủ, giữa hai lần bay thẳng;
// sống tối đa TV_LIFE_STEPS bước kể từ lúc bắn; chạm mặt trong của tường (HT_WALL, cùng tường với Huyết Tiễn) hoặc trúng người thì biến mất ngay. Hết 10 giây thì ngừng bắn nhưng các đạn đã bắn vẫn bay tiếp tới khi chạm tường / hết 3,5 giây của riêng chúng.
// Hồi máu: cứ TV_HEAL_STEPS bước hồi TV_HEAL HP (qua heal() nên không vượt MAXHP), bộ đếm riêng của kỹ năng này (không dùng chung với Sinh Mộc / Tam Khí). Hiệu ứng trạng thái 'tinh_van' chỉ để hiển thị thời gian còn lại; hạn của nó luôn được kéo theo bộ đếm bước.
// Sát thương gốc TV_DMG đi qua dmg() như mọi đòn khác (Khí Thuẫn chặn được, buff tăng sát thương như Khí Lực vẫn áp dụng). Đạn gửi cho client dạng đường bay rút gọn (chỉ các đỉnh còn nằm trong TV_KEEP ms gần nhất) + điểm kết thúc, gửi lặp trong TV_LINGER ms, client nhận diện bằng mã nên không phát trùng.
const TV_CD = 22000, TV_MS = 10000, TV_STEPS = Math.round(TV_MS / STEP), TV_SHOOT_STEPS = Math.round(500 / STEP), TV_TURN_STEPS = Math.round(1200 / STEP), TV_LIFE_STEPS = Math.round(3500 / STEP), TV_HEAL_STEPS = Math.round(1000 / STEP);
const TV_DMG = 3, TV_HEAL = 1, TV_SPEED = FIREBALL_SPEED, TV_HALFW = 9, TV_TRAIL = 450, TV_KEEP = TV_TRAIL + 150, TV_LINGER = 1300;
const TV_OFF_X = 30, TV_OFF_Y = -14, TV_FOLLOW = 9, TV_SIDE_EDGE = 70; // ngọn lửa nằm lệch TV_OFF_X sang bên và TV_OFF_Y lên trên người tung; bám mượt (TV_FOLLOW = độ nhạy, 1/giây); gần tường (TV_SIDE_EDGE) thì đổi sang bên kia
// Hỏa Chủng (Fire Seed) — cơ chế DÙNG CHUNG của cả hệ Hỏa, không thuộc riêng kỹ năng nào. Hạt là vật thể độc lập trên mặt đất (room.seeds): có vị trí, vòng đời đếm theo BƯỚC mô phỏng (dừng cùng trận Ranked khi tạm dừng), tự biến mất khi hết hạn.
// Đối thủ (không phải chủ hạt) chạm hạt (khoảng cách <= FS_TOUCH + R) thì hạt nổ ngay và gây FS_DMG sát thương nhỏ (đi qua dmg() như mọi đòn khác). Tối đa FS_MAX hạt cùng lúc mỗi phòng, đầy thì hạt cũ nhất bị gỡ.
// Giao diện cho kỹ năng: fsSpawn (SINH hạt tại vị trí bất kỳ), fsQuery (tìm hạt trong tầm), fsAbsorb (HẤP THỤ: gỡ tối đa N hạt gần nhất trong tầm, trả về danh sách để kỹ năng tự tính cường hóa), fsRemove. Công thức cường hóa nằm trong từng kỹ năng, không nằm ở đây.
// Mỗi hạt chỉ có MỘT kết cục (nổ / hết hạn / bị hấp thụ / bị đẩy khỏi giới hạn): fsRemove gỡ hạt khỏi danh sách trước rồi mới xử lý nên không thể xử lý lần hai. Client nhận danh sách hạt đang có + các hạt vừa kết thúc (gửi lặp trong FS_LINGER ms, nhận diện bằng mã).
const FS_MAX = 80, FS_TOUCH = 24, FS_DMG = 2, FS_LINGER = 1300;
// Hỏa Long Đạn (thay thế Hỏa Cầu, vẫn là kỹ năng 'fireball': giữ ô, phím, hồi chiêu chung CD, sát thương 20, tốc độ FIREBALL_SPEED, tầm trúng R + 70 và thời gian bay 1,5s như Hỏa Cầu cũ).
// Đầu rồng lửa bay thẳng. Mỗi bước quét cả đoạn đường vừa đi (không xuyên người). Chỉ có MỘT kết cục: trúng người (sát thương + nổ + đẩy lùi HL_KB đơn vị trong HL_KB_STEPS bước, rồi sinh đúng MỘT Hỏa Chủng sống HL_SEED_MS tại điểm nổ)
// hoặc chạm tường (mặt trong của tường HT_WALL, cùng tường với Huyết Tiễn): chỉ nổ tan, không sát thương, không đẩy, không Hỏa Chủng. Hết HL_LIFE_STEPS bước thì tan. Cùng một bước vừa chạm người vừa chạm tường thì cái nào gặp trước trên đường bay thắng (bằng nhau: người).
const HL_SPEED = FIREBALL_SPEED, HL_DMG = 20, HL_HIT = 70, HL_LIFE_STEPS = Math.round(1500 / STEP), HL_KB = 90, HL_KB_STEPS = 12, HL_SEED_MS = 10000, HL_LINGER = 1300;
// Hồng Liên Nghiệp Hỏa (Nguyên Tố > Hỏa): kéo-để-ngắm hướng, thả ra là phóng MỘT nụ sen lửa bay thẳng (hướng gửi kèm trong lệnh 'skill'; server không giữ trạng thái ngắm nên người tung vẫn đi lại tự do khi đang ngắm).
// Mọi số đo của kỹ năng tính bằng "pixel game" (1 pixel game = LN_PX = 4 đơn vị thế giới, cùng quy ước với client và Phượng Dực Thiển): tầm tối đa LN_RANGE (200px), tốc độ LN_SPEED (150px/giây), bán kính vụ nổ LN_R (20px).
// Nụ sen bay thẳng, mỗi bước quét cả đoạn đường vừa đi (không xuyên người). Chỉ có MỘT kết cục (b.done chặn mọi xử lý lần hai): trúng người đối thủ (thân người chạm vòng R + LN_HIT) / chạm mặt trong của tường (HT_WALL) / bay đủ LN_RANGE -> nổ NGAY tại điểm đó.
// Cùng một bước vừa chạm người vừa chạm tường / đủ tầm thì điểm gặp trước trên đường bay thắng (bằng nhau: người).
// Vụ nổ (lnBoom) xử lý tức thời, đúng một lần: mỗi đối thủ có thân người chạm vòng bán kính LN_R (khoảng cách tâm <= LN_R + R, cùng quy ước với mọi kỹ năng khác) chịu LN_DMG sát thương (qua dmg(): Khí Thuẫn chặn được, buff vẫn áp dụng) và bị đẩy lùi LN_KB đơn vị trong LN_KB_STEPS bước, hướng từ tâm nổ ra ngoài.
// l.hit (tập người đã trúng) bảo đảm mỗi người chỉ nhận sát thương một lần cho mỗi vụ nổ; các khung hoạt ảnh sau đó không gây thêm gì.
// Sau LN_ANIM_MS (hoạt ảnh nở rồi tàn xong) sinh ĐÚNG LN_SEED_N Hỏa Chủng qua fsSpawn (hệ thống Hỏa Chủng dùng chung, mỗi hạt sống LN_SEED_MS và tương tác bình thường), xếp đều 120 độ quanh tâm nổ ở khoảng cách LN_SEED_DIST, hạt đầu theo hướng bay; hạt nằm ngoài đấu trường thì bị kẹp vào trong (tam giác méo nhẹ).
// l.seeded chặn sinh trùng. Đếm theo BƯỚC mô phỏng (dừng cùng trận Ranked khi tạm dừng). Client nhận: ln = nụ sen đang bay [mã, chủ, x0, y0, góc, t0], lx = vụ nổ [mã, chủ, x, y, góc, t nổ, lý do 'hit' | 'wall' | 'range', x0, y0, t phóng] gửi lặp trong LN_LINGER, nhận diện bằng mã (cùng mã với nụ sen).
const LN_PX = 4, LN_CD = 8000, LN_RANGE = 200 * LN_PX, LN_SPEED = 150 * LN_PX, LN_HIT = 10, LN_R = 20 * LN_PX, LN_DMG = 25, LN_KB = 60, LN_KB_STEPS = 10;
const LN_ANIM_MS = 900, LN_ANIM_STEPS = Math.max(1, Math.round(LN_ANIM_MS / STEP)), LN_SEED_N = 3, LN_SEED_DIST = 60, LN_SEED_MS = 10000, LN_LINGER = LN_ANIM_MS + 600;
// Lôi Cầu (Nguyên Tố > Lôi): kéo-để-ngắm hướng, thả ra là phóng MỘT quả cầu sét bay thẳng (hướng gửi kèm trong lệnh 'skill'; người tung vẫn đi lại tự do). Mọi số đo tính bằng "pixel game" (1 pixel game = LC_PX = 4 đơn vị thế giới, cùng quy ước Hồng Liên / Chu Tước / client).
// Bay: giây đầu tiên LC_V1 (90px/s), từ hết giây đó trở đi LC_V2 (50px/s), tới khi chạm tường (lõi bán kính LC_CORE = 10px chạm mặt trong của tường HT_WALL) hoặc hết LC_LIFE_STEPS (10 giây); chạm tường là biến mất ngay. Đạn không dừng khi chạm người (xuyên qua), người tung không bị trúng.
// Điện trường: bán kính LC_R0 (30px), gây LC_DPS (4) sát thương MỖI 0,5 GIÂY (mỗi nhịp trúng cộng 1 tầng Tĩnh Điện) lên đối thủ trong vùng (thân người chạm vòng: khoảng cách tâm <= bán kính + R, cùng quy ước mọi kỹ năng khác). Mỗi đối thủ có đồng hồ nhịp riêng b.tk (đếm LẠI sau mỗi nhịp, chạy cả khi đứng ngoài vùng):
//   nhịp đầu ngay khi bước vào vùng, sau đó tối đa 1 nhịp / LC_TICK_STEPS bước (0,5 giây) nên ra vào liên tục cũng không bị trừ máu thêm.
// Kích hoạt lại: trong LC_WIN_STEPS (2 giây đầu, đếm theo bước mô phỏng) bấm lại -> điện trường nở từ LC_R0 lên LC_R1 (45px) trong LC_EXP_STEPS bước (1,25 giây), rồi giữ LC_R1 tới hết đời cầu. ĐÚNG MỘT LẦN ngay lúc bấm lại:
//   (1) nổ LC_BURST (30) sát thương lên đối thủ trong vùng điện trường lúc đó (bán kính hiện tại); (2) sóng xung kích toàn bản đồ KÍCH NỔ Tĩnh Điện trên MỌI đối thủ (thay cho 2 sát thương cố định cũ; mỗi người tiêu hết tầng của riêng mình). Cờ b.ex >= 0 chặn kích hoạt lần hai nên không thể lặp.
//   Mọi sát thương đi qua dmg() (Khí Thuẫn chặn được, Khí Lực... vẫn áp dụng; ngoài vòng đấu Ranked thì không có hiệu lực).
// Hồi chiêu LC_CD (15 giây) KHÔNG tính lúc bấm lần đầu mà tính khi: bấm lần hai / hết 2 giây mà không bấm / cầu biến mất (chạm tường) trước 2 giây. Trong 2 giây đó ô kỹ năng ở trạng thái sẵn sàng (hồi chiêu = 0) để báo "bấm lại được".
// Cầu là thực thể riêng (room.orbs), không nằm trong room.proj nên Càn Khôn Phản Chấn không phản được (vùng điện, không phải đạn). Đường bay bị Khí Tường chặn như mọi vật bay (tường chịu sát thương một lần, cầu biến mất).
// Client nhận lc = cầu [mã, chủ, x0, y0, góc, t phóng, t bắt đầu nở (0 = chưa), 0 | [t kết thúc, x, y, lý do]] (client tự tính quỹ đạo + bán kính theo đồng hồ mô phỏng), lf = sự kiện hình ảnh [mã, loại (0 nổ, 1 sóng xung kích), chủ, x, y, thời điểm] (gửi lặp trong LC_LINGER, client nhận diện bằng mã nên chỉ phát một lần), p.lw = ms còn lại để bấm lại (0 = không có).
const LC_PX = 4, LC_CD = 15000, LC_V1 = 90 * LC_PX, LC_V2 = 50 * LC_PX, LC_FAST_STEPS = Math.round(1000 / STEP), LC_LIFE_STEPS = Math.round(10000 / STEP), LC_CORE = 10 * LC_PX;
const LC_R0 = 30 * LC_PX, LC_R1 = 45 * LC_PX, LC_DPS = 4, LC_WALL_DMG = 7, LC_TICK_STEPS = Math.round(500 / STEP), LC_WIN_STEPS = Math.round(2000 / STEP), LC_EXP_STEPS = Math.round(1250 / STEP);
const LC_BURST = 30, LC_LINGER = 1500; // sóng xung kích toàn bản đồ không còn sát thương cố định: kích nổ Tĩnh Điện (xem khối TĨNH ĐIỆN)
// Chu Tước Chân Thân (Nguyên Tố > Hỏa, tuyệt kỹ): đứng yên niệm CT_CAST_MS (hồi chiêu CT_CD tính NGAY lúc bấm, kể cả khi hủy / bị ngắt). Trong lúc niệm vẫn kéo để ngắm tự do (client gửi hướng liên tục).
// Mọi số đo tính bằng \"pixel game\" (1 pixel game = CT_PX = LN_PX = 4 đơn vị thế giới, cùng quy ước Hồng Liên / Phượng Dực): hạt bay về trận pháp CT_SEED_SPEED (120px/giây), Chu Tước bay CT_SPEED (270px/giây), bán kính nổ CT_R (120px).
// Hấp thụ: CHỈ Hỏa Chủng của chính người niệm (hạt của đối thủ không hút được), qua hệ thống Hỏa Chủng dùng chung (fsAbsorb-cùng cơ chế fsRemove: mỗi hạt chỉ hấp thụ được đúng một lần). Hạt đang bị hút (s.pull) không nổ khi bị chạm và không hết hạn; hạt đã hấp thụ bị tiêu hủy vĩnh viễn kể cả khi hủy niệm.
// Hạt tới nơi (cách tâm <= CT_ABSORB_R hoặc một bước bay) là bị hấp thụ ngay. Hết niệm: ngừng hút ngay, hạt còn dang dở được thả tại chỗ (tiếp tục đếm hạn / tương tác như cũ). Mỗi hạt hấp thụ cộng CT_SEED_DMG sát thương nổ.
// Niệm xong (ph = 1) mà người chơi còn giữ: thả tay (lệnh 'fire') là phóng Chu Tước thẳng theo hướng ngắm. Lệnh thả đến sớm tối đa CT_FIRE_EARLY_STEPS bước (trễ mạng) được xếp hàng phóng đúng lúc niệm xong; thả sớm hơn nữa = hủy.
// Va chạm (quét cả đoạn đường mỗi bước, không xuyên người): trúng người -> CT_HIT_DMG sát thương trực tiếp (một sự kiện) rồi nổ tại điểm đó; chạm tường (HT_WALL) -> chỉ nổ. Vụ nổ bán kính CT_R gây CT_SEED_DMG x số hạt (0 hạt = không sát thương, một sự kiện riêng), mỗi người đúng một lần (e.hit). b.done: mỗi đạn đúng MỘT va chạm và MỘT vụ nổ.
// Hủy / ngắt (chết, choáng, băng, bị đẩy lùi, hết vòng, lướt / dịch chuyển, đổi trang bị, mất lệnh quá CT_AIM_TIMEOUT ms): không phóng, hồi chiêu vẫn tính, hạt đã hấp thụ không hoàn lại. Client nhận: p.ck = [pha, ms niệm còn lại, số hạt đã hút, hướng x, y]; ct = đạn đang bay [mã, chủ, x0, y0, góc, t phóng, số hạt]; cx = vụ nổ (gửi lặp trong CT_LINGER).
const CT_PX = 4, CT_CD = 40000, CT_CAST_MS = 3000, CT_CAST_STEPS = Math.max(1, Math.round(CT_CAST_MS / STEP));
const CT_SEED_SPEED = 120 * CT_PX, CT_SEED_DMG = 2, CT_ABSORB_R = 6;
const CT_SPEED = 270 * CT_PX, CT_HIT_DMG = 10, CT_HIT = 10 * CT_PX, CT_R = 120 * CT_PX, CT_LIFE_STEPS = Math.round(4000 / STEP);
// Trận pháp gây sát thương: mỗi CT_FORM_TICK_STEPS bước (1 giây) gây CT_FORM_DMG (= 5 sát thương / giây) lên đối thủ đứng trong trận pháp. Bán kính = đúng hình vẽ ở client: CT_FORM_R (ảnh trận pháp đầy đủ, 61 px game x 4) x (CT_FORM_MIN + (1 - CT_FORM_MIN) x tiến độ niệm) — client phóng to trận pháp từ 0,3 lên 1 theo tiến độ niệm.
const CT_FORM_R = 244, CT_FORM_MIN = 0.3, CT_FORM_DMG = 5, CT_FORM_TICK_STEPS = Math.round(1000 / STEP);
const CT_AIM_TIMEOUT = 2000, CT_FIRE_EARLY_STEPS = 6, CT_ANIM_MS = 900, CT_FIRE_MS = 2000, CT_LINGER = CT_ANIM_MS + CT_FIRE_MS + 300; // CT_FIRE_MS: lửa còn cháy trên mặt đất sau vụ nổ (chỉ hình ảnh, không sát thương)
// Phượng Dực Thiển (Hỏa): niệm PD_CAST_STEPS bước rồi nổ nhỏ quanh người (PD_EXP_DMG sát thương + đẩy lùi PD_EXP_KB, KHÔNG choáng), sau đó có cánh lửa trong PD_MS ms:
// tốc độ hiện tại x PD_SPEED, hồi PD_HEAL mỗi PD_HEAL_STEPS bước, cứ PD_SPACING đơn vị đã đi (thế giới, 120 = 30 pixel màn hình) để lại một mảng lửa cháy sống PD_TRAIL_MS ms (đối thủ đứng lên chịu PD_TRAIL_DMG mỗi PD_TICK_MS),
// mỗi đoạn vệt sinh đúng MỘT Hỏa Chủng qua fsSpawn (độc lập với đoạn vệt). Chạm người đối thủ: PD_HIT_DMG sát thương một lần mỗi lần tiếp xúc (phải tách ra rồi chạm lại), có nổ nhỏ, không sinh Hỏa Chủng.
const PD_CD = 20000, PD_CAST_STEPS = 30, PD_MS = 10000, PD_SPEED = 1.4, PD_HEAL = 1, PD_HEAL_STEPS = 30;
const PD_EXP_R = 90, PD_EXP_DMG = 5, PD_EXP_KB = 60, PD_EXP_KB_STEPS = 8;
const PD_SPACING = 120, PD_TRAIL_MS = 7000, PD_TRAIL_R = 40, PD_FLAME_SPACING = 60, PD_FLAME_R = 30, PD_TRAIL_DMG = 2, PD_TICK_MS = 500, PD_TICK_STEPS = Math.round(PD_TICK_MS / STEP), PD_HIT_DMG = 5, PD_HIT_DIST = 2 * R, PD_LINGER = 1300;
// Thái Hư Thiên Phượng Ấn (Nguyên Tố > Hỏa): buff tự thân. Niệm TH_CAST_MS (hủy nếu chết / choáng / băng / bị đẩy lùi / hết vòng, hủy thì không tính hồi chiêu; hồi chiêu TH_CD tính khi niệm xong, như Phượng Dực Thiển) rồi có Thiên Phượng TH_MS.
// FIRE_SKILLS = id các kỹ năng đăng ký ở nhánh Hỏa (khớp TREE.hoa.sk ở client). Chỉ sát thương do chính các kỹ năng này gây ra (truyền id qua thBegin) mới kích hoạt cơ chế bên dưới; KHÔNG xét loại sát thương hay hiệu ứng hình ảnh.
// Hỏa Chủng (fsStep) là cơ chế dùng chung của hệ Hỏa chứ không phải kỹ năng nên KHÔNG thuộc phạm vi này.
// "Sự kiện sát thương" (fe, thBegin -> dmg(..., fe) -> thEnd): một đòn / một vụ nổ / một nhịp, dù trúng bao nhiêu mục tiêu. Các sự kiện được xử lý tuần tự, xong hẳn mới tới sự kiện sau nên không thể tính trùng.
//   Chỉ tính khi có ít nhất một mục tiêu bị trúng thật (dmg() trả true: không bị Khí Thuẫn chặn, không ở ngoài vòng đấu Ranked).
//   Hệ số sát thương chốt MỘT lần lúc bắt đầu sự kiện: 1 + TH_DMG_BONUS (nếu Thiên Phượng còn) + TH_STACK_BONUS x số tầng (tầng còn hạn thì vẫn cộng dù Thiên Phượng đã hết); nhân với các hệ số buff khác (Khí Lực...).
//   Lúc kết thúc sự kiện (chỉ khi Thiên Phượng còn lúc bắt đầu): hồi TH_LIFESTEAL x tổng sát thương THẬT trên mọi mục tiêu (qua heal(): không vượt MAXHP).
//   Tầng Thiên Hỏa: mỗi sự kiện +1 tầng (tối đa TH_STACK_MAX), làm mới hạn TH_STACK_MS của mọi tầng, kéo dài Thiên Phượng thêm TH_EXT_MS (không giới hạn). Chỉ nhận tầng khi Thiên Phượng còn.
//   Đủ TH_STACK_MAX tầng: sự kiện trúng kế tiếp (kể cả khi Thiên Phượng đã hết) tiêu hết tầng (sự kiện đó không nhận thêm tầng) và nổ thêm TH_BOOM_DMG sát thương lên mục tiêu trúng đầu tiên, đúng một lần; vụ nổ không nhân hệ số Thiên Phượng / tầng (TH_BOOM_SCALED = true để nhân), không sinh tầng, không tự kích lại.
//   Đếm giờ theo BƯỚC mô phỏng (dừng cùng trận Ranked khi tạm dừng). Chết / hồi sinh / hết vòng: mất cả Thiên Phượng lẫn tầng.
const FIRE_SKILLS = new Set(['fireball', 'tinhvan', 'phuongduc', 'honglien', 'thaihu', 'chutuoc']);
// HIỆU ỨNG CHÁY (debuff, dùng chung cho cả hệ Hỏa): MỌI lần sát thương Hỏa trúng người thật (dmg() trả về true: không bị Khí Thuẫn chặn, không ngoài vòng đấu Ranked, người đó còn sống) đều gây / làm mới cháy BURN_MS; mỗi BURN_TICK_STEPS bước mất BURN_DMG máu.
//   "Sát thương Hỏa" = dmg() có sự kiện Hỏa fe (thBegin với id thuộc FIRE_SKILLS: đòn trực tiếp, từng người trúng vụ nổ, từng nhịp...) HOẶC loại đòn k nằm trong FIRE_DMG_KINDS (cơ chế dùng chung của hệ Hỏa không phải kỹ năng: Hỏa Chủng 'fs').
//   KỸ NĂNG HỎA MỚI tự được áp dụng mà không cần sửa gì thêm: chỉ cần đã có trong FIRE_SKILLS và gọi thBegin(room, chủ, id) / dmg(..., fe) như các kỹ năng Hỏa hiện có (cơ chế Thái Hư cũng dùng đúng lối này). Cơ chế dùng chung mới kiểu Hỏa Chủng: thêm loại đòn vào FIRE_DMG_KINDS.
//   Sát thương của chính hiệu ứng cháy (k = 'burn') không có fe và không thuộc FIRE_DMG_KINDS nên KHÔNG tự gây / làm mới cháy; nó cũng không nhân hệ số sát thương nào (cố định BURN_DMG).
//   Làm mới cháy chỉ kéo dài thời gian tồn tại (p.burn.left), KHÔNG đặt lại nhịp (p.burn.tk): bị đánh liên tục vẫn mất máu đều mỗi giây. Đếm theo BƯỚC mô phỏng (dừng cùng trận Ranked khi tạm dừng); chết / hồi sinh / hết vòng: hết cháy.
const BURN_MS = 3000, BURN_STEPS = Math.round(BURN_MS / STEP), BURN_TICK_STEPS = Math.round(1000 / STEP), BURN_DMG = 2;
const FIRE_DMG_KINDS = new Set(['fs']);
const TH_CD = 100000, TH_MS = 45000, TH_CAST_MS = 500, TH_CAST_STEPS = Math.max(1, Math.round(TH_CAST_MS / STEP)), TH_STEPS = Math.round(TH_MS / STEP);
const TH_DMG_BONUS = 0.30, TH_LIFESTEAL = 0.5;
const TH_STACK_MAX = 10, TH_STACK_BONUS = 0.02, TH_STACK_MS = 30000, TH_STACK_STEPS = Math.round(TH_STACK_MS / STEP), TH_EXT_MS = 4000, TH_EXT_STEPS = Math.round(TH_EXT_MS / STEP);
const TH_BOOM_DMG = 30, TH_BOOM_SCALED = false, TH_LINGER = 1300;
// Nguyên Thủy Khí Tường (Nguyên Tố > Phong): dựng một bức tường khí trong suốt hình trụ, tâm đặt ĐÚNG chỗ người tung đứng lúc tung (tường đứng yên, không đi theo người).
// Hình học thật của tường chỉ là vòng tròn bán kính BW_R trên mặt đất (chiều cao vẽ trên màn hình chỉ để trang trí, không ảnh hưởng va chạm / chặn chiêu / vùng bảo vệ). Tồn tại BW_MS (đếm theo BƯỚC mô phỏng nên dừng cùng trận Ranked khi tạm dừng), hồi chiêu BW_CD.
// Độ bền BW_HP chỉ có ở server (client nhận để đồng bộ nhưng KHÔNG hiển thị thanh máu / con số). Tường vỡ NGAY khi độ bền về 0 hoặc hết BW_MS.
// Hồi máu: chỉ CHỦ tường, chỉ khi tâm người đứng trong vùng (khoảng cách <= BW_R) và tường còn; BW_HEAL HP mỗi giây (cộng dồn phần lẻ theo bước, heal không vượt MAXHP; chỉ hiện số hồi mỗi BW_EV_STEPS bước cho đỡ rối).
// Cách ly hai chiều: (1) đối phương không đi / lướt / dịch chuyển / bị đẩy xuyên qua tường (thân người R không được chồng vào vòng: giữ cách tâm tường >= BW_R + R); đối phương đang đứng sẵn trong vùng lúc tường mọc bị đẩy ra ngay;
// (2) mọi đòn đánh (đạn bay, đường thẳng, vùng, kiếm xoay...) KHÔNG đi xuyên mặt tường theo cả hai chiều; đòn của đối phương bị chặn thì trừ độ bền bằng SÁT THƯƠNG THẬT (đã nhân Khí Lực / Thái Hư...), mỗi đòn chỉ một lần; đòn của chính chủ tường không bao giờ trừ độ bền.
// Vùng / vụ nổ chỉ làm hại người cùng "phía" với điểm xuất phát của nó (phía = tập các tường mà điểm đó nằm trong). Đòn đánh thường cũng tính như mọi đòn khác (BW_BASIC_BLOCKS).
const BW_CD = 10000, BW_MS = 2000, BW_STEPS = Math.max(1, Math.round(BW_MS / STEP)), BW_R = 240, BW_HP = 35;
const BW_HEAL = 5, BW_EV_STEPS = 60;       // 5 HP / giây
const BW_HIT_LINGER = 800, BW_END_LINGER = 1300;   // ms (đồng hồ mô phỏng) còn gửi sự kiện trúng tường / tường tan cho client vẽ
// Càn Khôn Phản Chấn (Phi nguyên tố > Vũ): vòm nửa hình tròn bán kính CK_R, nửa PHÍA TRƯỚC hướng đi, bám theo người tung trong CK_MS (đếm theo BƯỚC mô phỏng nên dừng cùng trận Ranked khi tạm dừng), hồi chiêu CK_CD tính từ lúc dùng.
// Chặn đúng MỘT đạn bay hợp lệ của đối phương rồi tan; đạn bị chặn được phản về người bắn gốc nhanh x CK_SPD_MUL, mọi sát thương do nó gây ra x CK_DMG_MUL. Chi tiết cơ chế + quy ước cho kỹ năng đạn mới: xem khối "CÀN KHÔN PHẢN CHẤN" phía trên hàm line().
const CK_CD = 8000, CK_MS = 1500, CK_STEPS = Math.max(1, Math.round(CK_MS / STEP)), CK_R = 90, CK_SPD_MUL = 1.2, CK_DMG_MUL = 0.8, CK_END_LINGER = 1300;
const POISON_HITS_OWNER = false; // Độc Địa có gây sát thương cho chính người dùng không
// ---- Ranked PvP (server quyết định toàn bộ: phòng, trạng thái trận, kết quả vòng, điểm) ----
// Power Rating: mỗi tài khoản bắt đầu RATING_START điểm, tối thiểu 0. Thắng 2-0: +2, thắng 2-1: +1, thua 0-2: -2, thua 1-2: -1. Trận thường không bao giờ đổi điểm.
// Khu an toàn chỉ có MỘT lần đầu trận (RK_SAFE_STEPS bước mô phỏng = 60 giây). Hết mỗi vòng nghỉ RK_BREAK_STEPS bước (3 giây) rồi hồi phục + về điểm xuất phát.
// Mất kết nối: trận tạm dừng (đồng hồ tính theo bước mô phỏng nên cũng dừng), mỗi người có tổng RK_GRACE_MS để nối lại (đăng nhập lại hoặc dùng mã nối lại tự động). Hết quỹ thời gian / bấm thoát = xử thua.
const RATING_START = 100, RK_WINS = 2, RK_SAFE_STEPS = 3600, RK_BREAK_STEPS = 180, RK_GRACE_MS = 30000, LB_TOP = 50;
const ratingOf = a => Number.isFinite(a && a.r) ? a.r : RATING_START;
const DEFAULT_SK = ['thunder', 'fireball', 'ice', 'vitality', 'wind'];
const SK = {
  thunder:  { name: 'Lôi Trạch', desc: 'Giữ nút rồi kéo để chọn vùng, thả ra để sét giáng xuống vùng đó (trong tầm 450). Sát thương 35, cộng 1 tầng Tĩnh Điện.' },
  loicau:   { name: 'Lôi Cầu', cd: LC_CD, desc: 'Kéo để chọn hướng, thả ra để phóng Lôi Cầu bay thẳng: giây đầu tiên 90 pixel/giây, sau đó 50 pixel/giây, biến mất khi chạm tường hoặc sau 10 giây. Điện trường bán kính 30 pixel gây 4 sát thương mỗi 0,5 giây cho đối thủ trong vùng, mỗi lần trúng cộng 1 tầng Tĩnh Điện. Trong 2 giây đầu bấm lại để điện trường nở ra 45 pixel trong 1,25 giây, đồng thời nổ 30 sát thương lên đối thủ trong vùng và phát sóng xung kích toàn bản đồ kích nổ Tĩnh Điện: mỗi tầng gây 2 sát thương và choáng 0,1 giây. Hồi chiêu 15 giây, tính từ lúc bấm lại (hoặc hết 2 giây / cầu biến mất sớm).' },
  fireball: { name: 'Hỏa Long Đạn', desc: 'Bắn một đầu rồng lửa theo hướng ngắm. Trúng người gây 20 sát thương, nổ và đẩy lùi đối thủ, để lại một Hỏa Chủng trên mặt đất trong 10 giây (đối thủ chạm vào sẽ nổ, mất 2 HP). Chạm tường chỉ nổ tan, không để lại Hỏa Chủng.' },
  ice:      { name: 'Băng Tỏa',  desc: 'Vùng băng quanh bạn, đóng băng đối thủ trong vùng 3 giây.' },
  vitality: { name: 'Sinh Mộc',  desc: 'Hồi 30 HP (tối đa 100).' },
  wind:     { name: 'Phong Trảm', desc: 'Lưỡi gió rộng hơn Lôi Trạch, theo hướng ngắm. Sát thương 12.' },
  poison:   { name: 'Độc Địa',   desc: 'Vùng độc kéo dài 5 giây, gây sát thương dần cho đối thủ trong vùng.' },
  langba:   { name: 'Lăng Ba Vi Bộ', mv: true, cd: TP_CD, desc: 'Thân Pháp: biến mất rồi xuất hiện liên tiếp 3 lần theo đường chữ Z về hướng đang đi (đứng yên thì theo hướng ngắm), tiến tổng cộng 270. Thay thế kỹ năng Lướt (đúng vị trí nút Lướt), không chiếm ô trong 5 ô kỹ năng. Hồi chiêu 5 giây.' },
  kiemanh:  { name: 'Kiếm Ảnh', cd: 1500, desc: 'Triệu hồi 1 thanh kiếm ma xoay quanh và bám theo bạn trong 12 giây, mỗi lần chạm đối thủ gây 7 sát thương. Tối đa 7 kiếm cùng lúc, đầy thì thanh cũ nhất biến mất. Hồi chiêu 1,5 giây.' },
  khongkiem: { name: 'Khống Kiếm', cd: KK_CD, desc: 'Phóng lần lượt các Kiếm Ảnh đang xoay quanh bạn về phía đối thủ, mỗi 0,3 giây một thanh. Kiếm bay thẳng, không đuổi theo, mỗi thanh gây 8 sát thương. Cần có Kiếm Ảnh mới dùng được. Hồi chiêu 5 giây.' },
  huyettien: { name: 'Huyết Tiễn', cd: HT_CD, desc: 'Bắn mũi tên máu về phía đối thủ. Cứ 0,5 giây tên đổi hướng một lần theo vị trí mới nhất của đối thủ, giữa hai lần bay thẳng. Trúng gây 20 sát thương. Tồn tại 5 giây, chạm tường thì biến mất. Hồi chiêu 8 giây.' },
  khithuan: { name: 'Khí Thuẫn', cd: KT_CD, desc: 'Tạo khiên khí trong 45 giây, chặn trọn 1 lần sát thương rồi phát nổ: đẩy lùi và làm choáng đối thủ ở gần trong 1,5 giây. Không cộng dồn, dùng lại thì làm mới thời gian. Hồi chiêu 30 giây.' },
  tuyettan: { name: 'Tuyết Tẫn Phá Thiên', cd: TT_CD, desc: 'Giữ nút để triệu hồi nỏ băng và kéo để ngắm (lúc ngắm đứng yên), thả ra để bắn một mũi tên băng cực nhanh bay thẳng, nhanh gấp 4,8 lần Huyết Tiễn. Trúng người gây 45 sát thương và đóng băng đối thủ trong 1,5 giây (không đi lại hay dùng kỹ năng được), bao bọc bằng gai băng; chạm tường thì biến mất. Hồi chiêu 15 giây.' },
  tinhvan:  { name: 'Tinh Vẫn Hỏa', cd: TV_CD, desc: 'Triệu hồi một ngọn lửa quỷ đỏ thẫm bay lơ lửng bên cạnh và bám theo bạn trong 10 giây. Cứ 0,5 giây ngọn lửa tự bắn một đạn lửa về phía đối thủ (gây 3 sát thương, cứ 1,2 giây đổi hướng một lần theo vị trí mới nhất của đối thủ, tồn tại 3,5 giây, chạm tường thì biến mất). Trong lúc đó bạn hồi 1 HP mỗi giây. Hết 10 giây thì ngừng bắn, các đạn đã bắn vẫn bay tiếp. Hồi chiêu 22 giây.' },
  phuongduc: { name: 'Phượng Dực Thiển', cd: PD_CD, desc: 'Niệm 0,5 giây rồi nổ nhỏ quanh người (5 sát thương, đẩy lùi, không choáng). Sau đó có cánh lửa 10 giây: tăng 40% tốc độ hiện tại, hồi 1 HP mỗi 0,5 giây, để lại vệt đốm lửa nhỏ liên tục khi di chuyển (đứng yên thì chỉ một đốm tại chỗ) cùng các mảng lửa lớn (mỗi 30 pixel đi được một mảng; mảng tồn tại 7 giây, đối thủ đứng lên chịu 2 sát thương mỗi 0,5 giây) và mỗi mảng lửa mới sinh đúng một Hỏa Chủng. Xuyên qua đối thủ được; chính thân bạn chạm người đối thủ gây 5 sát thương mỗi lần tiếp xúc. Vẫn dùng được kỹ năng khác; không miễn nhiễm sát thương hay khống chế.' },
  honglien: { name: 'Hồng Liên Nghiệp Hỏa', cd: LN_CD, desc: 'Kéo để chọn hướng, thả ra để phóng một nụ sen lửa bay thẳng, tối đa 200 pixel. Nụ sen nổ ngay khi trúng người, chạm tường hoặc hết tầm: nở thành đóa sen lửa (bán kính 20 pixel), gây 25 sát thương một lần cho mỗi đối thủ trong vùng và đẩy lùi ra xa tâm nổ. Khi sen tàn để lại đúng 3 Hỏa Chủng xếp đều quanh tâm nổ (đối thủ chạm vào sẽ nổ, mất 2 HP). Vẫn di chuyển được khi ngắm. Hồi chiêu 8 giây.' },
  thaihu:   { name: 'Thái Hư Thiên Phượng Ấn', cd: TH_CD, desc: 'Niệm 0,5 giây rồi kích hoạt Thiên Phượng trong 45 giây: mọi kỹ năng nhánh Hỏa gây thêm 30% sát thương và hút máu bằng 50% sát thương thật gây ra. Mỗi lần kỹ năng Hỏa gây sát thương thành công bạn nhận 1 tầng Thiên Hỏa (+2% sát thương, giữ 30 giây, mỗi tầng mới làm mới mọi tầng) và kéo dài Thiên Phượng thêm 4 giây. Đủ 10 tầng, đòn Hỏa trúng kế tiếp tiêu hết tầng và nổ thêm 30 sát thương lên mục tiêu. Hồi chiêu 100 giây.' },
  chutuoc:  { name: 'Chu Tước Chân Thân', cd: CT_CD, desc: 'Tuyệt kỹ: đứng yên niệm 3 giây (kéo để ngắm tự do), hút mọi Hỏa Chủng của bạn trên bản đồ về trận pháp (120 pixel/giây), mỗi hạt hút được cộng 2 sát thương nổ. Trận pháp gây 5 sát thương mỗi giây cho đối thủ đứng trong phạm vi. Niệm xong, thả tay để phóng Chu Tước bay thẳng 270 pixel/giây: trúng người gây 10 sát thương rồi nổ; chạm tường chỉ nổ. Vụ nổ bán kính 120 pixel gây 2 x số hạt đã hút (mỗi người một lần). Hồi chiêu 40 giây tính ngay lúc bấm, kể cả khi hủy hoặc bị ngắt; hạt đã hút không hoàn lại.' },
  khituong: { name: 'Nguyên Thủy Khí Tường', cd: BW_CD, desc: 'Dựng một bức tường khí trong suốt hình trụ (bán kính 240) quanh chỗ bạn đứng, tồn tại 2 giây. Bạn được hồi 5 HP mỗi giây khi đứng trong tường. Đối thủ không thể đi xuyên tường, mọi chiêu thức không thể xuyên qua tường theo cả hai chiều. Chiêu của đối thủ trúng tường sẽ làm hao tường; tường vỡ khi bị đánh quá nhiều hoặc hết 2 giây.' },
  tamkhi:   { name: 'Tam Khí Quy Lai', cd: 15000, desc: 'Hồi ngay 50 HP, sau đó mất dần 6 HP mỗi 1,5 giây (tổng mất tối đa 60 HP, không tự gây chết). Tăng 50% sát thương gây ra trong 7 giây. Hồi chiêu 15 giây.' },
  cankhon:  { name: 'Càn Khôn Phản Chấn', cd: CK_CD, desc: 'Dựng vòm nửa hình tròn (bán kính 90) phía trước hướng đang đi, bám theo bạn trong 1,5 giây (đứng yên thì giữ nguyên hướng; chưa từng đi thì theo hướng ngắm). Chặn đúng 1 đạn bay của đối thủ đi vào từ mặt cong rồi tan: đạn bị phản về phía đối thủ nhanh 120%, gây 80% sát thương gốc, giữ nguyên hiệu ứng phụ. Đạn vào từ mặt sau không bị chặn. Không phản được đòn đóng băng, đòn nổ vùng, đòn không phải đạn bay. Hồi chiêu 8 giây.' }
};

// ---- Hệ thống hiệu ứng trạng thái (buff / debuff) dùng chung cho mọi kỹ năng ----
// Mỗi loại hiệu ứng khai báo trong FX: name, debuff (true = có hại), dur (ms) và tùy chọn:
//   mods: { dmgOut: 1.5 }       hệ số sát thương GÂY RA (nhiều hiệu ứng khác loại thì nhân với nhau)
//   every + tick(room, p, e)    chạy mỗi `every` ms; trả về false để kết thúc hiệu ứng sớm
//   init()                      dữ liệu riêng của từng hiệu ứng (vd. tổng HP đã hồi)
// Áp lại cùng một loại = làm mới thời gian (KHÔNG cộng dồn). Một kỹ năng gọi applyFx nhiều lần để cho nhiều hiệu ứng cùng lúc.
// Client nhận danh sách còn lại của mỗi người trong snapshot (p.fx) và tên/loại hiệu ứng trong gói 'hello'.
const QI_MS = 1000;                                  // thời lượng hiệu ứng hình ảnh Tam Khí Quy Lai (client đọc qua 'hello')
const QI_HEAL_NOW = 50;                              // hồi ngay khi dùng
const QI_DRAIN = 6, QI_DRAIN_EVERY = 1500, QI_DRAIN_TOTAL = 60; // sau khi hồi: mất dần 6 HP mỗi 1500ms, 10 nhịp = tổng tối đa 60 HP (debuff, không gây chết người)
const QI_BOOST = 1.5, QI_BOOST_MS = 7000;            // +50% sát thương gây ra trong 7 giây
const FX = {
  qi_drain: {
    name: 'Suy Khí', debuff: true,
    dur: QI_DRAIN_EVERY * QI_DRAIN_TOTAL / QI_DRAIN, // 10 nhịp x 1500ms = 15 giây: vừa đủ để mất hết 60 HP
    every: QI_DRAIN_EVERY,
    init: () => ({ lost: 0 }),
    tick(room, p, e) {
      const l = Math.min(QI_DRAIN, QI_DRAIN_TOTAL - e.data.lost, p.hp - 1); // không trừ xuống dưới 1 HP: hiệu ứng này không tự giết người dùng
      if (l > 0) { p.hp -= l; e.data.lost += l; room.ev.push({ x: p.x, y: p.y - R, v: l, c: 'd', k: 'drain' }); } // không chịu hệ số sát thương, chỉ hiện số
      return e.data.lost < QI_DRAIN_TOTAL;           // đủ tổng thì tự kết thúc
    }
  },
  qi_power: { name: 'Khí Lực', debuff: false, dur: QI_BOOST_MS, mods: { dmgOut: QI_BOOST } },
  khi_thuan: { name: 'Khí Thuẫn', debuff: false, dur: KT_MS },
  tinh_van: { name: 'Tinh Vẫn Hỏa', debuff: false, dur: TV_MS }, // chỉ hiển thị thời gian còn lại (logic nằm ở p.tv, đếm theo bước)
  phuong_duc: { name: 'Phượng Dực Thiển', debuff: false, dur: PD_MS, mods: { speed: PD_SPEED } }, // logic ở p.pd (đếm theo bước); mods.speed nhân vào tốc độ hiện tại (hiệu ứng làm chậm sau này cũng chỉ cần khai báo mods.speed < 1)
  thien_phuong: { name: 'Thiên Phượng', debuff: false, dur: TH_MS }, // chỉ hiển thị thời gian còn lại (logic ở p.th, đếm theo bước)
  thien_hoa: { name: 'Thiên Hỏa', debuff: false, dur: TH_STACK_MS },   // chỉ hiển thị thời gian còn lại của các tầng (số tầng ở p.th.n)
  stun: { name: 'Choáng', debuff: true, dur: STUN_MS },  // không đi lại, lướt, đánh thường hay dùng kỹ năng được
  static_elec: { name: 'Tĩnh Điện', debuff: true, dur: 0 }, // chỉ để client biết tên / loại; số tầng nằm ở p.se (không hết hạn theo thời gian, xem khối TĨNH ĐIỆN)
  burn: { name: 'Cháy', debuff: true, dur: BURN_MS }      // chỉ hiển thị thời gian còn lại (logic ở p.burn, đếm theo bước; xem khối HIỆU ỨNG CHÁY)
};
const FX_PUBLIC = Object.fromEntries(Object.entries(FX).map(([id, d]) => [id, { name: d.name, debuff: !!d.debuff }]));

// ---- Tài khoản (đăng ký / đăng nhập) ----
// Mỗi tài khoản gồm: s = muối, h = băm scrypt của mật khẩu, c = ngày tạo (tuyệt đối không lưu mật khẩu gốc).
// Nơi lưu (chọn tự động):
//   - Có biến môi trường DATABASE_URL  -> Postgres (dùng Neon miễn phí): bền vững, không mất khi deploy lại hay Render ngủ. ĐÂY LÀ CÁCH DÙNG KHI TRIỂN KHAI.
//   - Không có DATABASE_URL            -> file JSON trong DATA_DIR (mặc định ./data): chỉ để chạy thử trên máy; trên Render sẽ mất khi deploy lại / khởi động lại.
const DATA_DIR = process.env.DATA_DIR || path.join(__dirname, 'data');
const ACC_FILE = path.join(DATA_DIR, 'accounts.json');
const USER_MIN = 10, USER_MAX = NAME_MAX;   // tên đăng nhập cũng là tên hiển thị nên tối đa bằng NAME_MAX (12)
const PASS_MIN = 8, PASS_MAX = 128;
// Giới hạn chống lạm dụng (bộ đếm nằm trong bộ nhớ, khởi động lại thì xóa)
const FAIL_USER_MAX = 5, FAIL_IP_MAX = 20, FAIL_WIN = 15 * 60 * 1000;   // sai mật khẩu: 5 lần / tài khoản, 20 lần / IP trong 15 phút
const REG_IP_MAX = 20, REG_WIN = 60 * 60 * 1000;                        // đăng ký: 20 tài khoản / IP / giờ (nhiều bạn có thể dùng chung một mạng)
const TRY_IP_MAX = 40, TRY_WIN = 60 * 1000;                             // tổng số lần thử đăng nhập / đăng ký / đổi mật khẩu: 40 / IP / phút
const BAD_LOGIN = 'Sai tên đăng nhập hoặc mật khẩu.', LOCKED = 'Sai quá nhiều lần. Hãy thử lại sau 15 phút.', BUSY = 'Thao tác quá nhanh. Hãy thử lại sau ít phút.';

function loadAccounts() {
  fs.mkdirSync(DATA_DIR, { recursive: true });
  if (!fs.existsSync(ACC_FILE)) return new Map();
  try { return new Map(Object.entries(JSON.parse(fs.readFileSync(ACC_FILE, 'utf8')))); }
  catch (e) { console.error('Không đọc được ' + ACC_FILE + ' (' + e.message + '). Dừng lại để không ghi đè dữ liệu tài khoản.'); process.exit(1); }
}
// Ghi file an toàn: ghi ra file tạm rồi đổi tên, các lần ghi xếp hàng nối đuôi nhau
let saving = Promise.resolve();
function saveFile(accounts) {
  const data = JSON.stringify(Object.fromEntries(accounts)), tmp = ACC_FILE + '.tmp';
  saving = saving.catch(() => {}).then(async () => {
    const fh = await fs.promises.open(tmp, 'w');
    try { await fh.writeFile(data); await fh.sync(); } finally { await fh.close(); }
    await fs.promises.rename(tmp, ACC_FILE);
  });
  return saving;
}
// Giao diện lưu trữ chung (cả hai kiểu đều có đúng 4 hàm):
//   init() · get(u) -> {s,h} hoặc undefined · create(u, rec) -> true nếu tạo được, false nếu tên đã có · setPw(u, {s,h,pc})
function fileStore() {
  const accounts = loadAccounts();
  const matchDone = new Set();   // mã các trận đã tính điểm (chống tính trùng trong cùng một lần chạy server)
  return {
    kind: 'file',
    async init() { console.log('Tài khoản: ' + accounts.size + ' — lưu bằng FILE tại ' + ACC_FILE + ' (chỉ để chạy thử; trên Render hãy dùng DATABASE_URL)'); },
    async get(u) { return accounts.get(u); },
    async create(u, rec) {
      if (accounts.has(u)) return false;           // kiểm tra + thêm xảy ra liền nhau (không có await xen giữa) nên không bị trùng
      accounts.set(u, { ...rec, r: RATING_START });
      try { await saveFile(accounts); } catch (e) { accounts.delete(u); throw e; }
      return true;
    },
    async setPw(u, rec) {
      const old = accounts.get(u); accounts.set(u, { ...old, ...rec });
      try { await saveFile(accounts); } catch (e) { accounts.set(u, old); throw e; }
    },
    async rating(u) { const a = accounts.get(u); return a ? ratingOf(a) : null; },
    async top(n) {
      return [...accounts.entries()].map(([u, a]) => ({ u, r: ratingOf(a), c: a.c || 0 }))
        .sort((x, y) => y.r - x.r || x.c - y.c || (x.u < y.u ? -1 : 1)).slice(0, n).map(x => [x.u, x.r]);
    },
    async rank(u) { const a = accounts.get(u); if (!a) return null; const r = ratingOf(a); let n = 1; for (const b of accounts.values()) if (ratingOf(b) > r) n++; return n; },
    // Ghi kết quả một trận Ranked đúng MỘT lần: trả về { w, l } = điểm mới của người thắng / thua, hoặc null nếu mã trận đã được tính
    async record(rec) {
      if (matchDone.has(rec.id)) return null;
      const aw = accounts.get(rec.w), al = accounts.get(rec.l);
      if (!aw || !al) throw new Error('Thiếu tài khoản');
      const ow = aw.r, ol = al.r;
      aw.r = Math.max(0, ratingOf(aw) + rec.dw); al.r = Math.max(0, ratingOf(al) + rec.dl);
      try { await saveFile(accounts); } catch (e) { aw.r = ow; al.r = ol; throw e; }
      matchDone.add(rec.id);
      return { w: aw.r, l: al.r };
    }
  };
}
function pgStore(url) {
  const { Pool } = require('pg');   // chỉ cần thư viện này khi dùng DATABASE_URL
  const pool = new Pool({ connectionString: url, max: 5, idleTimeoutMillis: 30000, connectionTimeoutMillis: 15000 }); // 15 giây: đủ cho Neon "thức dậy" sau khi ngủ
  pool.on('error', e => console.error('Postgres (kết nối rảnh bị ngắt, sẽ tự nối lại):', e.message)); // không để lỗi này làm sập server
  // Neon tắt máy khi rảnh nên kết nối cũ có thể đã chết: lỗi kết nối (không phải lỗi SQL của server) thì thử lại đúng 1 lần
  const q = async (sql, args) => {
    try { return await pool.query(sql, args); }
    catch (e) { if (/^[0-9A-Z]{5}$/.test(String(e.code || ''))) throw e; return pool.query(sql, args); }
  };
  return {
    kind: 'postgres',
    async init() {
      await q('CREATE TABLE IF NOT EXISTS accounts (username TEXT PRIMARY KEY, salt TEXT NOT NULL, hash TEXT NOT NULL, created BIGINT NOT NULL, pw_changed BIGINT)');
      await q('ALTER TABLE accounts ADD COLUMN IF NOT EXISTS rating INTEGER NOT NULL DEFAULT ' + RATING_START);   // tài khoản cũ tự có 100 điểm
      await q('CREATE INDEX IF NOT EXISTS accounts_rating_idx ON accounts (rating DESC)');
      await q('CREATE TABLE IF NOT EXISTS ranked_matches (id TEXT PRIMARY KEY, winner TEXT NOT NULL, loser TEXT NOT NULL, w_score INTEGER NOT NULL, l_score INTEGER NOT NULL, w_delta INTEGER NOT NULL, l_delta INTEGER NOT NULL, ts BIGINT NOT NULL)');
      const r = await q('SELECT count(*) AS n FROM accounts');
      console.log('Tài khoản: ' + r.rows[0].n + ' — lưu bằng POSTGRES (DATABASE_URL)');
    },
    async get(u) {
      const r = await q('SELECT salt, hash FROM accounts WHERE username = $1', [u]);
      return r.rows[0] ? { s: r.rows[0].salt, h: r.rows[0].hash } : undefined;
    },
    async create(u, rec) { // PRIMARY KEY (phân biệt hoa thường) + ON CONFLICT: hai người đăng ký cùng lúc thì chỉ một người được
      const r = await q('INSERT INTO accounts (username, salt, hash, created) VALUES ($1, $2, $3, $4) ON CONFLICT (username) DO NOTHING', [u, rec.s, rec.h, rec.c]);
      return r.rowCount === 1;
    },
    async setPw(u, rec) { await q('UPDATE accounts SET salt = $2, hash = $3, pw_changed = $4 WHERE username = $1', [u, rec.s, rec.h, rec.pc]); },
    async rating(u) { const r = await q('SELECT rating FROM accounts WHERE username = $1', [u]); return r.rows[0] ? r.rows[0].rating : null; },
    async top(n) { const r = await q('SELECT username, rating FROM accounts ORDER BY rating DESC, created ASC, username ASC LIMIT $1', [n]); return r.rows.map(x => [x.username, x.rating]); },
    async rank(u) {
      const r = await q('SELECT count(*) + 1 AS n FROM accounts WHERE rating > (SELECT rating FROM accounts WHERE username = $1)', [u]);
      return (await this.rating(u)) === null ? null : Number(r.rows[0].n);
    },
    // Một giao dịch: bảng ranked_matches (khóa chính = mã trận) chặn tính điểm hai lần, kể cả khi server khởi động lại giữa chừng
    async record(rec) {
      const c = await pool.connect();
      try {
        await c.query('BEGIN');
        const ins = await c.query('INSERT INTO ranked_matches (id, winner, loser, w_score, l_score, w_delta, l_delta, ts) VALUES ($1,$2,$3,$4,$5,$6,$7,$8) ON CONFLICT (id) DO NOTHING', [rec.id, rec.w, rec.l, rec.sw, rec.sl, rec.dw, rec.dl, rec.ts]);
        if (ins.rowCount === 0) { await c.query('ROLLBACK'); return null; }
        const out = {};
        for (const [u, d, k] of [[rec.w, rec.dw, 'w'], [rec.l, rec.dl, 'l']].sort((a, b) => a[0] < b[0] ? -1 : 1)) { // cập nhật theo thứ tự tên để không bị khóa chéo
          const r = await c.query('UPDATE accounts SET rating = GREATEST(0, rating + $2) WHERE username = $1 RETURNING rating', [u, d]);
          if (!r.rows[0]) throw new Error('Thiếu tài khoản');
          out[k] = r.rows[0].rating;
        }
        await c.query('COMMIT');
        return out;
      } catch (e) { try { await c.query('ROLLBACK'); } catch {} throw e; }
      finally { c.release(); }
    }
  };
}
const store = process.env.DATABASE_URL ? pgStore(process.env.DATABASE_URL) : fileStore();
// Chuẩn bị nơi lưu (tạo bảng nếu chưa có). Neon có thể cần vài giây để thức dậy nên thử tối đa 3 lần; vẫn lỗi thì dừng hẳn để báo rõ trong log.
const storeReady = (async () => {
  for (let i = 1; ; i++) {
    try { return await store.init(); }
    catch (e) {
      console.error('Không kết nối được nơi lưu tài khoản (lần ' + i + '/3): ' + e.message);
      if (i >= 3) { console.error('Dừng server. Hãy kiểm tra biến DATABASE_URL.'); process.exit(1); }
      await new Promise(r => setTimeout(r, 3000));
    }
  }
})();
// scrypt (có sẵn trong Node, chạy ở luồng riêng nên không làm đứng vòng lặp game)
const hashPw = (pw, salt) => new Promise((ok, no) => crypto.scrypt(pw, salt, 64, (e, k) => e ? no(e) : ok(k)));
const DUMMY_SALT = crypto.randomBytes(16); // tài khoản không tồn tại vẫn tốn thời gian băm như thật, để không dò được tên nào có tài khoản
// Luật tên đăng nhập / mật khẩu (server là nơi quyết định; client chỉ kiểm tra trước cho tiện). Trả về chuỗi lỗi, hoặc '' nếu hợp lệ.
function userErr(u) {
  if (typeof u !== 'string' || u.length < USER_MIN) return 'Tên đăng nhập tối thiểu ' + USER_MIN + ' ký tự.';
  if (u.length > USER_MAX) return 'Tên đăng nhập tối đa ' + USER_MAX + ' ký tự.';
  if (!/^[A-Za-z0-9_]+$/.test(u)) return 'Tên đăng nhập chỉ gồm chữ A-Z, a-z, số 0-9 và dấu _ (không dấu, không khoảng trắng, không ký tự đặc biệt).';
  if (!/[A-Z]/.test(u)) return 'Tên đăng nhập phải có ít nhất 1 chữ hoa.';
  if (!/[0-9]/.test(u)) return 'Tên đăng nhập phải có cả chữ lẫn số.';
  return '';
}
function passErr(p) {
  if (typeof p !== 'string' || p.length < PASS_MIN) return 'Mật khẩu tối thiểu ' + PASS_MIN + ' ký tự.';
  if (p.length > PASS_MAX) return 'Mật khẩu tối đa ' + PASS_MAX + ' ký tự.';
  if (!/[A-Z]/.test(p) || !/[a-z]/.test(p) || !/[0-9]/.test(p)) return 'Mật khẩu phải có chữ hoa, chữ thường và số.';
  return '';
}
// Bộ đếm theo khóa: key -> danh sách thời điểm
const hits = new Map();
function hitCount(key, win) {
  const now = Date.now(), a = (hits.get(key) || []).filter(t => now - t < win);
  if (a.length) hits.set(key, a); else hits.delete(key);
  return a.length;
}
const addHit = key => { const a = hits.get(key); if (a) a.push(Date.now()); else hits.set(key, [Date.now()]); };
setInterval(() => { for (const k of [...hits.keys()]) hitCount(k, 60 * 60 * 1000); }, 5 * 60 * 1000).unref(); // dọn bộ đếm cũ
// IP người dùng: Render đặt IP thật vào các header này (cf-connecting-ip do Cloudflare đặt nên không giả được); chạy local thì lấy IP kết nối
function clientIp(req) {
  const h = req.headers;
  return String(h['cf-connecting-ip'] || h['true-client-ip'] || String(h['x-forwarded-for'] || '').split(',')[0] || req.socket.remoteAddress || 'unknown').trim();
}
// Mỗi tài khoản chỉ có MỘT phiên: đăng nhập mới đẩy phiên cũ ra
const sessions = new Map(); // tên đăng nhập -> ws
const resumeTok = new Map(); // tên đăng nhập -> mã nối lại trận Ranked (chỉ có tác dụng khi người đó đang bị treo trong một trận Ranked)
async function startSession(ws, u) {
  if (ws.readyState !== 1) return;   // kết nối đã đóng trong lúc đang băm mật khẩu
  let pr = RATING_START;
  try { const v = await store.rating(u); if (v !== null) pr = v; } catch (e) { console.error('Không đọc được Power Rating:', e.message); }
  if (ws.readyState !== 1) return;
  const old = sessions.get(u);
  if (old && old !== ws) { old.user = null; leave(old, 'drop'); send(old, { t: 'kicked' }); } // phiên cũ bị đẩy ra: nếu đang đánh Ranked thì coi như mất kết nối (phiên mới nối lại được)
  ws.user = u; ws.pr = pr; sessions.set(u, ws);
  const rt = crypto.randomBytes(24).toString('hex'); resumeTok.set(u, rt);
  send(ws, { t: 'authok', u, pr, rt });
  rkAttach(ws, u);                   // đang bị treo giữa trận Ranked thì quay lại trận
}
// Nối lại trận Ranked sau khi rớt mạng mà không cần nhập lại mật khẩu: mã nối lại do server cấp lúc đăng nhập
function resumeMsg(ws, m) {
  const fail = () => send(ws, { t: 'resumefail' });
  if (ws.user) return;
  const u = typeof m.u === 'string' ? m.u : '', tok = typeof m.rt === 'string' ? m.rt : '';
  if (hitCount('t:' + ws.ip, TRY_WIN) >= TRY_IP_MAX) return fail();
  addHit('t:' + ws.ip);
  const p = rkUser.get(u), rt = resumeTok.get(u);
  if (!p || !p.off || !rt || tok.length !== rt.length || !crypto.timingSafeEqual(Buffer.from(tok), Buffer.from(rt))) return fail();
  startSession(ws, u).catch(e => { console.error('Lỗi nối lại:', e); fail(); });
}
async function authMsg(ws, m) {
  if (ws.authBusy) return;           // đang xử lý một yêu cầu trước đó của kết nối này
  ws.authBusy = true;
  const pw = m.t === 'chpw';
  const fail = text => send(ws, pw ? { t: 'pw', ok: false, m: text } : { t: 'autherr', m: text });
  try {
    await storeReady;
    const ip = ws.ip;
    if (hitCount('t:' + ip, TRY_WIN) >= TRY_IP_MAX) return fail(BUSY);
    addHit('t:' + ip);
    if (m.t === 'register') {
      if (ws.user) return fail('Bạn đã đăng nhập.');
      const u = m.u, p = m.p, e = userErr(u) || passErr(p);
      if (e) return fail(e);
      if (await store.get(u)) return fail('Tên đăng nhập đã tồn tại.');
      if (hitCount('r:' + ip, REG_WIN) >= REG_IP_MAX) return fail('Đăng ký quá nhiều lần từ mạng này. Hãy thử lại sau.');
      addHit('r:' + ip);
      const salt = crypto.randomBytes(16), key = await hashPw(p, salt);
      let made;   // tạo thật sự: nơi lưu tự bảo đảm không trùng tên (kể cả khi người khác vừa đăng ký trùng trong lúc băm)
      try { made = await store.create(u, { s: salt.toString('hex'), h: key.toString('hex'), c: Date.now() }); }
      catch (err) { console.error('Lỗi ghi tài khoản:', err); return fail('Không lưu được tài khoản. Hãy thử lại.'); }
      if (!made) return fail('Tên đăng nhập đã tồn tại.');
      await startSession(ws, u);
    } else if (m.t === 'login') {
      if (ws.user) return fail('Bạn đã đăng nhập.');
      const u = m.u, p = m.p;
      if (userErr(u) || typeof p !== 'string' || p.length > PASS_MAX) return fail(BAD_LOGIN);   // tên sai định dạng thì chắc chắn chưa có tài khoản
      if (hitCount('fu:' + u, FAIL_WIN) >= FAIL_USER_MAX || hitCount('fi:' + ip, FAIL_WIN) >= FAIL_IP_MAX) return fail(LOCKED);
      const rec = await store.get(u);
      const key = await hashPw(p, rec ? Buffer.from(rec.s, 'hex') : DUMMY_SALT);
      if (!rec || !crypto.timingSafeEqual(key, Buffer.from(rec.h, 'hex'))) { addHit('fu:' + u); addHit('fi:' + ip); return fail(BAD_LOGIN); }
      hits.delete('fu:' + u);
      await startSession(ws, u);
    } else if (pw) { // đổi mật khẩu: phải đang đăng nhập và nhập đúng mật khẩu hiện tại
      const u = ws.user;
      if (!u) return fail('Hãy đăng nhập trước.');
      const o = m.o, n = m.n, e = passErr(n);
      if (typeof o !== 'string') return fail('Hãy nhập mật khẩu hiện tại.');
      if (e) return fail(e);
      if (hitCount('fu:' + u, FAIL_WIN) >= FAIL_USER_MAX || hitCount('fi:' + ip, FAIL_WIN) >= FAIL_IP_MAX) return fail(LOCKED);
      const rec = await store.get(u);
      if (!rec) return fail('Tài khoản không tồn tại.');
      const okOld = o.length <= PASS_MAX && crypto.timingSafeEqual(await hashPw(o, Buffer.from(rec.s, 'hex')), Buffer.from(rec.h, 'hex'));
      if (!okOld) { addHit('fu:' + u); addHit('fi:' + ip); return fail('Mật khẩu hiện tại không đúng.'); }
      const salt = crypto.randomBytes(16), key = await hashPw(n, salt);
      try { await store.setPw(u, { s: salt.toString('hex'), h: key.toString('hex'), pc: Date.now() }); }
      catch (err) { console.error('Lỗi ghi tài khoản:', err); return fail('Không lưu được mật khẩu mới. Hãy thử lại.'); }
      hits.delete('fu:' + u);
      send(ws, { t: 'pw', ok: true, m: 'Đã đổi mật khẩu.' });
    }
  } catch (err) { console.error('Lỗi xác thực:', err); fail('Lỗi máy chủ. Hãy thử lại.'); }
  finally { ws.authBusy = false; }
}

// ---- HTTP ----
const html = fs.readFileSync(path.join(__dirname, 'index.html'));
// Bảng sprite Tĩnh Điện (PNG nền trong suốt): đặt file static_electricity.png cạnh server.js. Không có file thì client chỉ mất hình sprite (số tầng + hiệu ứng dự phòng vẫn chạy).
const SE_SHEET = path.join(__dirname, 'static_electricity.png');
const server = http.createServer((q, s) => {
  if (String(q.url || '').split('?')[0] === '/static_electricity.png') {
    return fs.readFile(SE_SHEET, (e, d) => {
      if (e) { s.writeHead(404); return s.end(); }
      s.writeHead(200, { 'Content-Type': 'image/png', 'Cache-Control': 'public, max-age=3600' }); s.end(d);
    });
  }
  s.writeHead(200, { 'Content-Type': 'text/html; charset=utf-8' });
  s.end(html);
});
const wss = new WebSocketServer({ server, maxPayload: 16 * 1024 }); // gói tin game rất nhỏ; giới hạn 16 KB để không bị gửi gói khổng lồ
const PORT = process.env.PORT || 3000;
server.listen(PORT, () => console.log('Chạy tại http://localhost:' + PORT));

// ---- Phòng ----
const rooms = new Map();
// Hồ sơ người chơi: tên = tên đăng nhập của tài khoản (server tự lấy, không tin client); kiểu nhân vật do client gửi, phải là số nguyên hợp lệ
const profile = (m, ws) => ({ name: ws.user, ch: Number.isInteger(m.ch) && m.ch >= 0 && m.ch < CHAR_COUNT ? m.ch : 0 });
const roster = room => room.players.map(q => ({ n: q.name, c: q.ch }));
const send = (ws, o) => { if (ws.readyState === 1) ws.send(JSON.stringify(o)); };

function mkRoom(pub, ranked) {
  let c;
  do { c = String(1000 + Math.floor(Math.random() * 9000)); } while (rooms.has(c));
  const r = { code: c, pub, host: '', players: [], proj: [], htEnd: [], ttEnd: [], tvEnd: [], hlEnd: [], lotus: [], orbs: [], orbEnd: [], lcFx: [], seFx: [], seeds: [], fsEnd: [], cboom: [], trails: [], pdFx: [], thFx: [], traps: [], blasts: [], walls: [], wallEnd: [], wallHit: [], domes: [], domeEnd: [], zones: [], fx: [], ev: [], acc: 0, steps: 0, simT: 0, nextId: 1, chest: CHEST };
  // rk: trạng thái trận Ranked. phase: wait (chờ đủ 2 người) -> ready (kiểm tra sẵn sàng) -> safe (khu an toàn 60s) -> round <-> between (nghỉ giữa vòng) -> over
  if (!ranked) r.sc = [0, 0]; // Phòng thường: tỉ số [người 0, người 1] (mỗi lần hạ gục +1; vượt 99 thì về 0-0). Ranked có bảng điểm vòng riêng (rk).
  if (ranked) r.rk = { phase: 'wait', score: [0, 0], round: 0, left: 0, w: -1, grace: [RK_GRACE_MS, RK_GRACE_MS], users: [], id: '', clear: false };
  rooms.set(c, r);
  return r;
}
function spawn(p) {
  const s = p.home || SPAWN[p.i];
  p.x = s.x; p.y = s.y; p.hp = MAXHP; p.se = 0; p.frozen = 0; p.iceFz = 0; p.dead = 0; p.dash = null; p.tp = null; p.mx = p.my = 0; p.next = null; p.fx = []; p.swords = []; p.kk = null; p.kb = null; p.ttAim = false; p.tv = null; p.pd = null; p.pdc = null; p.th = null; p.thc = null; p.ct = null; p.burn = null; p.ptAt = [0, 0]; p.bwAcc = 0; p.lm = null; // lm: hướng đi gần nhất {x, y} (null = chưa đi lần nào từ lúc hồi sinh): Càn Khôn Phản Chấn lấy hướng này
}
function join(ws, room, prof) {
  const i = room.players.length;
  const p = { ws, i, x: 0, y: 0, hp: MAXHP, dx: i ? -1 : 1, dy: 0, mx: 0, my: 0,
              frozen: 0, dead: 0, sk: [...DEFAULT_SK], cdAt: {}, atkAt: 0,
              next: null, ack: 0, age: 0, inAt: Date.now(),  // dx, dy = hướng ngắm
              name: prof.name, ch: prof.ch, dash: null, dashAt: 0, dashId: 0, swords: [], pr: ws.pr, ready: false, off: false, offAt: 0, room };
  spawn(p);
  room.players.push(p);
  ws.room = room; ws.p = p;
  if (!room.host) room.host = p.name;
  if (room.rk) { room.rk.phase = room.players.length === 2 ? 'ready' : 'wait'; room.players.forEach(q => { q.ready = false; }); return rkRoomMsg(room); } // Ranked: phải qua Kiểm tra sẵn sàng
  if (room.players.length === 2) {
    room.players.forEach(q => send(q.ws, { t: 'init', me: q.i, code: room.code, pl: roster(room) }));
  } else send(ws, { t: 'wait', code: room.code });
}
// Phòng tập: 1 người chơi + 1 hình nộm. Hình nộm nằm ở ô người chơi thứ 2 để dùng lại toàn bộ hệ thống chiến đấu.
function joinPve(ws, prof, lay) { // lay (tùy chọn) = bố cục sảnh: lưới vật cản, chỗ sinh, hình nộm, rương riêng; không có = phòng tập như cũ
  const room = mkRoom(false);
  room.chest = lay ? lay.chest : PVE_CHEST; room.sc = null; // Phòng tập: không tính điểm
  if (lay) { room.grid = lay.grid; room.leash = lay.leash; }
  const mk = (i, sock, home, pr) => ({ ws: sock, i, home, x: 0, y: 0, hp: MAXHP, dx: i ? -1 : 1, dy: 0, mx: 0, my: 0,
    frozen: 0, dead: 0, sk: [...DEFAULT_SK], cdAt: {}, atkAt: 0, next: null, ack: 0, age: 0, inAt: Date.now(),
    name: pr.name, ch: pr.ch, dash: null, dashAt: 0, dashId: 0, swords: [] });
  const p = mk(0, ws, lay ? lay.spawn : PVE_SPAWN, prof);
  const dummy = mk(1, { readyState: 0 }, lay ? lay.dummy : PVE_DUMMY, { name: '', ch: 0 }); // không có kết nối: không gửi lệnh, không tấn công
  dummy.dummy = true;
  [p, dummy].forEach(spawn);
  room.players.push(p, dummy);
  ws.room = room; ws.p = p;
  send(ws, { t: 'init', me: 0, code: room.code, pve: true, chest: room.chest, pl: roster(room), ...(lay ? { lob: lay.msg } : {}) });
}
function leave(ws, mode) {   // mode 'drop' = mất kết nối (Ranked: được chờ nối lại), mặc định = chủ động thoát
  const r = ws.room;
  if (!r) return;
  if (r.rk) return rkLeave(ws, r, mode);
  ws.room = null; ws.p = null;
  rooms.delete(r.code);
  r.players.forEach(q => { if (q.ws !== ws) { q.ws.room = null; q.ws.p = null; send(q.ws, { t: 'left' }); } });
}

// ================= RANKED =================
const rkUser = new Map();   // tên tài khoản -> người chơi đang trong trận Ranked đã bắt đầu (để nối lại khi rớt mạng)
const rkLive = rk => rk.phase === 'safe' || rk.phase === 'round' || rk.phase === 'between';
function rkRoomMsg(room) {  // trạng thái phòng chờ Ranked (Waiting / Ready Check) gửi cho người trong phòng
  const rk = room.rk, pl = room.players.map(p => ({ n: p.name, c: p.ch, r: p.ready ? 1 : 0, pr: p.pr }));
  room.players.forEach(q => send(q.ws, { t: 'rroom', code: room.code, host: room.host, st: rk.phase, pl, me: q.i }));
}
function rkInit(room, q) { send(q.ws, { t: 'init', me: q.i, code: room.code, pl: roster(room), rk: 1 }); }
function rkReady(ws, on) {
  const r = ws.room, p = ws.p;
  if (!r || !r.rk || r.rk.phase !== 'ready' || !p) return;
  p.ready = !!on;
  if (r.players.length === 2 && r.players.every(q => q.ready)) rkBegin(r); else rkRoomMsg(r);
}
// Đưa cả hai về điểm xuất phát: đầy máu, hết hiệu ứng, hồi chiêu về 0, xóa mọi đạn / vùng / hiệu ứng còn sót. Giữ nguyên kỹ năng đã chọn (p.sk, p.mv).
function rkReset(room) {
  room.players.forEach(p => { spawn(p); p.cdAt = {}; p.dashAt = 0; p.atkAt = 0; p.dx = p.i ? -1 : 1; p.dy = 0; p.tj = (p.tj | 0) + 1; p.inAt = Date.now(); });
  room.proj = []; room.zones = []; room.fx = []; room.htEnd = []; room.ttEnd = []; room.tvEnd = []; room.hlEnd = []; room.lotus = []; room.orbs = []; room.orbEnd = []; room.lcFx = []; room.seFx = []; room.seeds = []; room.fsEnd = []; room.cboom = []; room.trails = []; room.pdFx = []; room.thFx = []; room.traps = []; room.blasts = []; room.walls = []; room.wallEnd = []; room.wallHit = []; room.domes = []; room.domeEnd = []; room.ev = [];
}
function rkBegin(room) {    // cả hai đã sẵn sàng: bắt đầu Khu an toàn (chỉ một lần cho cả trận)
  const rk = room.rk;
  rk.phase = 'safe'; rk.left = RK_SAFE_STEPS; rk.score = [0, 0]; rk.round = 0; rk.w = -1; rk.clear = false;
  rk.grace = [RK_GRACE_MS, RK_GRACE_MS]; rk.id = crypto.randomBytes(12).toString('hex'); rk.users = room.players.map(p => p.name);
  room.players.forEach(p => { p.ready = false; p.off = false; p.room = room; rkUser.set(p.name, p); });
  rkReset(room); room.acc = 0;
  room.players.forEach(q => rkInit(room, q));
}
function rkRound(room) {    // hết Khu an toàn hoặc hết giờ nghỉ: bắt đầu vòng mới (không bao giờ có Khu an toàn lần hai)
  const rk = room.rk;
  rkReset(room);
  rk.round = rk.score[0] + rk.score[1] + 1; rk.phase = 'round'; rk.left = 0; rk.w = -1;
}
function rkStep(room) {     // mỗi bước mô phỏng; đếm theo bước nên tạm dừng khi có người mất kết nối
  const rk = room.rk;
  if ((rk.phase === 'safe' || rk.phase === 'between') && --rk.left <= 0) rkRound(room);
}
// Có người bị hạ gục (chỉ gọi từ dmg khi đang trong vòng): người còn lại thắng vòng. Trận 1v1 nên người ghi kill chính là người còn lại.
function rkKill(room, victim) {
  const rk = room.rk, w = 1 - victim.i;
  rk.score[w]++; rk.w = w;
  rk.clear = true;            // xóa đạn / vùng ở cuối bước này (đang chạy giữa vòng lặp đạn nên không gán lại ngay được)
  if (rk.score[w] >= RK_WINS) return rkFinish(room, w, 'ko');
  rk.phase = 'between'; rk.left = RK_BREAK_STEPS;
}
function rkLeave(ws, r, mode) {
  const p = ws.p, rk = r.rk;
  ws.room = null; ws.p = null;
  if (!p || rk.phase === 'over') return;
  if (rk.phase === 'wait' || rk.phase === 'ready') {   // trận chưa bắt đầu: rời phòng không mất điểm, người còn lại ở lại chờ tiếp
    r.players = r.players.filter(q => q !== p);
    if (!r.players.length) { rooms.delete(r.code); return; }
    const q = r.players[0]; q.i = 0; q.ready = false; q.dx = 1; q.dy = 0; spawn(q);
    r.host = q.name; rk.phase = 'wait';
    return rkRoomMsg(r);
  }
  if (mode === 'drop') { p.off = true; p.offAt = Date.now(); return; }   // rớt mạng: trận tạm dừng, chờ nối lại
  rkFinish(r, 1 - p.i, 'forfeit');                                        // chủ động thoát giữa trận = thua
}
function rkAttach(ws, u) {  // người chơi đăng nhập lại / nối lại: trả về đúng chỗ trong trận
  const p = rkUser.get(u);
  if (!p || !p.off || !p.room || p.room.rk.phase === 'over') return false;
  const r = p.room, now = Date.now();
  r.rk.grace[p.i] = Math.max(0, r.rk.grace[p.i] - (now - p.offAt));
  p.off = false; p.ws = ws; ws.room = r; ws.p = p; r.acc = 0;
  r.players.forEach(q => { q.inAt = now; });
  rkInit(r, p);
  return true;
}
// Phòng đang tạm dừng vì có người mất kết nối: hết quỹ thời gian thì người đó thua (ai mất kết nối trước thì hết hạn trước)
function rkPause(r, off) {
  const rk = r.rk, now = Date.now();
  r.acc = 0;
  let loser = -1, best = Infinity;
  for (const p of off) { const exp = p.offAt + rk.grace[p.i]; if (exp <= now && exp < best) { best = exp; loser = p.i; } }
  if (loser >= 0) return rkFinish(r, 1 - loser, 'forfeit');
  if (now - (r.pauseAt || 0) >= 500) {
    r.pauseAt = now;
    const dc = [0, 0]; off.forEach(p => { dc[p.i] = Math.max(1, p.offAt + rk.grace[p.i] - now); });
    r.players.forEach(q => send(q.ws, { t: 'rkp', dc }));
  }
}
// Kết thúc trận (chỉ chạy được MỘT lần nhờ phase 'over'). Thắng do bỏ trận: người thắng được tính đủ 2 vòng, người thua giữ số vòng đã thắng.
function rkFinish(room, win, why) {
  const rk = room.rk;
  if (rk.phase === 'over') return;
  rk.phase = 'over';
  const lose = 1 - win, sc = rk.score.slice();
  if (why === 'forfeit') sc[win] = RK_WINS;
  const d = sc[lose] === 0 ? 2 : 1;
  rkSettle(room, { id: rk.id, w: rk.users[win], l: rk.users[lose], dw: d, dl: -d, sw: sc[win], sl: sc[lose], ts: Date.now() }, win, why);
}
const pendingRec = [];   // kết quả chưa ghi được (lỗi cơ sở dữ liệu): thử lại định kỳ; mã trận bảo đảm không tính trùng
async function recordRetry(rec) {
  await storeReady;
  for (let i = 0; ; i++) {
    try { return await store.record(rec); }
    catch (e) { if (i >= 2) throw e; await new Promise(ok => setTimeout(ok, 500 * (i + 1))); }
  }
}
function applyPr(rec, res) {
  [[rec.w, res.w], [rec.l, res.l]].forEach(([u, v]) => { const s = sessions.get(u); if (s) s.pr = v; });
  lbTouch();
}
async function rkSettle(room, rec, win, why) {
  let res = null;
  try { res = await recordRetry(rec); }
  catch (e) { console.error('Không ghi được kết quả trận Ranked ' + rec.id + ':', e.message); pendingRec.push(rec); }
  if (res) applyPr(rec, res);
  room.players.forEach(q => {
    const mine = q.i === win;
    send(q.ws, { t: 'rend', win: mine, sc: [mine ? rec.sw : rec.sl, mine ? rec.sl : rec.sw], d: mine ? rec.dw : rec.dl, pr: res ? (mine ? res.w : res.l) : null, why });
    if (q.ws.room === room) { q.ws.room = null; q.ws.p = null; }
    if (rkUser.get(q.name) === q) rkUser.delete(q.name);
    if (!sessions.has(q.name)) resumeTok.delete(q.name);
  });
  rooms.delete(room.code);
}
setInterval(async () => {
  for (const rec of pendingRec.slice()) {
    try { const res = await store.record(rec); pendingRec.splice(pendingRec.indexOf(rec), 1); if (res) applyPr(rec, res); }
    catch (e) { console.error('Thử lại ghi kết quả ' + rec.id + ' vẫn lỗi:', e.message); }
  }
}, 15000).unref();

// ---- Danh sách phòng ----
const watchers = new Set();   // kết nối đang mở màn hình Danh sách phòng
const roomState = r => r.rk ? ({ wait: 'w', ready: 'c', safe: 'p', round: 'm', between: 'm', over: 'm' })[r.rk.phase] : (r.players.length < 2 ? 'w' : 'm');
function roomList() {   // [mã, chủ phòng, số người, chế độ (n / r), trạng thái (w chờ, c kiểm tra sẵn sàng, p chuẩn bị, m đang đấu)]
  const out = [];
  for (const r of rooms.values()) if (r.pub && r.players.length) out.push([r.code, r.host, r.players.length, r.rk ? 'r' : 'n', roomState(r)]);
  out.sort((a, b) => (a[4] === 'w' ? 0 : 1) - (b[4] === 'w' ? 0 : 1) || a[0].localeCompare(b[0]));
  return out.slice(0, 100);
}
let lastRooms = '';
setInterval(() => {
  if (!watchers.size) return;
  const j = JSON.stringify({ t: 'rooms', l: roomList() });
  if (j === lastRooms) return;
  lastRooms = j; watchers.forEach(w => { if (w.readyState === 1) w.send(j); });
}, 1000).unref();

// ---- Bảng xếp hạng toàn cầu ----
let lbCache = null, lbDirty = false;
const lbWatch = new Set();
const lbTouch = () => { lbCache = null; lbDirty = true; };
async function lbTop() {
  if (lbCache && Date.now() - lbCache.t < 5000) return lbCache.top;
  const rows = await store.top(LB_TOP);
  let rank = 0, prev = null;
  const top = rows.map(([n, r], i) => { if (r !== prev) { rank = i + 1; prev = r; } return [rank, n, r]; }); // cùng điểm = cùng hạng
  lbCache = { t: Date.now(), top };
  return top;
}
async function lbSend(ws) {
  if (!ws.user || ws.readyState !== 1) return;
  try {
    await storeReady;
    const top = await lbTop(), pr = await store.rating(ws.user), rk = await store.rank(ws.user);
    if (pr !== null) ws.pr = pr;
    send(ws, { t: 'lb', top, me: { n: ws.user, pr: pr === null ? RATING_START : pr, rk } });
  } catch (e) { console.error('Lỗi bảng xếp hạng:', e.message); send(ws, { t: 'lb', err: 'Không tải được bảng xếp hạng.' }); }
}
setInterval(() => { if (lbDirty) { lbDirty = false; lbWatch.forEach(lbSend); } }, 3000).unref();

// ---- Chiến đấu ----
// Hiệu ứng trạng thái: áp dụng / gỡ / chạy nhịp / hệ số sát thương
function applyFx(room, p, id, o) {
  const d = FX[id]; if (!d || p.dead) return;
  const now = Date.now(), dur = (o && o.dur) || d.dur;
  p.fx = p.fx.filter(e => e.id !== id);           // cùng loại: thay bằng bản mới, không cộng dồn
  p.fx.push({ id, start: now, end: now + dur, dur, next: d.every ? now + d.every : 0, data: d.init ? d.init() : {} });
}
const removeFx = (p, id) => { p.fx = p.fx.filter(e => e.id !== id); };
function tickFx(room, p, now) {
  if (!p.fx.length) return;
  p.fx = p.fx.filter(e => {
    const d = FX[e.id];
    // nhịp cuối rơi đúng lúc hết hạn vẫn được chạy trước khi gỡ
    if (d && d.tick) while (!e.done && e.next <= now && e.next <= e.end) { e.next += d.every; if (d.tick(room, p, e) === false) e.done = true; }
    return !e.done && now < e.end;
  });
}
const stunLeft = (p, now) => { const e = p.fx.find(e => e.id === 'stun'); return e ? Math.max(0, e.end - now) : 0; };
// Khí Thuẫn chặn đòn: gỡ khiên NGAY (đòn thứ hai trong cùng bước mô phỏng không còn khiên để dùng) rồi cho nổ đúng một lần. Trả về true = đòn bị chặn hoàn toàn.
function ktAbsorb(room, p) {
  const now = Date.now();
  if (p.dead || !p.fx.some(e => e.id === 'khi_thuan' && now < e.end)) return false;
  removeFx(p, 'khi_thuan');
  ktBlast(room, p);
  return true;
}
function ktBlast(room, p) {
  const hit = [];
  for (const q of room.players) {
    if (q === p || q.dead) continue;
    let dx = q.x - p.x, dy = q.y - p.y, d = Math.hypot(dx, dy);
    if (d > KT_R + R || !bwSame(room, p.x, p.y, q)) continue;
    if (d < 1) { dx = p.dx; dy = p.dy; d = Math.hypot(dx, dy) || 1; } // trùng tâm: đẩy theo hướng ngắm của người có khiên
    q.kb = { dx: dx / d, dy: dy / d, n: 0 };
    q.dash = null; q.tp = null;          // ngắt lướt / dịch chuyển đang dở
    applyFx(room, q, 'stun');
    hit.push(q.i);
  }
  room.blasts.push({ id: room.nextId++, o: p.i, x: p.x, y: p.y, t: room.simT, hit });
}
// Một bước bị đẩy: quãng đường giảm dần đều, tổng đúng KT_KB (trừ khi bị tường chặn)
function kbStep(q) {
  const D = q.kb.d || KT_KB, N = q.kb.s || KT_KB_STEPS; // mỗi lần đẩy có thể tự khai báo quãng đường (d) và số bước (s); không khai báo thì dùng thông số Khí Thuẫn
  const w = D * (N - q.kb.n) / (N * (N + 1) / 2);
  const m = obMove(q.x, q.y, Math.max(R, Math.min(W - R, q.x + q.kb.dx * w)), Math.max(R, Math.min(H - R, q.y + q.kb.dy * w))); q.x = m[0]; q.y = m[1]; // vật cản chặn lùi
  if (++q.kb.n >= N) q.kb = null;
}
function speedMul(p, now) {                       // hệ số tốc độ di chuyển hiện tại (nhân mọi mods.speed còn hiệu lực; không giới hạn trần)
  let m = 1;
  for (const e of p.fx) { const d = FX[e.id]; if (d && d.mods && d.mods.speed && now < e.end) m *= d.mods.speed; }
  return m;
}
function outMul(p, now) {                         // hệ số sát thương gây ra của người chơi tại thời điểm now
  let m = 1;
  for (const e of p.fx) { const d = FX[e.id]; if (d && d.mods && d.mods.dmgOut && now < e.end) m *= d.mods.dmgOut; }
  return m;
}
function heal(room, p, v, k) {                    // hồi tối đa v, không vượt MAXHP; trả về số HP thật sự hồi
  const h = Math.max(0, Math.min(v, MAXHP - p.hp));
  if (h > 0) { p.hp += h; room.ev.push({ x: p.x, y: p.y - R, v: h, c: 'h', k }); }
  return h;
}
// src: người gây sát thương (để áp hệ số buff/debuff). ev.v = sát thương thật, ev.b = sát thương gốc (chỉ gửi khi khác nhau; client dùng b để chọn hiệu ứng trúng đòn)
function scoreKill(room, w) { if (++room.sc[w] > 99) room.sc = [0, 0]; } // quá 99 thì reset 0-0
// Trả về: false = đòn không có hiệu lực (Ranked ngoài vòng đấu), 'blocked' = bị Khí Thuẫn chặn, true = đã trúng.
function dmg(room, p, v, k, src, fe) {   // k: loại đòn, để client chọn đúng hiệu ứng; fe: sự kiện sát thương Hỏa (thBegin) hoặc undefined
  if (room.rk && room.rk.phase !== 'round') return false;   // Ranked: chỉ gây sát thương trong vòng đấu (không phải Khu an toàn / giờ nghỉ / đã xong trận)
  if (ktAbsorb(room, p)) return 'blocked';      // Khí Thuẫn: không mất máu, không hiện số
  const base = v, was = p.hp;
  if (src) v = Math.round(v * outMul(src, Date.now()) * (fe ? fe.mul : 1) * (room.dmgScale || 1)); // dmgScale: hệ số của đạn đang bay (đạn bị Càn Khôn Phản Chấn phản = CK_DMG_MUL), đặt trong step() quanh hàm bay của từng đạn
  const real = !p.dummy || p.active;
  if (real) p.hp = Math.max(0, p.hp - v); // hình nộm ở chế độ thường bất tử: chỉ hiện số sát thương
  if (fe) { fe.dealt += real ? was - p.hp : v; fe.hits++; if (!fe.first) fe.first = p; } // sự kiện Hỏa: cộng sát thương thật (không tính phần thừa khi hạ gục) + đánh dấu mục tiêu trúng đầu tiên
  const ev = { x: p.x, y: p.y - R, v, c: 'd', k };
  if (v !== base) ev.b = base;
  room.ev.push(ev);
  if (p.hp > 0 && (fe || FIRE_DMG_KINDS.has(k))) burnApply(p); // sát thương Hỏa trúng người: gây / làm mới cháy (sát thương của chính cháy thì không: k = 'burn')
  if (p.hp === 0 && was > 0 && room.sc && !p.dummy) scoreKill(room, 1 - p.i); // phòng thường: hạ gục = +1 cho đối thủ
  if (p.hp === 0 && p.dummy) { setDummy(p, false); return true; } // hình nộm Active hết máu: về chế độ thường ngay, không có thời gian chết
  if (p.hp === 0) { p.dead = Date.now() + (room.rk ? RK_BREAK_STEPS * STEP : RESPAWN); p.se = 0; p.frozen = 0; p.iceFz = 0; p.mx = p.my = 0; p.dash = null; p.tp = null; p.fx = []; p.swords = []; p.kk = null; p.kb = null; p.ttAim = false; p.tv = null; p.pd = null; p.pdc = null; p.th = null; p.thc = null; p.burn = null; if (p.ct) ctStop(room, p); bwDrop(room, p); if (room.rk) rkKill(room, p); }
  return true;
}
// ================= TĨNH ĐIỆN (Static Electricity) — cơ chế trạng thái dùng chung của nhánh Lôi =================
// p.se = số tầng trên MỖI người (server là nguồn duy nhất; client chỉ nhận p.se trong snapshot và sự kiện room.seFx để vẽ).
// Cấu hình kỹ năng (thêm kỹ năng Lôi mới chỉ cần thêm một dòng vào SE_SKILLS, không đụng cơ chế):
//   { apply: true }                   -> chỉ cộng tầng (mỗi lần gây sát thương trúng = +1 tầng)
//   { detonate: true }                -> chỉ kích nổ (gọi seDetonate ở đúng thời điểm kỹ năng muốn)
//   { apply: true, detonate: true }   -> cả hai
// Kích nổ tiêu HẾT tầng của từng mục tiêu: mỗi tầng = SE_DMG sát thương + SE_STUN_MS choáng (gộp thành MỘT lần dmg() và MỘT lần choáng, thay choáng đang có).
// Chỉ cộng tầng khi dmg() trả về true (trúng thật; Khí Thuẫn chặn / ngoài vòng Ranked thì không cộng). Kích nổ bị chặn thì giữ nguyên tầng. Tầng reset khi chết / vào vòng mới.
const SE_DMG = 2, SE_STUN_MS = 100, SE_LINGER = 1500;
const SE_SKILLS = {
  thunder: { apply: true },                    // Lôi Trạch
  loicau:  { apply: true, detonate: true }     // Lôi Cầu
};
function seApply(room, q, src, sid) {
  const c = SE_SKILLS[sid];
  if (!c || !c.apply || !q || q.dead || q === src) return false;
  q.se = (q.se | 0) + 1;
  room.seFx.push({ id: room.nextId++, k: 0, i: q.i, n: q.se, t: room.simT });
  return true;
}
function seDetonate(room, q, src, sid) {
  const c = SE_SKILLS[sid], n = q ? (q.se | 0) : 0;
  if (!c || !c.detonate || n <= 0 || q.dead || q === src) return false;
  q.se = 0;                                                  // tiêu tầng TRƯỚC khi gây sát thương: không thể kích nổ hai lần trên cùng tầng
  const r = dmg(room, q, SE_DMG * n, 'se', src);
  if (r !== true) { q.se = n; return false; }                // bị chặn / không có hiệu lực: tầng còn nguyên
  if (!q.dead) applyFx(room, q, 'stun', { dur: SE_STUN_MS * n }); // thay choáng đang có
  room.seFx.push({ id: room.nextId++, k: 1, i: q.i, n, t: room.simT });
  return true;
}
// Gây sát thương Lôi + cộng tầng nếu trúng thật (dùng cho mọi đòn Lôi một-lần).
function seHit(room, q, v, k, src, sid) {
  const r = dmg(room, q, v, k, src);
  if (r === true) seApply(room, q, src, sid);
  return r;
}
function dSeg(px, py, x1, y1, x2, y2) {
  const vx = x2 - x1, vy = y2 - y1, l2 = vx * vx + vy * vy;
  let t = l2 ? ((px - x1) * vx + (py - y1) * vy) / l2 : 0;
  t = Math.max(0, Math.min(1, t));
  return Math.hypot(px - (x1 + t * vx), py - (y1 + t * vy));
}
// ================= Nguyên Thủy Khí Tường =================
// Sát thương THẬT mà một đòn gây ra (cùng công thức với dmg(): hệ số Khí Lực...; kỹ năng Hỏa nhân thêm hệ số Thái Hư hiện có). Không tạo sự kiện Thái Hư: đòn bị chặn không tính là trúng người.
function bwAmt(room, src, base, sid) {
  let m = outMul(src, Date.now()) * (room.dmgScale || 1);
  const t = src.th;
  if (t && !src.dead && sid && FIRE_SKILLS.has(sid)) m *= 1 + (t.left > 0 ? TH_DMG_BONUS : 0) + (t.sl > 0 ? t.n : 0) * TH_STACK_BONUS;
  return Math.round(base * m);
}
// "Phía" của một điểm = các tường mà điểm đó nằm trong (ngoài mọi tường = rỗng). Hai điểm cùng phía thì mới tác động được lên nhau.
const bwKey = (room, x, y) => { let k = ''; for (const b of room.walls) if (Math.hypot(x - b.x, y - b.y) < BW_R) k += b.id + ','; return k; };
const bwSame = (room, ox, oy, q) => !room.walls.length || bwKey(room, ox, oy) === bwKey(room, q.x, q.y);
function bwFlush(room, b, o) { if (b.hv > 0) { room.ev.push({ x: o.x, y: o.y - R, v: b.hv, c: 'h', k: 'bw' }); b.hv = 0; } }
// Gỡ tường (đúng MỘT lần: lần sau không còn trong danh sách). why: 'exp' hết giờ / chủ chết / hết vòng, 'brk' bị đánh vỡ.
function bwEnd(room, b, why) {
  const i = room.walls.indexOf(b); if (i < 0) return;
  room.walls.splice(i, 1);
  const o = room.players[b.o]; if (o) { bwFlush(room, b, o); o.bwAcc = 0; }
  room.wallEnd.push({ id: b.id, o: b.o, x: b.x, y: b.y, t0: b.t0, t: room.simT, why });
}
const bwDrop = (room, p) => { for (const b of room.walls.slice()) if (b.o === p.i) bwEnd(room, b, 'exp'); };
function bwCast(room, p) {
  bwDrop(room, p);
  room.walls.push({ id: room.nextId++, o: p.i, x: p.x, y: p.y, hp: BW_HP, left: BW_STEPS, t0: room.simT, hv: 0, evT: BW_EV_STEPS, tk: {} });
}
// Trừ độ bền bằng đòn (v = sát thương thật) của src tại điểm (ix, iy). Đòn của chủ tường không trừ; tường đã vỡ thì không nhận thêm (không thể vỡ hai lần / trừ trùng).
function bwHurt(room, b, v, src, ix, iy) {
  if (!src || src.i === b.o || !(v > 0) || room.walls.indexOf(b) < 0) return;
  b.hp = Math.max(0, b.hp - v);
  room.wallHit.push({ id: room.nextId++, w: b.id, a: Math.atan2(iy - b.y, ix - b.x), t: room.simT });
  if (b.hp <= 0) bwEnd(room, b, 'brk');
}
// Điểm ĐẦU TIÊN (tỉ lệ t trên đoạn) mà đoạn (x1,y1)->(x2,y2) của vật thuộc người o chạm mặt tường: vật của đối phương đang nằm trong tường bị chặn ngay (t = 0);
// vật của chủ tường chỉ bị chặn khi đi RA khỏi tường; vật từ ngoài thì bị chặn khi đi VÀO (kể cả chủ tường: tường cách ly cả hai chiều).
function bwSeg(room, o, x1, y1, x2, y2) {
  let best = null;
  const dx = x2 - x1, dy = y2 - y1, a = dx * dx + dy * dy;
  for (const b of room.walls) {
    const fx = x1 - b.x, fy = y1 - b.y, c = fx * fx + fy * fy - BW_R * BW_R;
    let t = -1;
    if (c < 0) {                                    // đầu đoạn nằm trong tường
      if (o !== b.o) t = 0;
      else if (a > 1e-9) { const bb = fx * dx + fy * dy, s = (-bb + Math.sqrt(Math.max(0, bb * bb - a * c))) / a; if (s <= 1) t = Math.max(0, s); }
    } else if (a > 1e-9) {                          // đầu đoạn ở ngoài: tìm điểm vào
      const bb = fx * dx + fy * dy, disc = bb * bb - a * c;
      if (disc >= 0) { const s = (-bb - Math.sqrt(disc)) / a; if (s >= 0 && s <= 1) t = s; }
    }
    if (t >= 0 && (!best || t < best.t)) best = { t, b };
  }
  return best;
}
// Cắt đường bay của đạn: (px,py) = đầu đạn bước trước, (sx,sy) = đầu đoạn quét, (nx,ny) = đầu đạn mới. Trả về điểm chặn + u (tỉ lệ trên đoạn px,py -> nx,ny, để tính thời điểm) hoặc null.
function bwCut(room, o, px, py, sx, sy, nx, ny) {
  if (!room.walls.length) return null;
  const w = bwSeg(room, o, sx, sy, nx, ny); if (!w) return null;
  const x = sx + (nx - sx) * w.t, y = sy + (ny - sy) * w.t, vx = nx - px, vy = ny - py, l2 = vx * vx + vy * vy;
  return { x, y, b: w.b, u: l2 ? Math.max(0, Math.min(1, ((x - px) * vx + (y - py) * vy) / l2)) : 0 };
}
// Vùng / vụ nổ (tâm cx,cy bán kính r, xuất phát từ (ox,oy)) của src chạm vào tường của đối phương mà điểm xuất phát nằm NGOÀI: tường bị chặn, trừ độ bền ĐÚNG MỘT lần cho mỗi tường.
function bwAoe(room, src, ox, oy, cx, cy, r, base, sid) {
  if (!room.walls.length || !src || !(base > 0)) return;
  for (const b of room.walls.slice()) {
    if (b.o === src.i || Math.hypot(ox - b.x, oy - b.y) < BW_R) continue;
    if (Math.hypot(cx - b.x, cy - b.y) > r + BW_R) continue;
    bwHurt(room, b, bwAmt(room, src, base, sid), src, cx, cy);
  }
}
// Vật vừa được phóng ra: đoạn từ người bắn tới chỗ sinh vật mà cắt mặt tường thì vật bị chặn ngay lúc sinh (không sinh ra). true = đã bị chặn.
function bwLaunch(room, p, x, y, base, sid) {
  if (!room.walls.length) return false;
  const w = bwSeg(room, p.i, p.x, p.y, x, y); if (!w) return false;
  bwHurt(room, w.b, bwAmt(room, p, base, sid), p, p.x + (x - p.x) * w.t, p.y + (y - p.y) * w.t);
  return true;
}
// Va chạm của đối phương với tường: không được chồng thân người (bán kính R) lên vòng tường. Dùng vị trí cuối bước trước (bx, by) để biết hướng tới: đi / lướt chạm tường thì trượt dọc mặt tường;
// nhảy sang bên kia (dịch chuyển, lướt nhanh) thì dừng tại điểm vào; đang đứng trong lúc tường mọc thì bị đẩy ra theo bán kính.
function bwPush(room, q, b) {
  const rr = BW_R + R;
  let dx = q.x - b.x, dy = q.y - b.y, d = Math.hypot(dx, dy);
  const ox = q.bx === undefined ? q.x : q.bx, oy = q.by === undefined ? q.y : q.by, od = Math.hypot(ox - b.x, oy - b.y);
  let nx, ny;
  if (od >= rr - 1e-6) {                                           // bước trước đang ở ngoài
    const t = hlHitT(ox, oy, q.x, q.y, b.x, b.y, rr);
    if (t >= 0 && (d >= rr || dx * (ox - b.x) + dy * (oy - b.y) <= 0)) { nx = ox + (q.x - ox) * t; ny = oy + (q.y - oy) * t; } // nhảy xuyên / sang phía bên kia (dịch chuyển, lướt nhanh): dừng tại điểm vào
  }
  if (nx === undefined && d >= rr) return;
  if (nx === undefined) {
    if (d < 1e-6) { dx = ox - b.x; dy = oy - b.y; d = Math.hypot(dx, dy); if (d < 1e-6) { dx = q.i ? 1 : -1; dy = 0; d = 1; } }
    nx = b.x + dx / d * rr; ny = b.y + dy / d * rr;
  }
  nx = Math.max(R, Math.min(W - R, nx)); ny = Math.max(R, Math.min(H - R, ny));
  { const m = obMove(q.x, q.y, nx, ny); nx = m[0]; ny = m[1]; } // bị đẩy cũng không vào vật cản
  if (Math.hypot(nx - q.x, ny - q.y) > 24) q.tj = (q.tj | 0) + 1;   // bị đẩy xa (tường mọc đè lên người): client nhảy thẳng, không trượt
  q.x = nx; q.y = ny;
}
// Mỗi bước (sau khi mọi người đã di chuyển, trước đạn): hết giờ / chủ chết / hết vòng thì gỡ; đẩy đối phương ra khỏi tường; hồi máu cho chủ.
function bwStep(room) {
  if (!room.walls.length) return;
  const live = !(room.rk && room.rk.phase !== 'round');
  for (const b of room.walls.slice()) {
    const o = room.players[b.o];
    if (!o || o.dead || !live) { bwEnd(room, b, 'exp'); continue; }
    for (const q of room.players) if (q.i !== b.o && !q.dead) bwPush(room, q, b);
    if (--b.left <= 0) { bwEnd(room, b, 'exp'); continue; }
    if (Math.hypot(o.x - b.x, o.y - b.y) <= BW_R) {   // chủ đứng trong vùng bảo vệ: hồi máu (rời vùng / tường tan thì dừng ngay)
      o.bwAcc = (o.bwAcc || 0) + BW_HEAL * STEP / 1000;
      const h = Math.floor(o.bwAcc + 1e-9);
      if (h > 0) { o.bwAcc -= h; const real = Math.max(0, Math.min(h, MAXHP - o.hp)); o.hp += real; b.hv += real; }
    } else o.bwAcc = 0;
    if (--b.evT <= 0) { b.evT = BW_EV_STEPS; bwFlush(room, b, o); }
  }
}
// Kiếm Ảnh chạm tường của đối phương: mỗi thanh kiếm gây BW_ sát thương như khi chạm người (lặp sau KA_HIT_GAP ms nếu vẫn chạm; rời ra rồi chạm lại thì tính ngay).
function bwSword(room, p, s, x1, y1, x2, y2, now) {
  for (const b of room.walls.slice()) {
    if (b.o === p.i || Math.hypot(p.x - b.x, p.y - b.y) < BW_R) continue;
    const bh = dSeg(b.x, b.y, x1, y1, x2, y2) <= BW_R + KA_HALFW;
    const st = s.bw || (s.bw = {}), e = st[b.id] || (st[b.id] = { hit: false, at: 0 });
    if (bh && (!e.hit || now - e.at >= KA_HIT_GAP)) { e.at = now; bwHurt(room, b, bwAmt(room, p, KA_DMG, null), p, (x1 + x2) / 2, (y1 + y2) / 2); }
    e.hit = bh;
  }
}
// Đường thẳng tức thời (dùng cho Lôi Trạch, Phong Trảm, đánh thường). Hình vẽ giữ nguyên; vùng trúng bị cắt tại mặt tường và chỉ trúng người cùng phía với người đánh.
// ================= CÀN KHÔN PHẢN CHẤN (Phi nguyên tố > Vũ) =================
// Vòm d = { id, o (chỉ số người tung), x, y (= vị trí người tung mỗi bước), a (góc hướng bảo vệ = hướng đi gần nhất p.lm), t0, left (bước còn lại) }.
// Hình học THẬT (khớp hình vẽ ở client): nửa hình tròn tâm (d.x, d.y), bán kính CK_R, nằm ở phía d.a. Nửa trước = MẶT CONG (chặn), nửa sau = MẶT HỞ (không chặn).
// Chỉ tác động lên ĐẠN BAY của đối phương, tức mọi phần tử trong room.proj. Đòn không đi qua room.proj (đường thẳng, đánh thường, vùng, kiếm xoay, vụ nổ...) không bao giờ bị đụng tới nên vẫn trúng người như thường.
// Mỗi bước, TRƯỚC khi đạn bay (xem step()): đầu đạn quét đoạn [vị trí hiện tại -> vị trí sau bước này]; nếu đi VÀO đường tròn qua nửa trước (hoặc đã nằm trong nửa vòm và đang tiến lại gần người) thì đạn bị phản; vòm tan NGAY nên đạn thứ hai trong cùng bước không còn được chặn.
// Phản = đạn gốc kết thúc tại mặt vòm + sinh một đạn mới CÙNG LOẠI (id mới) của người tung, bay về phía người bắn gốc: tốc độ x CK_SPD_MUL (b.sm), sát thương x CK_DMG_MUL (b.dm -> room.dmgScale -> dmg() / bwAmt()), tầm bay / đếm bước tính lại từ đầu, giữ nguyên hiệu ứng phụ (đẩy lùi, Hỏa Chủng...) vì chính hàm bay của loại đạn đó xử lý. Đạn tự dẫn vẫn tự dẫn (về chủ cũ vì chủ đạn đã đổi). Mỗi đạn chỉ phản một lần (b.rf).
//
// QUY ƯỚC để kỹ năng đạn MỚI tự được phản mà KHÔNG phải sửa khối này:
//   1. push vào room.proj với o = đối tượng người chơi, (x, y) = tâm đạn, và vận tốc (vx, vy) đơn vị / giây, HOẶC hướng (dx, dy) + tốc độ cơ sở (b.sp, hoặc PROJ_INFO[k].spd).
//   2. mỗi khi hàm bay tự tính lại vận tốc (đạn tự dẫn đổi hướng, v.v.) hoặc đi theo hướng (dx, dy) thì nhân tốc độ cơ sở với (b.sm || 1).
//   3. gây sát thương cứ gọi dmg() / bwAmt() như thường: hệ số sát thương của đạn bị phản tự áp.
//   4. các trường có sẵn dưới đây tự được làm mới khi sinh đạn mới: s (mảng đỉnh [t, x, y, góc]), from, x0, y0, a, ux, uy, age, run, dist, t0, e, done, wait.
//   5. không muốn bị phản (đóng băng, nổ vùng...): đặt nr: true khi push, hoặc PROJ_INFO[k] = { no: true }.
//   6. (tùy chọn) PROJ_INFO[k].front = độ dài từ tâm tới ĐẦU đạn (đạn dài như thanh kiếm), PROJ_INFO[k].lead = số ms client cần dựng hoạt ảnh trước khi bay; PROJ_END[k](room, b, t) = hàm kết thúc đẹp cho đạn gốc (không khai báo thì đạn gốc biến mất ngay).
const PROJ_INFO = {
  kk: { front: KA_LEN / 2, lead: KK_WINDUP_STEPS * STEP }, // Khống Kiếm: thanh kiếm dài (chạm vòm bằng mũi kiếm); client dựng hoạt ảnh phóng KK_WINDUP_MS trước khi bay
  ct: { spd: CT_SPEED },                                   // Chu Tước: bay theo hướng (dx, dy)
  ln: { spd: LN_SPEED, no: true },                         // Hồng Liên Nghiệp Hỏa: nổ vùng -> không phản
  tt: { no: true }                                         // Tuyết Tẫn Phá Thiên: đóng băng -> không phản
};
const PROJ_END = {
  ht: (room, b, t) => htEnd(room, b, t, 'life'),   // tan dần như hết giờ (client sẵn có)
  tv: (room, b, t) => tvEndB(room, b, t, 'life'),
  hl: (room, b, t) => hlEnd(room, b, t, 'life')
};
function ckVel(b) { // vận tốc [vx, vy] (đơn vị / giây) của đạn, hoặc null nếu không xác định được
  if (Number.isFinite(b.vx) && Number.isFinite(b.vy)) return [b.vx, b.vy];
  const info = PROJ_INFO[b.k], sp = (b.sp || (info && info.spd) || 0) * (b.sm || 1);
  if (Number.isFinite(b.dx) && Number.isFinite(b.dy) && sp > 0) return [b.dx * sp, b.dy * sp];
  return null;
}
function ckCast(room, p) {
  const m = p.lm, n = m ? Math.hypot(m.x, m.y) : 0;
  let ux = n > 1e-6 ? m.x / n : p.dx, uy = n > 1e-6 ? m.y / n : p.dy; // chưa đi lần nào: hướng ngắm
  if (!(Math.hypot(ux, uy) > 1e-6)) { ux = p.i ? -1 : 1; uy = 0; }
  room.domes.push({ id: room.nextId++, o: p.i, x: p.x, y: p.y, a: Math.atan2(uy, ux), t0: room.simT, left: CK_STEPS });
}
function ckEnd(room, d, why, qx, qy, t) { // gỡ vòm (đúng MỘT lần). why: 0 hết giờ / chủ chết / hết vòng, 1 đã phản đạn (qx, qy = điểm chạm)
  const i = room.domes.indexOf(d); if (i < 0) return;
  room.domes.splice(i, 1);
  room.domeEnd.push({ id: d.id, o: d.o, x: d.x, y: d.y, a: d.a, t0: d.t0, t: t === undefined ? room.simT : t, why, qx: qx || 0, qy: qy || 0 });
}
// Mỗi bước (sau khi mọi người đã di chuyển, TRƯỚC đạn): vòm bám theo chủ, đổi hướng theo hướng đi mới nhất (đứng yên thì giữ nguyên), hết giờ / chủ chết / hết vòng thì gỡ.
function ckStep(room) {
  if (!room.domes.length) return;
  const live = !(room.rk && room.rk.phase !== 'round');
  for (const d of room.domes.slice()) {
    const o = room.players[d.o];
    if (!o || o.dead || !live) { ckEnd(room, d, 0); continue; }
    if (--d.left <= 0) { ckEnd(room, d, 0); continue; }
    d.x = o.x; d.y = o.y;
    if (o.lm) d.a = Math.atan2(o.lm.y, o.lm.x);
  }
}
// Đầu đạn quét (px,py) -> (qx,qy): trả về { x, y, u } (điểm chạm, u = tỉ lệ trên đoạn) nếu bị MẶT CONG chặn, ngược lại null.
function ckHit(d, px, py, qx, qy) {
  const fx = Math.cos(d.a), fy = Math.sin(d.a), R2 = CK_R * CK_R;
  const rx = px - d.x, ry = py - d.y, r0 = rx * rx + ry * ry, vx = qx - px, vy = qy - py;
  if (r0 <= R2) { // đầu đạn đã nằm trong đường tròn: chỉ tính khi ở nửa vòm phía trước VÀ đang tiến lại gần người (đến từ phía bảo vệ)
    if (rx * fx + ry * fy > 0 && -rx * vx - ry * vy > 0) return { x: px, y: py, u: 0 };
    return null;
  }
  const a = vx * vx + vy * vy; if (a < 1e-9) return null;
  const b = rx * vx + ry * vy, disc = b * b - a * (r0 - R2); if (disc < 0) return null;
  const t = (-b - Math.sqrt(disc)) / a; if (t < 0 || t > 1) return null; // điểm đi VÀO đường tròn
  const x = px + vx * t, y = py + vy * t;
  if ((x - d.x) * fx + (y - d.y) * fy < 0) return null;                  // vào qua nửa sau = mặt hở: không chặn
  return { x, y, u: t };
}
// Gọi cho từng đạn TRƯỚC khi nó bay trong bước này. true = đạn đã bị phản (đạn gốc bị gỡ, đạn mới nằm trong `born`, bay từ bước kế tiếp).
function ckTry(room, b, dt, born) {
  if (!room.domes.length || b.rf || b.nr || !(b.wait <= 0 || b.wait === undefined) || !b.o || b.o.i === undefined) return false;
  const info = PROJ_INFO[b.k] || {};
  if (info.no) return false;
  const v = ckVel(b); if (!v) return false;
  const sp = Math.hypot(v[0], v[1]); if (sp < 1e-6) return false;
  const ux = v[0] / sp, uy = v[1] / sp, fo = info.front || 0, px = b.x + ux * fo, py = b.y + uy * fo;
  for (const d of room.domes) {
    const o = room.players[d.o];
    if (d.o === b.o.i || !o || o.dead) continue;
    const h = ckHit(d, px, py, px + v[0] * dt, py + v[1] * dt); if (!h) continue;
    ckReflect(room, d, o, b, info, h, v, ux, uy, fo, born);
    return true;
  }
  return false;
}
function ckReflect(room, d, o, b, info, h, v, ux, uy, fo, born) {
  const t = room.simT - STEP * (1 - h.u), src = b.o;       // t: thời điểm chạm (đồng hồ mô phỏng)
  b.x = h.x - ux * fo; b.y = h.y - uy * fo;                 // đạn gốc kết thúc đúng tại mặt vòm
  let dx = src.x - h.x, dy = src.y - h.y, dist = Math.hypot(dx, dy);
  if (dist < 1) { dx = -ux; dy = -uy; dist = 1; }           // trùng chỗ: quay ngược lại
  dx /= dist; dy /= dist;
  const a = Math.atan2(dy, dx), sp = Math.hypot(v[0], v[1]) * CK_SPD_MUL, n = Object.assign({}, b);
  n.id = room.nextId++; n.o = o; n.rf = true;
  n.dm = (b.dm || 1) * CK_DMG_MUL; n.sm = (b.sm || 1) * CK_SPD_MUL;
  n.x = h.x - dx * fo; n.y = h.y - dy * fo;
  if (Number.isFinite(b.vx) && Number.isFinite(b.vy)) { n.vx = dx * sp; n.vy = dy * sp; } else { n.dx = dx; n.dy = dy; }
  if ('a' in n) n.a = a;
  if ('ux' in n) { n.ux = dx; n.uy = dy; }
  if ('x0' in n) { n.x0 = n.x; n.y0 = n.y; }
  if (Array.isArray(n.s)) n.s = [[room.simT, n.x, n.y, a]];
  if ('from' in n) n.from = null;
  for (const k of ['age', 'run', 'dist']) if (k in n) n[k] = 0;
  if ('t0' in n) n.t0 = room.simT - (info.lead || 0);
  if ('e' in n) n.e = null;
  if ('done' in n) n.done = false;
  if ('wait' in n) n.wait = 0;
  const end = PROJ_END[b.k]; if (end) end(room, b, t);
  ckEnd(room, d, 1, h.x, h.y, t);
  born.push(n);
}
function line(room, p, len, w, d, c) {
  const x2 = p.x + p.dx * len, y2 = p.y + p.dy * len;
  room.fx.push({ id: room.nextId++, o: p.i, x1: p.x, y1: p.y, x2, y2, w, c, end: Date.now() + 200 });
  let hx = x2, hy = y2;
  const wc = bwSeg(room, p.i, p.x, p.y, x2, y2);
  if (wc) { hx = p.x + (x2 - p.x) * wc.t; hy = p.y + (y2 - p.y) * wc.t; }
  room.players.forEach(q => {
    if (q !== p && !q.dead && bwSame(room, p.x, p.y, q) && dSeg(q.x, q.y, p.x, p.y, hx, hy) <= w / 2 + R) dmg(room, q, d, undefined, p);
  });
  if (wc) bwHurt(room, wc.b, bwAmt(room, p, d, null), p, hx, hy); // sau khi xét người: tường vỡ bởi chính đòn này vẫn che được đòn này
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
// Ba điểm đến của Lăng Ba Vi Bộ từ vị trí hiện tại theo hướng (dx, dy). Thuần túy theo vị trí + hướng nên luôn cho cùng kết quả.
// Hướng do client gửi (hướng đi, hoặc hướng ngắm nếu đứng yên); không hợp lệ thì lấy hướng ngắm đang lưu của server.
function tpPath(p, m) {
  let dx = +m.dx, dy = +m.dy, n = Math.hypot(dx, dy);
  if (!Number.isFinite(n) || n < 0.01) { dx = p.dx; dy = p.dy; n = Math.hypot(dx, dy) || 1; }
  dx /= n; dy /= n;
  const lx = -dy, ly = dx, f = TP_DIST / 3, lat = [TP_W, -TP_W, 0];
  return lat.map((w, k) => { // điểm đến rơi vào vật cản thì lùi về điểm đứng được gần nhất
    const q = obFree(Math.max(R, Math.min(W - R, p.x + dx * f * (k + 1) + lx * w)), Math.max(R, Math.min(H - R, p.y + dy * f * (k + 1) + ly * w)));
    return { x: q[0], y: q[1] };
  });
}
function tpHop(room, p) {  // dịch chuyển tới điểm kế tiếp; gửi một hiệu ứng (x1,y1 -> x2,y2) để hai bên cùng thấy đúng lúc
  const t = p.tp, pt = t.pts[t.n++], now = Date.now();
  room.fx.push({ id: room.nextId++, o: p.i, tp: 1, k: t.n, x1: +p.x.toFixed(1), y1: +p.y.toFixed(1), x2: +pt.x.toFixed(1), y2: +pt.y.toFixed(1), end: now + TP_FX_MS });
  p.x = pt.x; p.y = pt.y; p.tj = (p.tj | 0) + 1;
  if (t.n >= t.pts.length) p.tp = null; else t.wait = TP_HOP_STEPS;
}
// ---- Kiếm Ảnh ----
const KA_TAU = Math.PI * 2;
const kaNorm = a => ((a % KA_TAU) + KA_TAU) % KA_TAU;                       // [0, 2π)
const kaWrap = d => ((d + Math.PI) % KA_TAU + KA_TAU) % KA_TAU - Math.PI;   // (-π, π]
const kaRadius = n => KA_R0 + KA_RN * (n - 1);
const kaPhase = room => room.simT / 1000 * KA_SPIN;                         // pha quay chung, tính từ đồng hồ mô phỏng (client nhận góc tuyệt đối trong snapshot)
// Dàn đều các kiếm theo thứ tự vòng tròn hiện có, chọn điểm gốc sao cho mỗi kiếm phải xê dịch ít nhất
function kaLayout(sw) {
  const n = sw.length; if (!n) return;
  const ord = sw.slice().sort((a, b) => kaNorm(a.o) - kaNorm(b.o));
  let sx = 0, sy = 0;
  ord.forEach((s, j) => { const d = kaNorm(s.o) - KA_TAU * j / n; sx += Math.cos(d); sy += Math.sin(d); });
  const b = Math.atan2(sy, sx);
  ord.forEach((s, j) => { s.to = b + KA_TAU * j / n; });
}
function kaCast(room, p, now) {
  const sw = p.swords, n = sw.length;
  const s = { id: room.nextId++, born: now, end: now + KA_LIFE, o: 0, to: 0, r: 0, hit: [false, false], at: [0, 0] };
  if (n >= KA_MAX) {                     // đã đủ 7: xóa thanh cũ nhất, thanh mới thế đúng chỗ đó (đội hình không phải dịch chuyển)
    let oi = -1; for (let i = 0; i < n; i++) if (!sw[i].kk && (oi < 0 || sw[i].born < sw[oi].born)) oi = i; // không thay thanh đang chờ Khống Kiếm phóng
    if (oi < 0) return;
    const old = sw[oi]; s.o = old.o; s.to = old.to; s.r = old.r; sw[oi] = s;
    return;
  }
  if (!n) s.o = Math.atan2(p.dy, p.dx) - kaPhase(room);   // thanh đầu tiên xuất hiện theo hướng ngắm
  else {                                                   // các thanh sau: vào giữa khoảng trống lớn nhất rồi cả đội hình dàn lại
    const ord = sw.slice().sort((a, b) => kaNorm(a.o) - kaNorm(b.o));
    let bi = 0, bg = -1;
    ord.forEach((a, j) => { let g = kaNorm(ord[(j + 1) % ord.length].o) - kaNorm(a.o); if (g <= 0) g += KA_TAU; if (g > bg) { bg = g; bi = j; } });
    s.o = kaNorm(ord[bi].o) + bg / 2;
  }
  s.to = s.o; s.r = kaRadius(n + 1) * 0.45;  // nở ra từ gần người tung
  sw.push(s); kaLayout(sw);
}
// Mỗi bước mô phỏng: hết hạn -> dàn lại, làm mượt độ lệch/bán kính, rồi kiểm tra chạm đối thủ (so với vị trí thật của chủ kiếm trên server)
function kaStep(room, p, now) {
  if (!p.swords.length) return;
  const before = p.swords.length;
  p.swords = p.swords.filter(s => now < s.end);
  if (p.swords.length !== before) kaLayout(p.swords);
  const n = p.swords.length; if (!n) return;
  const e = 1 - Math.exp(-STEP / 1000 * KA_EASE), rt = kaRadius(n), ph = kaPhase(room);
  for (const s of p.swords) {
    s.o += kaWrap(s.to - s.o) * e; s.r += (rt - s.r) * e;
    const a = ph + s.o, c = Math.cos(a), sn = Math.sin(a), h = KA_LEN / 2;
    const x1 = p.x + c * (s.r - h), y1 = p.y + sn * (s.r - h), x2 = p.x + c * (s.r + h), y2 = p.y + sn * (s.r + h);
    for (const q of room.players) {
      if (q === p || q.dead) continue;
      const hit = bwSame(room, p.x, p.y, q) && dSeg(q.x, q.y, x1, y1, x2, y2) <= KA_HALFW + R;
      if (hit && (!s.hit[q.i] || now - s.at[q.i] >= KA_HIT_GAP)) { s.at[q.i] = now; dmg(room, q, KA_DMG, 'kiem', p); }
      s.hit[q.i] = hit;
    }
    bwSword(room, p, s, x1, y1, x2, y2, now);
  }
}
// ---- Khống Kiếm ----
// Chốt danh sách kiếm đang xoay lúc bấm (kiếm triệu hồi sau đó không tính) rồi phóng thanh đầu ngay.
function kkCast(room, p, now) {
  const list = p.swords.filter(s => now < s.end).sort((a, b) => a.born - b.born || a.id - b.id);
  if (!list.length) return;
  list.forEach((s, k) => {
    s.kk = true; // đang chờ phóng: không được hết hạn trước lượt (dư 600ms để client không làm mờ kiếm đang chờ)
    s.end = Math.max(s.end, now + k * KK_GAP_STEPS * STEP + 600);
  });
  p.kk = { ids: list.map(s => s.id), wait: 0 };
  kkLaunch(room, p);
}
// Lấy đúng một thanh ra khỏi đội hình và biến nó thành đạn (giữ nguyên mã để client nối hoạt ảnh và không tạo trùng)
function kkLaunch(room, p) {
  const q = p.kk; let s = null;
  while (q.ids.length && !s) { const id = q.ids.shift(); s = p.swords.find(w => w.id === id) || null; }
  if (!q.ids.length) p.kk = null; else q.wait = KK_GAP_STEPS;
  if (!s) return;
  const a = kaPhase(room) + s.o, x = p.x + Math.cos(a) * s.r, y = p.y + Math.sin(a) * s.r;
  p.swords = p.swords.filter(w => w !== s);
  kaLayout(p.swords);
  if (bwLaunch(room, p, x, y, KK_DMG, null)) return; // Khí Tường: thanh kiếm rời đội hình mà phải xuyên tường thì bị chặn ngay
  const t = room.players.find(o => o !== p);
  let dx = t.x - x, dy = t.y - y, d = Math.hypot(dx, dy);
  if (d < 1) { dx = p.dx; dy = p.dy; d = Math.hypot(dx, dy) || 1; } // đối thủ nằm đúng tâm kiếm: bay theo hướng ngắm
  dx /= d; dy /= d;
  room.proj.push({ k: 'kk', id: s.id, o: p, x, y, x0: x, y0: y, vx: dx * KK_SPEED, vy: dy * KK_SPEED, a: Math.atan2(dy, dx), t0: room.simT, wait: KK_WINDUP_STEPS });
}
function kkStep(room, p) {
  if (p.kk && --p.kk.wait <= 0) kkLaunch(room, p);
}
// Một bước bay của kiếm đã phóng; trả về false khi kiếm kết thúc
function kkFly(room, b, dt) {
  if (b.wait > 0) { b.wait--; return true; } // đang chạy hoạt ảnh phóng: đứng tại chỗ, chưa gây sát thương
  const kS = KK_SPEED * (b.sm || 1), ux = b.vx / kS, uy = b.vy / kS, h = KA_LEN / 2;
  const tx = b.x - ux * h, ty = b.y - uy * h;  // đuôi kiếm trước bước này
  const px0 = b.x + ux * h, py0 = b.y + uy * h; // mũi kiếm trước bước này (Khí Tường chặn theo mũi kiếm)
  b.x += b.vx * dt; b.y += b.vy * dt;
  const wc = bwCut(room, b.o.i, px0, py0, px0, py0, b.x + ux * h, b.y + uy * h);
  if (wc) { b.x = wc.x - ux * h; b.y = wc.y - uy * h; }
  for (const q of room.players) { // quét cả đoạn thân kiếm đi qua trong bước này nên không xuyên qua người
    if (q !== b.o && !q.dead && bwSame(room, px0, py0, q) && dSeg(q.x, q.y, tx, ty, b.x + ux * h, b.y + uy * h) <= KA_HALFW + R) { dmg(room, q, KK_DMG, 'kk', b.o); return false; }
  }
  if (wc) { bwHurt(room, wc.b, bwAmt(room, b.o, KK_DMG, null), b.o, wc.x, wc.y); return false; }
  // chỉ bỏ khi đã ra ngoài và đang bay xa thêm: kiếm xuất phát ngoài tường (chủ đứng sát tường) vẫn bay vào được
  return !((b.x < 0 && b.vx <= 0) || (b.x > W && b.vx >= 0) || (b.y < 0 && b.vy <= 0) || (b.y > H && b.vy >= 0));
}
// ---- Huyết Tiễn ----
// Mục tiêu hiện tại = người còn lại trong phòng (phòng tập: hình nộm). Đối thủ đang chết thì không có mục tiêu.
const htTarget = (room, owner) => room.players.find(q => q !== owner && !q.dead);
// Tỉ lệ (0..1) của đoạn (x,y) -> (nx,ny) đi được trước khi chạm tường; 1 = không chạm
function htClip(x, y, nx, ny) {
  let f = 1;
  const side = (a, b, lo, hi) => { if (b <= lo && b < a) f = Math.min(f, (a - lo) / (a - b)); else if (b >= hi && b > a) f = Math.min(f, (hi - a) / (b - a)); };
  side(x, nx, HT_WALL, W - HT_WALL); side(y, ny, HT_WALL, H - HT_WALL);
  f = Math.max(0, f);
  if (f > 0) f *= obClip(x, y, x + (nx - x) * f, y + (ny - y) * f, 0); // vật cản trên bản đồ: đạn dừng ngay trước vật cản (tính là chạm tường)
  return f;
}
function htCast(room, p) {
  const t = htTarget(room, p);
  let dx = t ? t.x - p.x : p.dx, dy = t ? t.y - p.y : p.dy, d = Math.hypot(dx, dy);
  if (d < 1) { dx = p.dx; dy = p.dy; d = Math.hypot(dx, dy) || 1; }
  dx /= d; dy /= d;
  const off = (R + 10) * htClip(p.x, p.y, p.x + dx * (R + 10), p.y + dy * (R + 10)); // đứng sát tường mà bắn vào tường: không sinh tên bên kia tường
  const x = p.x + dx * off, y = p.y + dy * off, a = Math.atan2(dy, dx);
  // s = các đỉnh đường bay [thời điểm, x, y, góc]: điểm phóng + mỗi lần đổi hướng. from = đầu đoạn quét trúng ở bước đầu (từ tâm người bắn, để không "nhảy qua" đối thủ đứng sát)
  room.proj.push({ k: 'ht', id: room.nextId++, o: p, x, y, vx: dx * HT_SPEED, vy: dy * HT_SPEED, from: { x: p.x, y: p.y }, age: 0, t0: room.simT, s: [[room.simT, x, y, a]], e: null });
}
function htEnd(room, b, t, why) { b.e = [t, b.x, b.y, why]; room.htEnd.push(b); return false; }
// Một bước bay; trả về false khi mũi tên kết thúc ('hit' trúng người, 'wall' chạm tường, 'life' hết 5 giây)
function htFly(room, b, dt) {
  let nx = b.x + b.vx * dt, ny = b.y + b.vy * dt;
  const f = htClip(b.x, b.y, nx, ny);
  if (f < 1) { nx = b.x + (nx - b.x) * f; ny = b.y + (ny - b.y) * f; } // chỉ xét tới đúng điểm chạm tường
  const sx = b.from ? b.from.x : b.x, sy = b.from ? b.from.y : b.y, prev = b.x, prevY = b.y;
  const wc = bwCut(room, b.o.i, prev, prevY, sx, sy, nx, ny); // Khí Tường: cắt đường bay tại mặt tường (cả hai chiều)
  if (wc) { nx = wc.x; ny = wc.y; }
  const ff = wc ? f * wc.u : f;
  b.from = null; b.x = nx; b.y = ny; b.age++;
  const q = room.players.find(q => q !== b.o && !q.dead && bwSame(room, sx, sy, q) && dSeg(q.x, q.y, sx, sy, nx, ny) <= HT_HALFW + R);
  if (q) { // kết thúc tại điểm trên đường bay gần người trúng nhất
    const vx = nx - prev, vy = ny - prevY, l2 = vx * vx + vy * vy, u = l2 ? Math.max(0, Math.min(1, ((q.x - prev) * vx + (q.y - prevY) * vy) / l2)) : 0;
    b.x = prev + vx * u; b.y = prevY + vy * u;
    dmg(room, q, HT_DMG, 'ht', b.o);
    return htEnd(room, b, room.simT - STEP * (1 - u * ff), 'hit');
  }
  if (wc) { bwHurt(room, wc.b, bwAmt(room, b.o, HT_DMG, null), b.o, wc.x, wc.y); return htEnd(room, b, room.simT - STEP * (1 - ff), 'wall'); }
  if (f < 1) return htEnd(room, b, room.simT - STEP * (1 - f), 'wall');
  if (b.age >= HT_LIFE_STEPS) return htEnd(room, b, room.simT, 'life');
  if (b.age % HT_TURN_STEPS === 0) { // đúng mỗi 500ms: chốt hướng mới theo vị trí đối thủ lúc này
    const t = htTarget(room, b.o), dx = t ? t.x - b.x : 0, dy = t ? t.y - b.y : 0, d = Math.hypot(dx, dy);
    if (d >= 1) { b.vx = dx / d * HT_SPEED * (b.sm || 1); b.vy = dy / d * HT_SPEED * (b.sm || 1); } // không có mục tiêu / đang nằm đúng trên mục tiêu: giữ hướng cũ
    b.s.push([room.simT, b.x, b.y, Math.atan2(b.vy, b.vx)]); // ghi đỉnh mỗi nhịp (kể cả khi hướng không đổi) để hai client thấy cùng nhịp
  }
  return true;
}
const htPack = b => ({ id: b.id, o: b.o.i, s: b.s.map(v => [+v[0].toFixed(1), +v[1].toFixed(1), +v[2].toFixed(1), +v[3].toFixed(4)]),
                      e: b.e ? [+b.e[0].toFixed(1), +b.e[1].toFixed(1), +b.e[2].toFixed(1), b.e[3]] : 0, sm: b.sm || 1 }); // sm: hệ số tốc độ (đạn bị phản nhanh hơn)
// ---- Tuyết Tẫn Phá Thiên ----
// Bắn: hướng = hướng ngắm server đã nhận (p.dx, p.dy) từ lệnh thả của client. Vị trí đạn là ĐẦU mũi tên; đứng sát tường mà bắn vào tường thì không sinh tên bên kia tường.
function ttCast(room, p) {
  p.ttAim = false;
  let dx = p.dx, dy = p.dy, d = Math.hypot(dx, dy);
  if (!(d >= 0.01)) { dx = 1; dy = 0; d = 1; }
  dx /= d; dy /= d;
  const off = (R + 10) * htClip(p.x, p.y, p.x + dx * (R + 10), p.y + dy * (R + 10));
  const x = p.x + dx * off, y = p.y + dy * off;
  room.proj.push({ k: 'tt', id: room.nextId++, o: p, x, y, x0: x, y0: y, ux: dx, uy: dy, vx: dx * TT_SPEED, vy: dy * TT_SPEED, a: Math.atan2(dy, dx),
                   from: { x: p.x, y: p.y }, run: 0, age: 0, t0: room.simT, e: null });
}
function ttEnd(room, b, t, why) { b.e = [t, b.x, b.y, why]; room.ttEnd.push(b); return false; }
// Một bước bay; trả về false khi mũi tên kết thúc ('hit' trúng người, 'wall' chạm tường, 'life' hết giờ). Tên chỉ đi thẳng: vận tốc không bao giờ đổi.
function ttFly(room, b, dt) {
  const prevX = b.x, prevY = b.y;
  let nx = b.x + b.vx * dt, ny = b.y + b.vy * dt;
  const f = htClip(b.x, b.y, nx, ny);
  if (f < 1) { nx = b.x + (nx - b.x) * f; ny = b.y + (ny - b.y) * f; } // chỉ xét tới đúng điểm chạm tường
  const tail = Math.min(TT_TAIL, b.run);
  const sx = b.from ? b.from.x : prevX - b.ux * tail, sy = b.from ? b.from.y : prevY - b.uy * tail; // đoạn quét: từ đuôi tên (bước đầu: từ tâm người bắn) tới đầu tên mới
  const wc = bwCut(room, b.o.i, prevX, prevY, sx, sy, nx, ny); // Khí Tường: cắt đường bay tại mặt tường (cả hai chiều)
  if (wc) { nx = wc.x; ny = wc.y; }
  const ff = wc ? f * wc.u : f;
  b.from = null; b.x = nx; b.y = ny; b.age++; b.run += Math.hypot(nx - prevX, ny - prevY);
  const q = room.players.find(q => q !== b.o && !q.dead && bwSame(room, sx, sy, q) && dSeg(q.x, q.y, sx, sy, nx, ny) <= TT_HALFW + R);
  if (q) { // kết thúc tại điểm trên đường bay gần người trúng nhất; mỗi mũi tên chỉ trúng đúng một lần vì lập tức bị gỡ khỏi room.proj
    const vx = nx - prevX, vy = ny - prevY, l2 = vx * vx + vy * vy, u = l2 ? Math.max(0, Math.min(1, ((q.x - prevX) * vx + (q.y - prevY) * vy) / l2)) : 0;
    b.x = prevX + vx * u; b.y = prevY + vy * u;
    const t = room.simT - STEP * (1 - u * ff), now = Date.now();
    const shielded = q.fx.some(e => e.id === 'khi_thuan' && now < e.end); // Khí Thuẫn chặn trọn đòn: không băng giam
    dmg(room, q, TT_DMG, 'tt', b.o);
    if (!shielded) {
      room.traps.push({ id: room.nextId++, i: q.i, t });
      if (!q.dead) { // đòn kết liễu thì không đóng băng người đã chết
        q.frozen = Math.max(q.frozen, now + TT_TRAP_MS); // đóng băng thật, dài đúng bằng hiệu ứng băng giam; không rút ngắn lần đóng băng dài hơn đang có
        q.dash = null; q.tp = null; q.ttAim = false;     // ngắt ngay lướt / dịch chuyển / ngắm đang dở
      }
    }
    return ttEnd(room, b, t, 'hit');
  }
  if (wc) { bwHurt(room, wc.b, bwAmt(room, b.o, TT_DMG, null), b.o, wc.x, wc.y); return ttEnd(room, b, room.simT - STEP * (1 - ff), 'wall'); } // bị tường chặn: không băng giam
  if (f < 1) return ttEnd(room, b, room.simT - STEP * (1 - f), 'wall');
  if (b.age >= TT_LIFE_STEPS) return ttEnd(room, b, room.simT, 'life');
  return true;
}
// [mã, người bắn, x0, y0, góc, thời điểm bắn (đồng hồ mô phỏng), 0 | [thời điểm kết thúc, x, y, lý do]]
const ttPack = b => [b.id, b.o.i, +b.x0.toFixed(1), +b.y0.toFixed(1), +b.a.toFixed(4), +b.t0.toFixed(1), b.e ? [+b.e[0].toFixed(1), +b.e[1].toFixed(1), +b.e[2].toFixed(1), b.e[3]] : 0];
// ---- Tinh Vẫn Hỏa ----
// Trạng thái ngọn lửa của người tung: p.tv = { left: bước còn lại, shoot: bước tới lần bắn kế, heal: bước tới lần hồi kế, x, y: vị trí ngọn lửa (tâm), side: bên đang đứng (+1 phải / -1 trái) }
const tvClamp = (v, lo, hi) => Math.max(lo, Math.min(hi, v));
function tvStop(p) { p.tv = null; removeFx(p, 'tinh_van'); }
function tvAnchor(t, p) { // điểm ngọn lửa muốn tới: bên cạnh người tung, luôn nằm trong đấu trường
  if (t.side > 0 && p.x > W - TV_SIDE_EDGE) t.side = -1; else if (t.side < 0 && p.x < TV_SIDE_EDGE) t.side = 1;
  const m = HT_WALL + 8;
  const q = obFree(tvClamp(p.x + t.side * TV_OFF_X, m, W - m), tvClamp(p.y + TV_OFF_Y, m, H - m)); // ngọn lửa không nằm trong vật cản
  return { x: q[0], y: q[1] };
}
function tvCast(room, p) {
  if (p.tv) return; // chỉ một hiệu ứng Tinh Vẫn Hỏa mỗi người (game() đã chặn từ trước khi tính hồi chiêu; đây là lớp bảo vệ thứ hai)
  const t = { left: TV_STEPS, shoot: TV_SHOOT_STEPS, heal: TV_HEAL_STEPS, x: 0, y: 0, side: p.dx > 0 ? -1 : 1 };
  const a = tvAnchor(t, p); t.x = a.x; t.y = a.y;
  p.tv = t;
  applyFx(room, p, 'tinh_van');
}
// Mỗi bước, TRƯỚC tickFx: kéo hạn của hiệu ứng hiển thị theo bộ đếm bước (Ranked tạm dừng thì đồng hồ máy chạy tiếp nhưng bước thì không)
function tvSync(p, now) {
  const t = p.tv; if (!t) return;
  const e = p.fx.find(e => e.id === 'tinh_van');
  if (!e) return tvStop(p);      // hiệu ứng bị gỡ (hồi sinh / chết): kỹ năng kết thúc
  e.end = now + t.left * STEP;
}
// Bắn một đạn từ tâm ngọn lửa về phía vị trí hiện tại của đối thủ (không có mục tiêu: theo hướng ngắm của người tung)
function tvShoot(room, p, t) {
  if (bwLaunch(room, p, t.x, t.y, TV_DMG, 'tinhvan')) return; // Khí Tường: ngọn lửa nằm bên kia tường so với người tung thì đạn bị chặn ngay
  const tg = htTarget(room, p);
  let dx = tg ? tg.x - t.x : p.dx, dy = tg ? tg.y - t.y : p.dy, d = Math.hypot(dx, dy);
  if (d < 1) { dx = p.dx; dy = p.dy; d = Math.hypot(dx, dy) || 1; }
  dx /= d; dy /= d;
  const a = Math.atan2(dy, dx);
  room.proj.push({ k: 'tv', id: room.nextId++, o: p, x: t.x, y: t.y, vx: dx * TV_SPEED, vy: dy * TV_SPEED, from: { x: t.x, y: t.y }, age: 0, t0: room.simT, s: [[room.simT, t.x, t.y, a]], e: null });
}
// Mỗi bước SAU phần đạn (đạn vừa bắn bắt đầu bay từ bước kế tiếp): ngọn lửa bám theo, đếm giờ bắn / hồi máu / hết hạn
function tvStep(room, p) {
  const t = p.tv; if (!t) return;
  if (p.dead || (room.rk && room.rk.phase !== 'round')) return tvStop(p);   // chết / hết vòng (Ranked): dừng ngay, không bắn, không hồi
  const a = tvAnchor(t, p), k = 1 - Math.exp(-STEP / 1000 * TV_FOLLOW);
  t.x += (a.x - t.x) * k; t.y += (a.y - t.y) * k;
  t.left--;
  tvSync(p, Date.now());   // hạn hiển thị khớp đúng số bước còn lại sau bước này (snapshot gửi ngay sau bước)
  if (--t.shoot <= 0) { t.shoot = TV_SHOOT_STEPS; tvShoot(room, p, t); }
  if (--t.heal <= 0) { t.heal = TV_HEAL_STEPS; heal(room, p, TV_HEAL, 'tv'); }
  if (t.left <= 0) tvStop(p);    // đủ 10 giây: ngừng bắn + ngừng hồi ngay; đạn đã bắn vẫn nằm trong room.proj
}
function tvEndB(room, b, t, why) { b.e = [t, b.x, b.y, why]; room.tvEnd.push(b); return false; }
// Một bước bay; trả về false khi đạn kết thúc ('hit' trúng người, 'wall' chạm tường, 'life' hết 3,5 giây). Đạn không bao giờ ra khỏi đấu trường: bị cắt đúng tại mặt trong của tường.
function tvFly(room, b, dt) {
  let nx = b.x + b.vx * dt, ny = b.y + b.vy * dt;
  const f = htClip(b.x, b.y, nx, ny);
  if (f < 1) { nx = b.x + (nx - b.x) * f; ny = b.y + (ny - b.y) * f; }
  const sx = b.from ? b.from.x : b.x, sy = b.from ? b.from.y : b.y, prev = b.x, prevY = b.y;
  const wc = bwCut(room, b.o.i, prev, prevY, sx, sy, nx, ny); // Khí Tường: cắt đường bay tại mặt tường (cả hai chiều)
  if (wc) { nx = wc.x; ny = wc.y; }
  const ff = wc ? f * wc.u : f;
  b.from = null; b.x = nx; b.y = ny; b.age++;
  const q = room.players.find(q => q !== b.o && !q.dead && bwSame(room, sx, sy, q) && dSeg(q.x, q.y, sx, sy, nx, ny) <= TV_HALFW + R);
  if (q) { // kết thúc tại điểm trên đường bay gần người trúng nhất; bị gỡ khỏi room.proj ngay nên mỗi đạn chỉ trúng đúng một lần
    const vx = nx - prev, vy = ny - prevY, l2 = vx * vx + vy * vy, u = l2 ? Math.max(0, Math.min(1, ((q.x - prev) * vx + (q.y - prevY) * vy) / l2)) : 0;
    b.x = prev + vx * u; b.y = prevY + vy * u;
    const fe = thBegin(room, b.o, 'tinhvan'); dmg(room, q, TV_DMG, 'tv', b.o, fe); thEnd(room, fe); // mỗi đạn = một sự kiện
    return tvEndB(room, b, room.simT - STEP * (1 - u * ff), 'hit');
  }
  if (wc) { bwHurt(room, wc.b, bwAmt(room, b.o, TV_DMG, 'tinhvan'), b.o, wc.x, wc.y); return tvEndB(room, b, room.simT - STEP * (1 - ff), 'wall'); }
  if (f < 1) return tvEndB(room, b, room.simT - STEP * (1 - f), 'wall');
  if (b.age >= TV_LIFE_STEPS) return tvEndB(room, b, room.simT, 'life');
  if (b.age % TV_TURN_STEPS === 0) { // đúng mỗi 1,2s kể từ lúc bắn: chốt hướng mới theo vị trí đối thủ lúc này
    const t = htTarget(room, b.o), dx = t ? t.x - b.x : 0, dy = t ? t.y - b.y : 0, d = Math.hypot(dx, dy);
    if (d >= 1) { b.vx = dx / d * TV_SPEED * (b.sm || 1); b.vy = dy / d * TV_SPEED * (b.sm || 1); } // không có mục tiêu / nằm đúng trên mục tiêu: giữ hướng cũ
    b.s.push([room.simT, b.x, b.y, Math.atan2(b.vy, b.vx)]);
  }
  return true;
}
// [mã, người bắn, thời điểm bắn, [[thời điểm, x, y, góc], ...] (chỉ các đỉnh còn cần để vẽ vệt: từ đỉnh cuối cùng trước mốc TV_KEEP trở đi), 0 | [thời điểm kết thúc, x, y, lý do]]
function tvPack(room, b) {
  const cut = room.simT - TV_KEEP; let k = 0;
  while (k + 1 < b.s.length && b.s[k + 1][0] <= cut) k++;
  const r1 = v => +v.toFixed(1);
  return [b.id, b.o.i, r1(b.t0), b.s.slice(k).map(v => [r1(v[0]), r1(v[1]), r1(v[2]), +v[3].toFixed(4)]), b.e ? [r1(b.e[0]), r1(b.e[1]), r1(b.e[2]), b.e[3]] : 0, +(b.sm || 1).toFixed(3)];
}
// ---- Hỏa Chủng (Fire Seed): hệ thống dùng chung ----
// o: { owner: chỉ số người sinh hạt, life: ms sống (làm tròn theo bước), src: nhãn nguồn }. Trả về hạt vừa sinh.
function fsSpawn(room, x, y, o) {
  if (room.walls.some(b => b.o !== o.owner && Math.hypot(x - b.x, y - b.y) < BW_R)) return null; // Khí Tường: không sinh hạt vào bên trong tường của đối phương
  while (room.seeds.length >= FS_MAX) fsRemove(room, room.seeds[0], 'cap');   // đầy: gỡ hạt cũ nhất
  const steps = Math.max(1, Math.round((o.life || HL_SEED_MS) / STEP));
  const s = { id: room.nextId++, o: o.owner, x, y, t0: room.simT, left: steps, life: steps * STEP, src: o.src || '', armed: [false, false] };
  // armed[i]: người i đã từng đứng ngoài vùng chạm. Ai đang đứng sẵn trong vùng lúc hạt sinh ra (vd. bị tường chặn không đẩy ra xa được) phải bước ra ngoài trước, tránh nổ ngay lập tức
  room.players.forEach(q => { s.armed[q.i] = Math.hypot(q.x - x, q.y - y) > FS_TOUCH + R; });
  room.seeds.push(s);
  return s;
}
// Gỡ một hạt: trả về true đúng MỘT lần cho mỗi hạt (lần sau hạt không còn trong danh sách). why: 'touch' | 'expire' | 'absorb' | 'cap'; by: chỉ số người chạm / hấp thụ
function fsRemove(room, s, why, by) {
  const i = room.seeds.indexOf(s);
  if (i < 0) return false;
  room.seeds.splice(i, 1);
  room.fsEnd.push({ id: s.id, o: s.o, x: s.x, y: s.y, t0: s.t0, t1: room.simT, why, by: by === undefined ? -1 : by });
  return true;
}
// Hạt đang có trong tầm r quanh (x, y), gần nhất trước; f(s) là bộ lọc tùy chọn (vd. chỉ hạt của mình)
function fsQuery(room, x, y, r, f) {
  return room.seeds.filter(s => Math.hypot(s.x - x, s.y - y) <= r && (!f || f(s))).sort((a, b) => Math.hypot(a.x - x, a.y - y) - Math.hypot(b.x - x, b.y - y));
}
// HẤP THỤ: gỡ tối đa max hạt gần nhất trong tầm range, trả về các hạt đã gỡ (mỗi hạt chỉ hấp thụ được một lần). Kỹ năng tự quyết định tầm, số lượng tối đa và công thức cường hóa từ danh sách trả về.
function fsAbsorb(room, x, y, range, max, f, by) {
  const got = [];
  for (const s of fsQuery(room, x, y, range, f)) { if (got.length >= max) break; if (fsRemove(room, s, 'absorb', by)) got.push(s); }
  return got;
}
// Mỗi bước mô phỏng: hạt bị đối thủ chạm thì nổ (gỡ hạt trước, rồi mới gây sát thương); hết hạn thì tự biến mất
function fsStep(room) {
  if (!room.seeds.length) return;
  if (room.rk && room.rk.phase !== 'round') return;   // Ranked: chỉ chạy trong vòng đấu (hạt bị xóa khi hết vòng)
  for (const s of room.seeds.slice()) {
    if (!room.seeds.includes(s)) continue;
    if (s.pull != null) continue;                    // đang bị Chu Tước Chân Thân hút: không nổ khi chạm, không hết hạn
    let hit = null;
    for (const q of room.players) {
      if (q.i === s.o || q.dead || !bwSame(room, s.x, s.y, q)) continue; // chỉ đối thủ cùng phía tường với hạt mới kích nổ
      if (Math.hypot(q.x - s.x, q.y - s.y) > FS_TOUCH + R) { s.armed[q.i] = true; continue; }
      if (s.armed[q.i]) { hit = q; break; }
    }
    if (hit) { if (fsRemove(room, s, 'touch', hit.i)) dmg(room, hit, FS_DMG, 'fs', room.players[s.o]); continue; }
    if (--s.left <= 0) fsRemove(room, s, 'expire');
  }
}
// ---- Hỏa Long Đạn ----
function hlCast(room, p) {
  const off = (R + 10) * htClip(p.x, p.y, p.x + p.dx * (R + 10), p.y + p.dy * (R + 10)); // đứng sát tường mà bắn vào tường: không sinh đạn bên kia tường
  const x = p.x + p.dx * off, y = p.y + p.dy * off;
  if (bwLaunch(room, p, x, y, HL_DMG, 'fireball')) return; // Khí Tường: chỗ sinh đạn nằm bên kia tường
  room.proj.push({ k: 'hl', id: room.nextId++, o: p, x, y, x0: x, y0: y, vx: p.dx * HL_SPEED, vy: p.dy * HL_SPEED, a: Math.atan2(p.dy, p.dx), age: 0, t0: room.simT, e: null, done: false });
}
// Tỉ lệ (0..1) trên đoạn (x1,y1)->(x2,y2) mà đầu đạn lần đầu chạm vòng tròn bán kính r quanh (qx,qy); 0 = đã nằm trong vòng ngay từ đầu; -1 = không chạm
function hlHitT(x1, y1, x2, y2, qx, qy, r) {
  const dx = x2 - x1, dy = y2 - y1, fx = x1 - qx, fy = y1 - qy, c = fx * fx + fy * fy - r * r;
  if (c <= 0) return 0;
  const a = dx * dx + dy * dy; if (a < 1e-9) return -1;
  const b = fx * dx + fy * dy, disc = b * b - a * c; if (disc < 0) return -1;
  const t = (-b - Math.sqrt(disc)) / a;
  return t >= 0 && t <= 1 ? t : -1;
}
function hlEnd(room, b, t, why) { b.done = true; b.e = [t, b.x, b.y, why]; room.hlEnd.push(b); return false; }
// Một bước bay; trả về false khi đạn kết thúc ('hit' trúng người, 'wall' chạm tường, 'life' hết giờ). b.done chặn mọi xử lý lần hai.
function hlFly(room, b, dt) {
  if (b.done) return false;
  const x1 = b.x, y1 = b.y;
  let nx = x1 + b.vx * dt, ny = y1 + b.vy * dt;
  const f = htClip(x1, y1, nx, ny);
  if (f < 1) { nx = x1 + (nx - x1) * f; ny = y1 + (ny - y1) * f; } // chỉ xét tới đúng điểm chạm tường
  const wc = bwCut(room, b.o.i, x1, y1, x1, y1, nx, ny);           // Khí Tường: cắt đường bay tại mặt tường (cả hai chiều)
  if (wc) { nx = wc.x; ny = wc.y; }
  const ff = wc ? f * wc.u : f;
  b.age++;
  let hq = null, ht = 2;
  for (const q of room.players) { // người trúng đầu tiên trên đoạn đường (đã cắt tại tường / Khí Tường)
    if (q === b.o || q.dead || !bwSame(room, x1, y1, q)) continue;
    const t = hlHitT(x1, y1, nx, ny, q.x, q.y, R + HL_HIT);
    if (t >= 0 && t < ht) { ht = t; hq = q; }
  }
  if (hq) {
    b.x = x1 + (nx - x1) * ht; b.y = y1 + (ny - y1) * ht;
    hlEnd(room, b, room.simT - STEP * (1 - ht * ff), 'hit'); // gỡ đạn trước khi xử lý hậu quả: một đạn chỉ có một kết cục
    hlHitPlayer(room, b, hq);
    return false;
  }
  b.x = nx; b.y = ny;
  if (wc) { bwHurt(room, wc.b, bwAmt(room, b.o, HL_DMG, 'fireball'), b.o, wc.x, wc.y); return hlEnd(room, b, room.simT - STEP * (1 - ff), 'wall'); } // Khí Tường: chỉ nổ tan
  if (f < 1) return hlEnd(room, b, room.simT - STEP * (1 - f), 'wall'); // tường: chỉ hiệu ứng, không sát thương / đẩy / Hỏa Chủng
  if (b.age >= HL_LIFE_STEPS) return hlEnd(room, b, room.simT, 'life');
  return true;
}
function hlHitPlayer(room, b, q) {
  const fe = thBegin(room, b.o, 'fireball'), r = dmg(room, q, HL_DMG, 'hl', b.o, fe);
  thEnd(room, fe); // mỗi đạn = một sự kiện
  if (r === false) { b.e[3] = 'wall'; return; } // đòn không có hiệu lực (Ranked ngoài vòng đấu): chỉ tan, không đẩy, không Hỏa Chủng
  if (r === true && !q.dead) { // đẩy lùi khỏi tâm vụ nổ (bị Khí Thuẫn chặn thì khiên đã tự đẩy rồi, không đẩy thêm)
    let dx = q.x - b.x, dy = q.y - b.y, d = Math.hypot(dx, dy);
    if (d < 1) { dx = b.vx; dy = b.vy; d = Math.hypot(dx, dy) || 1; }
    q.kb = { dx: dx / d, dy: dy / d, n: 0, d: HL_KB, s: HL_KB_STEPS };
    q.dash = null; q.tp = null; q.ttAim = false;
  }
  fsSpawn(room, b.x, b.y, { owner: b.o.i, life: HL_SEED_MS, src: 'hl' }); // đúng MỘT Hỏa Chủng tại điểm nổ
}
// [mã, người bắn, x0, y0, góc, thời điểm bắn (đồng hồ mô phỏng), 0 | [thời điểm kết thúc, x, y, lý do]]
const hlPack = b => [b.id, b.o.i, +b.x0.toFixed(1), +b.y0.toFixed(1), +b.a.toFixed(4), +b.t0.toFixed(1), b.e ? [+b.e[0].toFixed(1), +b.e[1].toFixed(1), +b.e[2].toFixed(1), b.e[3]] : 0, +(b.sm || 1).toFixed(3)];
// ---- Hồng Liên Nghiệp Hỏa ----
function lnCast(room, p) {
  const off = (R + 10) * htClip(p.x, p.y, p.x + p.dx * (R + 10), p.y + p.dy * (R + 10)); // đứng sát tường mà bắn vào tường: không sinh nụ sen bên kia tường
  const x = p.x + p.dx * off, y = p.y + p.dy * off;
  if (bwLaunch(room, p, x, y, LN_DMG, 'honglien')) return; // Khí Tường: chỗ sinh nụ sen nằm bên kia tường
  room.proj.push({ k: 'ln', id: room.nextId++, o: p, x, y, x0: x, y0: y, dx: p.dx, dy: p.dy, a: Math.atan2(p.dy, p.dx), dist: 0, t0: room.simT, done: false });
}
// Một bước bay; trả về false khi nụ sen đã nổ. b.done chặn mọi xử lý lần hai nên không thể có hai vụ nổ cho một nụ sen.
function lnFly(room, b, dt) {
  if (b.done) return false;
  const full = LN_SPEED * dt, x1 = b.x, y1 = b.y, seg = Math.min(full, LN_RANGE - b.dist);
  let nx = x1 + b.dx * seg, ny = y1 + b.dy * seg;
  const f = htClip(x1, y1, nx, ny);
  if (f < 1) { nx = x1 + (nx - x1) * f; ny = y1 + (ny - y1) * f; } // chỉ xét tới đúng điểm chạm tường
  const wc = bwCut(room, b.o.i, x1, y1, x1, y1, nx, ny);           // Khí Tường: cắt đường bay tại mặt tường (cả hai chiều)
  if (wc) { nx = wc.x; ny = wc.y; }
  const sl = Math.hypot(nx - x1, ny - y1);                           // độ dài đoạn thực sự đi trong bước này
  const at = u => room.simT - STEP * (1 - u * sl / full);            // thời điểm (đồng hồ mô phỏng) ứng với tỉ lệ u (0..1) trên đoạn đó
  let hq = null, ht = 2;
  for (const q of room.players) { // người trúng đầu tiên trên đoạn đường (đã cắt tại tường / tầm / Khí Tường)
    if (q === b.o || q.dead || !bwSame(room, x1, y1, q)) continue;
    const t = hlHitT(x1, y1, nx, ny, q.x, q.y, R + LN_HIT);
    if (t >= 0 && t < ht) { ht = t; hq = q; }
  }
  if (hq) {
    b.x = x1 + (nx - x1) * ht; b.y = y1 + (ny - y1) * ht; b.dist += sl * ht;
    return lnBoom(room, b, at(ht), 'hit', x1, y1);
  }
  b.x = nx; b.y = ny; b.dist += sl;
  if (wc) return lnBoom(room, b, at(1), 'wall', x1, y1);            // nổ ngay tại mặt Khí Tường (cùng phía với người bắn)
  if (f < 1) return lnBoom(room, b, at(1), 'wall', x1, y1);
  if (b.dist >= LN_RANGE - 1e-6) return lnBoom(room, b, at(1), 'range', x1, y1);
  return true;
}
// Vụ nổ: gỡ nụ sen trước (done), tạo bản ghi vụ nổ, rồi gây sát thương + đẩy lùi MỘT lần. Luôn trả về false (nụ sen không còn bay).
function lnBoom(room, b, t, why, ox, oy) {
  b.done = true;
  if (ox === undefined) { ox = b.x; oy = b.y; } // (ox, oy) = điểm xuất phát của vụ nổ (cùng phía tường với người bắn)
  const owner = b.o, l = { id: b.id, o: owner.i, x: b.x, y: b.y, a: b.a, t0: t, why, x0: b.x0, y0: b.y0, tl: b.t0, left: LN_ANIM_STEPS, seeded: false, hit: new Set() };
  room.lotus.push(l);
  if (room.rk && room.rk.phase !== 'round') return false; // Ranked ngoài vòng đấu: chỉ hiệu ứng
  const fe = thBegin(room, owner, 'honglien'); // cả vụ nổ (mọi mục tiêu) = một sự kiện
  for (const q of room.players) {
    if (q === owner || q.dead || l.hit.has(q) || !bwSame(room, ox, oy, q)) continue;
    if (Math.hypot(q.x - l.x, q.y - l.y) > LN_R + R) continue;
    l.hit.add(q);                                            // đánh dấu trước khi gây sát thương: mỗi người chỉ một lần cho mỗi vụ nổ
    const r = dmg(room, q, LN_DMG, 'ln', owner, fe);
    if (r === true && !q.dead) {                             // đẩy lùi khỏi tâm vụ nổ (bị Khí Thuẫn chặn thì khiên đã tự đẩy, không đẩy thêm)
      let dx = q.x - l.x, dy = q.y - l.y, d = Math.hypot(dx, dy);
      if (d < 1) { dx = b.dx; dy = b.dy; d = 1; }
      q.kb = { dx: dx / d, dy: dy / d, n: 0, d: LN_KB, s: LN_KB_STEPS };
      q.dash = null; q.tp = null; q.ttAim = false;
    }
  }
  thEnd(room, fe);
  bwAoe(room, owner, ox, oy, l.x, l.y, LN_R, LN_DMG, 'honglien'); // Khí Tường: SAU khi xét người; vụ nổ chạm tường của đối phương thì tường chịu sát thương (một lần)
  return false;
}
// Mỗi bước: hết hoạt ảnh thì sinh đúng LN_SEED_N Hỏa Chủng (một lần duy nhất cho mỗi vụ nổ); bản ghi được giữ LN_LINGER ms để client vẽ nốt.
function lnStep(room) {
  if (!room.lotus.length) return;
  for (const l of room.lotus) {
    if (l.seeded || --l.left > 0) continue;
    l.seeded = true;                                         // đặt cờ trước khi sinh: không thể sinh trùng
    if (room.rk && room.rk.phase !== 'round') continue;
    for (let i = 0; i < LN_SEED_N; i++) {
      const a = l.a + i * 2 * Math.PI / LN_SEED_N;
      fsSpawn(room, Math.max(R, Math.min(W - R, l.x + Math.cos(a) * LN_SEED_DIST)), Math.max(R, Math.min(H - R, l.y + Math.sin(a) * LN_SEED_DIST)), { owner: l.o, life: LN_SEED_MS, src: 'ln' });
    }
  }
  room.lotus = room.lotus.filter(l => room.simT - l.t0 < LN_LINGER);
}
// ---- Lôi Cầu ----
// Cầu mới: sinh ngay tại người tung (cùng phía tường với người tung), bay theo hướng ngắm vừa nhận.
function lcCast(room, p) {
  room.orbs.push({ id: room.nextId++, o: p, x: p.x, y: p.y, x0: p.x, y0: p.y, dx: p.dx, dy: p.dy, a: Math.atan2(p.dy, p.dx), t0: room.simT, age: 0, win: true, ex: -1, te: 0, r: LC_R0, tk: [0, 0], wt: 0, e: null });
}
// Lệnh 'skill' của ô Lôi Cầu (đã qua kiểm tra chết / băng / choáng / hồi chiêu / Khu an toàn): đang trong 2 giây đầu của một cầu thì là KÍCH HOẠT LẠI, ngược lại là phóng cầu mới.
function lcPress(room, p, m) {
  if (p.dead) return;
  const b = room.orbs.find(o => o.o === p && o.win);
  if (b) { if (b.age < LC_WIN_STEPS && b.ex < 0) lcReact(room, p, b); return; }
  if (room.orbs.some(o => o.o === p)) return; // mỗi người tối đa một cầu (hồi chiêu vốn đã bảo đảm)
  setAim(p, m);
  lcCast(room, p);
}
// Kích hoạt lại: b.ex đặt TRƯỚC khi gây sát thương (cờ chặn lần hai), rồi nổ + sóng xung kích đúng một lần, hồi chiêu bắt đầu tính từ đây.
function lcReact(room, p, b) {
  b.win = false; b.ex = 0; b.te = room.simT;
  p.cdAt.loicau = Date.now() + LC_CD;
  const hits = [], R0 = b.r; // bán kính lúc bấm (chưa nở)
  for (const q of room.players) if (q !== p && !q.dead && bwSame(room, b.x, b.y, q) && Math.hypot(q.x - b.x, q.y - b.y) <= R0 + R) hits.push(q);
  for (const q of hits) seHit(room, q, LC_BURST, 'lcb', p, 'loicau');      // nổ: một lần, mỗi người một lần (chỉ cộng 1 tầng Tĩnh Điện, không hiệu ứng thêm)
  bwAoe(room, p, b.x, b.y, b.x, b.y, R0, LC_BURST, 'loicau');              // Khí Tường: SAU khi xét người
  for (const q of room.players) if (q !== p && !q.dead) seDetonate(room, q, p, 'loicau'); // sóng xung kích: toàn bản đồ, một lần = kích nổ Tĩnh Điện (thay 2 sát thương cũ)
  room.lcFx.push({ id: room.nextId++, k: 0, o: p.i, x: b.x, y: b.y, t: room.simT }, { id: room.nextId++, k: 1, o: p.i, x: b.x, y: b.y, t: room.simT });
}
// Gỡ cầu (trả về false để bộ lọc loại khỏi danh sách). Chưa kích hoạt lại mà cầu mất đi thì hồi chiêu bắt đầu từ lúc này.
function lcEnd(room, b, why) {
  b.e = [room.simT, b.x, b.y, why]; room.orbEnd.push(b);
  if (b.win) { b.win = false; b.o.cdAt.loicau = Date.now() + LC_CD; }
  return false;
}
// Một bước của một cầu: bay -> nở -> nhịp sát thương. Trả về false khi cầu đã mất.
function lcTick(room, b, dt) {
  const v = (b.age < LC_FAST_STEPS ? LC_V1 : LC_V2) * dt, x1 = b.x, y1 = b.y, owner = b.o;
  let nx = x1 + b.dx * v, ny = y1 + b.dy * v;
  let f = 1; // chạm mặt trong của tường khi LÕI (bán kính LC_CORE) chạm; chỉ chặn khi đang đi về phía tường
  const lo = HT_WALL + LC_CORE;
  const side = (a, bb, l, h) => { if (bb <= l && bb < a) f = Math.min(f, (a - l) / (a - bb)); else if (bb >= h && bb > a) f = Math.min(f, (h - a) / (bb - a)); };
  side(x1, nx, lo, W - lo); side(y1, ny, lo, H - lo);
  f = Math.max(0, f);
  if (f < 1) { nx = x1 + (nx - x1) * f; ny = y1 + (ny - y1) * f; }
  { const g = obClip(x1, y1, nx, ny, LC_CORE); if (g < 1) { nx = x1 + (nx - x1) * g; ny = y1 + (ny - y1) * g; f = g; } } // vật cản: lõi cầu chạm vật cản thì như chạm tường
  const wc = bwCut(room, owner.i, x1, y1, x1, y1, nx, ny); // Khí Tường: cắt đường bay tại mặt tường
  if (wc) { nx = wc.x; ny = wc.y; }
  b.x = nx; b.y = ny; b.age++;
  if (wc) { bwHurt(room, wc.b, bwAmt(room, owner, LC_WALL_DMG, 'loicau'), owner, wc.x, wc.y); return lcEnd(room, b, 'wall'); }
  if (f < 1) return lcEnd(room, b, 'wall');
  if (b.age >= LC_LIFE_STEPS) return lcEnd(room, b, 'life');
  if (b.win && b.age >= LC_WIN_STEPS) { b.win = false; owner.cdAt.loicau = Date.now() + LC_CD; } // hết 2 giây mà không bấm lại: hồi chiêu bắt đầu
  if (b.ex >= 0 && b.ex < LC_EXP_STEPS) { b.ex++; b.r = LC_R0 + (LC_R1 - LC_R0) * b.ex / LC_EXP_STEPS; } // đang nở (đúng 75 bước = 1,25 giây)
  for (let i = 0; i < b.tk.length; i++) if (b.tk[i] > 0) b.tk[i]--; // đồng hồ nhịp từng đối thủ chạy mọi bước
  if (b.wt > 0) b.wt--;
  if (room.rk && room.rk.phase !== 'round') return true; // Ranked ngoài vòng đấu: chỉ hiệu ứng
  for (const q of room.players) {
    if (q === owner || q.dead || b.tk[q.i] > 0 || !bwSame(room, b.x, b.y, q) || Math.hypot(q.x - b.x, q.y - b.y) > b.r + R) continue;
    const r = dmg(room, q, LC_DPS, 'lc', owner);
    if (r !== false) { b.tk[q.i] = LC_TICK_STEPS; if (r === true) seApply(room, q, owner, 'loicau'); } // một nhịp (+1 tầng Tĩnh Điện nếu trúng thật), rồi phải đợi đủ 0,5 giây
  }
  if (b.wt <= 0) { b.wt = LC_TICK_STEPS; bwAoe(room, owner, b.x, b.y, b.x, b.y, b.r, LC_DPS, 'loicau'); } // Khí Tường của đối phương trong vùng: chịu sát thương mỗi nhịp như vùng độc
  return true;
}
function lcStep(room) {
  if (room.orbs.length) { const dt = STEP / 1000; room.orbs = room.orbs.filter(b => lcTick(room, b, dt)); }
  if (room.orbEnd.length) room.orbEnd = room.orbEnd.filter(b => room.simT - b.e[0] < LC_LINGER);
  if (room.lcFx.length) room.lcFx = room.lcFx.filter(e => room.simT - e.t < LC_LINGER);
}
const lcWinMs = (room, p) => { const b = room.orbs.find(o => o.o === p && o.win && o.ex < 0); return b ? Math.max(0, Math.round((LC_WIN_STEPS - b.age) * STEP)) : 0; };
const lcPack = b => [b.id, b.o.i, +b.x0.toFixed(1), +b.y0.toFixed(1), +b.a.toFixed(4), +b.t0.toFixed(1), b.ex >= 0 ? +b.te.toFixed(1) : 0, b.e ? [+b.e[0].toFixed(1), +b.e[1].toFixed(1), +b.e[2].toFixed(1), b.e[3]] : 0];
// ---- Chu Tước Chân Thân ----
// Thả các hạt còn đang bị hút: về trạng thái bình thường tại vị trí hiện tại (hạn còn lại giữ nguyên, client nhận hạn mới qua s.life).
function ctRelease(room, p) {
  for (const s of room.seeds) {
    if (s.pull !== p.i) continue;
    delete s.pull;
    s.life = (room.simT - s.t0) + s.left * STEP;
    room.players.forEach(q => { s.armed[q.i] = Math.hypot(q.x - s.x, q.y - s.y) > FS_TOUCH + R; }); // ai đang đứng sẵn trong vùng chạm phải bước ra trước (không nổ ngay)
  }
}
// Kết thúc trạng thái niệm (hủy / ngắt / đã phóng): luôn thả hạt còn dang dở; hạt đã hấp thụ KHÔNG hoàn lại. Gọi nhiều lần vô hại.
function ctStop(room, p) {
  if (!p.ct) return;
  ctRelease(room, p);
  p.ct = null;
}
function ctStart(room, p, m, now) {
  const i = m.i | 0;
  if (p.dead || p.ct || p.sk[i] !== 'chutuoc' || now < (p.cdAt.chutuoc || 0) || p.dash || p.tp || p.kb || p.ttAim || p.pdc || p.thc) return;
  if (room.rk && room.rk.phase !== 'round') return;
  p.cdAt.chutuoc = now + CT_CD;                        // hồi chiêu tính NGAY, kể cả hủy / bị ngắt
  p.mx = p.my = 0; p.next = null; p.inAt = now;        // đứng yên
  let dx = +m.ax, dy = +m.ay, n = Math.hypot(dx, dy);
  if (!(n >= 0.01)) { dx = p.dx; dy = p.dy; n = Math.hypot(dx, dy) || 1; }
  p.ct = { ph: 0, left: CT_CAST_STEPS, n: 0, dx: dx / n, dy: dy / n, at: now, fq: null, zt: 0 };
}
// Lệnh trong lúc niệm: 'aim' (giữ liên lạc + hướng), 'x' (hủy), 'fire' (thả tay)
function ctMsg(room, p, m, now) {
  const c = p.ct; if (!c) return;
  if (m.op === 'x') return ctStop(room, p);
  const x = +m.ax, y = +m.ay, n = Math.hypot(x, y);
  if (Number.isFinite(n) && n >= 0.01) { c.dx = x / n; c.dy = y / n; }
  c.at = now;
  if (m.op !== 'fire') return;
  if (c.ph === 1) ctLaunch(room, p, c.dx, c.dy);
  else if (c.left <= CT_FIRE_EARLY_STEPS) c.fq = { dx: c.dx, dy: c.dy };   // lệnh thả đến sớm vài bước (trễ mạng): phóng đúng lúc niệm xong
  else ctStop(room, p);                                                  // thả khi chưa niệm xong = hủy
}
function ctLaunch(room, p, dx, dy) {
  const c = p.ct; if (!c || c.ph !== 1 || p.dead) return;
  const n = c.n, d = Math.hypot(dx, dy) || 1; dx /= d; dy /= d;
  ctStop(room, p);                                     // gỡ trạng thái trước: một lần niệm chỉ phóng được một đạn
  const off = (R + 10) * htClip(p.x, p.y, p.x + dx * (R + 10), p.y + dy * (R + 10)); // đứng sát tường mà bắn vào tường: không sinh đạn bên kia tường
  const x = p.x + dx * off, y = p.y + dy * off;
  if (bwLaunch(room, p, x, y, CT_HIT_DMG, 'chutuoc')) return; // Khí Tường: chỗ sinh đạn nằm bên kia tường
  room.proj.push({ k: 'ct', id: room.nextId++, o: p, x, y, x0: x, y0: y, dx, dy, a: Math.atan2(dy, dx), age: 0, t0: room.simT, n, done: false });
}
// Trận pháp (đang hiện dưới chân khi niệm / chờ phóng) gây CT_FORM_DMG mỗi CT_FORM_TICK_STEPS bước lên mọi đối thủ trong phạm vi (cùng quy tắc vùng sát thương khác: tâm cách <= bán kính + R, cùng phía Khí Tường). Mỗi nhịp = một sự kiện Hỏa (thBegin / thEnd) nên cũng gây cháy như mọi sát thương Hỏa.
function ctFormStep(room, p, c) {
  if (++c.zt < CT_FORM_TICK_STEPS) return;
  c.zt = 0;
  const u = c.ph === 1 ? 1 : 1 - c.left / CT_CAST_STEPS, rad = CT_FORM_R * (CT_FORM_MIN + (1 - CT_FORM_MIN) * u);
  const fe = thBegin(room, p, 'chutuoc');
  for (const q of room.players) if (q !== p && !q.dead && bwSame(room, p.x, p.y, q) && Math.hypot(q.x - p.x, q.y - p.y) <= rad + R) dmg(room, q, CT_FORM_DMG, 'ctz', p, fe);
  thEnd(room, fe);
}
// Mỗi bước (trước fsStep): kiểm tra ngắt, hút hạt, đếm niệm, phóng nếu lệnh thả đã xếp hàng
function ctStep(room, p) {
  const c = p.ct; if (!c) return;
  const now = Date.now(), live = !(room.rk && room.rk.phase !== 'round');
  if (p.dead || !live || p.kb || now < p.frozen || stunLeft(p, now) || p.dash || p.tp || now - c.at > CT_AIM_TIMEOUT) return ctStop(room, p);
  ctFormStep(room, p, c);                              // trận pháp gây sát thương (cả lúc niệm lẫn lúc chờ phóng)
  if (c.ph === 1) return;
  const mv = CT_SEED_SPEED * STEP / 1000;
  for (const s of room.seeds.slice()) {
    if (s.o !== p.i) continue;                         // chỉ hạt của chính mình
    s.pull = p.i;
    const dx = p.x - s.x, dy = p.y - s.y, d = Math.hypot(dx, dy);
    if (d <= Math.max(mv, CT_ABSORB_R)) { if (fsRemove(room, s, 'absorb', p.i)) c.n++; continue; } // tới nơi: hấp thụ ngay (fsRemove: đúng một lần cho mỗi hạt)
    s.x += dx / d * mv; s.y += dy / d * mv;
  }
  if (--c.left > 0) return;
  c.left = 0; c.ph = 1;                                // hết niệm: ngừng hút ngay
  ctRelease(room, p);
  if (c.fq) ctLaunch(room, p, c.fq.dx, c.fq.dy);
}
// Một bước bay của Chu Tước; false khi đã nổ. b.done chặn mọi xử lý lần hai.
function ctFly(room, b, dt) {
  if (b.done) return false;
  const full = CT_SPEED * (b.sm || 1) * dt, x1 = b.x, y1 = b.y;
  let nx = x1 + b.dx * full, ny = y1 + b.dy * full;
  const f = htClip(x1, y1, nx, ny);
  if (f < 1) { nx = x1 + (nx - x1) * f; ny = y1 + (ny - y1) * f; }
  const wc = bwCut(room, b.o.i, x1, y1, x1, y1, nx, ny);           // Khí Tường: cắt đường bay tại mặt tường (cả hai chiều)
  if (wc) { nx = wc.x; ny = wc.y; }
  b.age++;
  const sl = Math.hypot(nx - x1, ny - y1), at = u => room.simT - STEP * (1 - u * sl / full);
  let hq = null, ht = 2;
  for (const q of room.players) {                      // người trúng đầu tiên trên đoạn đường (đã cắt tại tường / Khí Tường)
    if (q === b.o || q.dead || !bwSame(room, x1, y1, q)) continue;
    const t = hlHitT(x1, y1, nx, ny, q.x, q.y, R + CT_HIT);
    if (t >= 0 && t < ht) { ht = t; hq = q; }
  }
  if (hq) { b.x = x1 + (nx - x1) * ht; b.y = y1 + (ny - y1) * ht; return ctBoom(room, b, at(ht), 'hit', hq, x1, y1); }
  b.x = nx; b.y = ny;
  if (wc) return ctBoom(room, b, at(1), 'wall', null, x1, y1, wc.b);   // trúng Khí Tường: chịu sát thương trực tiếp rồi nổ tại mặt tường
  if (f < 1) return ctBoom(room, b, at(1), 'wall', null, x1, y1);
  if (b.age >= CT_LIFE_STEPS) return ctBoom(room, b, room.simT, 'wall', null, x1, y1);
  return true;
}
// Va chạm + vụ nổ: gỡ đạn trước (done), ghi vụ nổ cho client, rồi (1) sát thương trực tiếp nếu trúng người, (2) sát thương nổ: hai sự kiện tách biệt. Luôn trả về false.
function ctBoom(room, b, t, why, hq, ox, oy, wb) {
  b.done = true;
  if (ox === undefined) { ox = b.x; oy = b.y; } // (ox, oy) = điểm xuất phát của vụ nổ (cùng phía tường với người bắn)
  const owner = b.o, e = { id: b.id, o: owner.i, x: b.x, y: b.y, a: b.a, t0: t, why, x0: b.x0, y0: b.y0, tl: b.t0, n: b.n, sm: b.sm || 1, hit: new Set() };
  room.cboom.push(e);
  if (room.rk && room.rk.phase !== 'round') return false;   // Ranked ngoài vòng đấu: chỉ hiệu ứng
  if (wb) bwHurt(room, wb, bwAmt(room, owner, CT_HIT_DMG, 'chutuoc'), owner, e.x, e.y); // Khí Tường bị Chu Tước đâm trúng: sát thương trực tiếp (một lần)
  if (hq && !hq.dead) { const fe = thBegin(room, owner, 'chutuoc'); dmg(room, hq, CT_HIT_DMG, 'ct', owner, fe); thEnd(room, fe); }
  const boom = CT_SEED_DMG * b.n;
  if (boom > 0) {                                           // 0 hạt = 0 sát thương
    const fe = thBegin(room, owner, 'chutuoc');
    for (const q of room.players) {
      if (q === owner || q.dead || e.hit.has(q) || !bwSame(room, ox, oy, q)) continue;
      if (Math.hypot(q.x - e.x, q.y - e.y) > CT_R + R) continue;
      e.hit.add(q);                                         // đánh dấu trước khi gây sát thương: mỗi người đúng một lần
      dmg(room, q, boom, 'ctb', owner, fe);
    }
    thEnd(room, fe);
    bwAoe(room, owner, ox, oy, e.x, e.y, CT_R, boom, 'chutuoc'); // sau khi xét người: vụ nổ chạm Khí Tường của đối phương thì tường chịu sát thương nổ (một lần)
  }
  return false;
}
// ---- Phượng Dực Thiển ----
function pdStop(room, p, quiet) {
  const had = p.pd; p.pd = null; removeFx(p, 'phuong_duc');
  if (had && !quiet) room.pdFx.push({ id: room.nextId++, k: 2, o: p.i, x: p.x, y: p.y, t: room.simT }); // cánh tan biến (chỉ khi hết hạn tự nhiên)
}
function pdSync(room, p, now) {
  if (!p.pd) return;
  const e = p.fx.find(e => e.id === 'phuong_duc');
  if (!e) { p.pd = null; return; }   // hiệu ứng bị gỡ (chết / hồi sinh): kỹ năng kết thúc, không để sót
  e.end = now + p.pd.left * STEP;
}
function pdBurst(room, p) {            // nổ tròn nhỏ quanh người: sát thương + đẩy lùi ngắn, không choáng
  room.pdFx.push({ id: room.nextId++, k: 0, o: p.i, x: p.x, y: p.y, t: room.simT });
  const fe = thBegin(room, p, 'phuongduc'); // cả vụ nổ (mọi mục tiêu) = một sự kiện
  for (const q of room.players) {
    if (q === p || q.dead || !bwSame(room, p.x, p.y, q)) continue;
    let dx = q.x - p.x, dy = q.y - p.y, d = Math.hypot(dx, dy);
    if (d > PD_EXP_R + R) continue;
    const r = dmg(room, q, PD_EXP_DMG, 'pd', p, fe);
    if (r === true && !q.dead) {       // bị Khí Thuẫn chặn thì khiên đã tự đẩy, không đẩy thêm
      if (d < 1) { dx = p.dx; dy = p.dy; d = Math.hypot(dx, dy) || 1; }
      q.kb = { dx: dx / d, dy: dy / d, n: 0, d: PD_EXP_KB, s: PD_EXP_KB_STEPS };
      q.dash = null; q.tp = null; q.ttAim = false;
    }
  }
  thEnd(room, fe);
  bwAoe(room, p, p.x, p.y, p.x, p.y, PD_EXP_R, PD_EXP_DMG, 'phuongduc'); // Khí Tường: sau khi xét người; vụ nổ chạm tường của đối phương thì tường chịu sát thương (một lần)
}
function pdAddTrail(room, p, x, y, k) {   // k 0 = mảng lớn, 1 = đốm nhỏ; armed: người đang đứng sẵn trong vùng lúc sinh (ví dụ đang va chạm với chủ) chỉ chịu sát thương sau khi đã ra ngoài rồi vào lại
  const r = k ? PD_FLAME_R : PD_TRAIL_R;
  room.trails.push({ id: room.nextId++, o: p.i, x, y, k, t0: room.simT, left: Math.round(PD_TRAIL_MS / STEP), armed: room.players.map(q => Math.hypot(q.x - x, q.y - y) > r) });
}
function pdStep(room, p) {
  const now = Date.now(), live = !(room.rk && room.rk.phase !== 'round');
  if (p.pdc) {                                    // đang niệm: bị choáng / băng / đẩy lùi / chết / hết vòng thì hủy, không tính hồi chiêu
    if (p.dead || !live || p.kb || now < p.frozen || stunLeft(p, now)) p.pdc = null;
    else if (--p.pdc.left <= 0) {
      p.pdc = null;
      p.cdAt.phuongduc = now + PD_CD;             // hồi chiêu bắt đầu khi niệm xong
      pdBurst(room, p);
      if (!p.dead) {
        applyFx(room, p, 'phuong_duc');
        p.pd = { left: Math.round(PD_MS / STEP), heal: PD_HEAL_STEPS, acc: 0, lx: p.x, ly: p.y, tj: p.tj | 0, touch: room.players.map(q => q !== p && !q.dead && Math.hypot(q.x - p.x, q.y - p.y) <= PD_HIT_DIST) };
        pdSync(room, p, now);
      }
    }
    return;
  }
  const t = p.pd; if (!t) return;
  if (p.dead || !live) return pdStop(room, p, true);   // chết / hết vòng: hủy ngay, gỡ tốc độ, không để sót
  t.left--;
  pdSync(room, p, now);
  // Vệt lửa gồm hai lớp, đều dùng chung danh sách room.trails (k = loại):
  //  k 0: mảng lửa lớn cứ PD_SPACING đơn vị di chuyển thật (đi bộ, lướt, bị đẩy) một mảng, mỗi mảng sinh đúng MỘT Hỏa Chủng;
  //  k 1: đốm lửa nhỏ liên tục khi di chuyển (cứ PD_FLAME_SPACING đơn vị một đốm, đốm đầu tiên xuất hiện ngay, không trễ); đứng yên thì chỉ có MỘT đốm ngay chỗ đứng, không cộng dồn.
  // Dịch chuyển không tính là di chuyển: đặt lại mốc (mảng lớn tính lại từ 0; đốm nhỏ xuất hiện ngay tại điểm đến).
  const d = Math.hypot(p.x - t.lx, p.y - t.ly), tele = (p.tj | 0) !== t.tj;
  if (tele) { t.tj = p.tj | 0; t.acc = 0; t.fx = null; }
  else if (d > 0) {
    const ux = (p.x - t.lx) / d, uy = (p.y - t.ly) / d;
    t.acc += d;
    while (t.acc >= PD_SPACING) {
      t.acc -= PD_SPACING;
      const x = p.x - ux * t.acc, y = p.y - uy * t.acc;   // điểm chạm mốc nằm trên đoạn vừa đi
      pdAddTrail(room, p, x, y, 0);
      fsSpawn(room, x, y, { owner: p.i, src: 'pd' });     // đúng MỘT Hỏa Chủng, vòng đời chung 10 giây, độc lập với mảng lửa
    }
  }
  if (t.fx == null) pdAddTrail(room, p, p.x, p.y, 1), t.fx = p.x, t.fy = p.y;   // vừa kích hoạt / vừa dịch chuyển: đốm ngay chỗ đang đứng
  else {
    let fd = Math.hypot(p.x - t.fx, p.y - t.fy);
    if (d > 0.01) {                                  // đang di chuyển: nối tiếp đốm dọc đường đi, mỗi PD_FLAME_SPACING một đốm
      while (fd >= PD_FLAME_SPACING) {
        const k = PD_FLAME_SPACING / fd; t.fx += (p.x - t.fx) * k; t.fy += (p.y - t.fy) * k;
        pdAddTrail(room, p, t.fx, t.fy, 1); fd = Math.hypot(p.x - t.fx, p.y - t.fy);
      }
    } else if (fd > 8) { pdAddTrail(room, p, p.x, p.y, 1); t.fx = p.x; t.fy = p.y; }   // vừa dừng: một đốm ngay chỗ đứng (lần sau fd = 0 nên không cộng dồn)
  }
  t.lx = p.x; t.ly = p.y;

  // Va chạm trực tiếp: xuyên qua được; chỉ gây sát thương ở thời điểm bắt đầu tiếp xúc
  for (const q of room.players) {
    if (q === p) continue;
    const touching = !q.dead && bwSame(room, p.x, p.y, q) && Math.hypot(q.x - p.x, q.y - p.y) <= PD_HIT_DIST;
    if (touching && !t.touch[q.i]) {
      t.touch[q.i] = true;
      const fe = thBegin(room, p, 'phuongduc'), hr = dmg(room, q, PD_HIT_DMG, 'pdh', p, fe); thEnd(room, fe); // mỗi lần bắt đầu tiếp xúc = một sự kiện
      if (hr !== false) room.pdFx.push({ id: room.nextId++, k: 1, o: p.i, x: (p.x + q.x) / 2, y: (p.y + q.y) / 2, t: room.simT });
    } else if (!touching) t.touch[q.i] = false;
  }
  if (--t.heal <= 0) { t.heal = PD_HEAL_STEPS; heal(room, p, PD_HEAL, 'pd'); }   // heal() không vượt MAXHP; vẫn hồi khi bị đánh
  if (t.left <= 0) pdStop(room, p, false);
}
function ptStep(room) {                // vệt lửa: hết hạn thì gỡ (cũ nhất trước); đối thủ đứng lên chịu PD_TRAIL_DMG, tối đa một lần mỗi PD_TICK_MS cho mỗi cặp (chủ, nạn nhân)
  if (room.rk && room.rk.phase !== 'round') return;
  room.trails = room.trails.filter(s => --s.left > 0);
  for (const s of room.trails) for (const q of room.players) if (!s.armed[q.i] && Math.hypot(q.x - s.x, q.y - s.y) > (s.k ? PD_FLAME_R : PD_TRAIL_R)) s.armed[q.i] = true;   // đã ra khỏi mảng: từ nay mới tính
  for (const q of room.players) {
    if (q.dead) continue;
    q.ptAt = q.ptAt || [0, 0];
    for (let o = 0; o < room.players.length; o++) {
      if (o === q.i || room.steps < q.ptAt[o]) continue;
      if (!room.trails.some(s => s.o === o && bwSame(room, s.x, s.y, q) && Math.hypot(q.x - s.x, q.y - s.y) <= (s.k ? PD_FLAME_R : PD_TRAIL_R) && s.armed[q.i])) continue;
      q.ptAt[o] = room.steps + PD_TICK_STEPS;   // đếm theo bước nguyên: đúng 30 bước = 0,5 giây, không lệch số thực
      const own = room.players[o], fe = thBegin(room, own, 'phuongduc'); dmg(room, q, PD_TRAIL_DMG, 'pdt', own, fe); thEnd(room, fe); // mỗi nhịp sát thương vệt lửa = một sự kiện
    }
  }
  for (const b of room.walls.slice()) {   // Khí Tường: vệt lửa của đối phương (tâm vệt nằm ngoài tường) chạm tường thì tường chịu sát thương, tối đa một lần mỗi PD_TICK_MS cho mỗi chủ vệt
    for (const own of room.players) {
      if (own.i === b.o || (b.tk[own.i] || 0) > room.steps) continue;
      const s = room.trails.find(s => s.o === own.i && Math.hypot(s.x - b.x, s.y - b.y) >= BW_R && Math.hypot(s.x - b.x, s.y - b.y) <= (s.k ? PD_FLAME_R : PD_TRAIL_R) + BW_R);
      if (!s) continue;
      b.tk[own.i] = room.steps + PD_TICK_STEPS;
      bwHurt(room, b, bwAmt(room, own, PD_TRAIL_DMG, 'phuongduc'), own, s.x, s.y);
    }
  }
}
// ---- Hiệu ứng cháy (xem khối HIỆU ỨNG CHÁY ở đầu file) ----
function burnApply(p) { // làm mới thời gian tồn tại, giữ nguyên nhịp đang chạy
  if (p.dead) return;
  if (p.burn) p.burn.left = BURN_STEPS; else p.burn = { left: BURN_STEPS, tk: 0 };
}
function burnStop(p) { p.burn = null; removeFx(p, 'burn'); }
function burnStep(room, p, now) { // mỗi bước, TRƯỚC tickFx (kéo hạn icon theo bước như thSync)
  const b = p.burn; if (!b) return;
  if (p.dead || (room.rk && room.rk.phase !== 'round')) return burnStop(p);
  b.left--;
  if (++b.tk >= BURN_TICK_STEPS) { b.tk = 0; dmg(room, p, BURN_DMG, 'burn'); } // không src / fe: cố định BURN_DMG, không tự gây lại cháy
  if (p.burn !== b) return;                                                    // hạ gục: dmg() đã gỡ trạng thái
  if (b.left <= 0) return burnStop(p);
  thFxSync(room, p, 'burn', b.left, now);
}
// ---- Thái Hư Thiên Phượng Ấn ----
// Trạng thái: p.thc = { left } (đang niệm, bước còn lại); p.th = { left: bước Thiên Phượng còn lại, n: số tầng Thiên Hỏa, sl: bước còn lại của các tầng } (null = không có gì).
// Mở sự kiện sát thương Hỏa cho người gây sát thương src bằng kỹ năng sid. Trả về null (không làm gì thêm) nếu sid không thuộc nhánh Hỏa hoặc src không có trạng thái Thái Hư.
// Chủ không có Thái Hư (hoặc đã chết): vẫn trả về sự kiện Hỏa (để dmg() biết đây là sát thương Hỏa và gây cháy) nhưng th = null: mul = 1, thEnd không làm gì (không tầng, không hồi máu).
function thBegin(room, src, sid) {
  if (!src || !FIRE_SKILLS.has(sid)) return null;
  const t = src.th;
  if (!t || src.dead) return { src, th: null, active: false, mul: 1, dealt: 0, hits: 0, first: null, done: false };
  const active = t.left > 0, n = t.sl > 0 ? t.n : 0;
  return { src, th: t, active, mul: 1 + (active ? TH_DMG_BONUS : 0) + n * TH_STACK_BONUS, dealt: 0, hits: 0, first: null, done: false };
}
// Đóng sự kiện: đúng một lần (fe.done). Không có mục tiêu nào bị trúng thật thì không có gì xảy ra.
function thEnd(room, fe) {
  if (!fe || fe.done) return;
  fe.done = true;
  const src = fe.src, t = src.th;
  if (!fe.hits || !fe.th || t !== fe.th || src.dead) return;   // không có Thái Hư / trạng thái đã đổi (chết / hồi sinh): bỏ qua
  if (t.n >= TH_STACK_MAX) {                         // đủ tầng: tiêu hết + nổ đúng một lần lên mục tiêu trúng đầu tiên
    t.n = 0; t.sl = 0;
    const q = fe.first;
    room.thFx.push({ id: room.nextId++, k: 1, o: src.i, x: q.x, y: q.y, t: room.simT });
    if (!q.dead) { if (!TH_BOOM_SCALED) fe.mul = 1; dmg(room, q, TH_BOOM_DMG, 'thb', src, fe); }
  } else if (fe.active) {                            // +1 tầng, làm mới mọi tầng, kéo dài Thiên Phượng
    t.n++; t.sl = TH_STACK_STEPS; t.left += TH_EXT_STEPS;
  }
  if (fe.active && TH_LIFESTEAL > 0 && !src.dead) heal(room, src, Math.round(fe.dealt * TH_LIFESTEAL), 'th');
  thSync(room, src, Date.now());
  if (t.left <= 0 && t.n <= 0) thStop(src);          // hết cả Thiên Phượng lẫn tầng (vừa nổ 10 tầng sau khi Thiên Phượng đã tan): dọn ngay
}
// Kéo hạn của hai hiệu ứng hiển thị theo bộ đếm bước (Ranked tạm dừng thì đồng hồ máy chạy tiếp nhưng bước thì không); gọi TRƯỚC tickFx mỗi bước và sau khi trạng thái đổi
function thFxSync(room, p, id, steps, now) {
  if (steps <= 0) return removeFx(p, id);
  const ms = steps * STEP;
  let e = p.fx.find(e => e.id === id);
  if (!e) { applyFx(room, p, id, { dur: ms }); e = p.fx.find(e => e.id === id); if (!e) return; }
  e.end = now + ms; if (e.dur < ms) e.dur = ms;
}
function thSync(room, p, now) {
  const t = p.th; if (!t) return;
  thFxSync(room, p, 'thien_phuong', t.left, now);
  thFxSync(room, p, 'thien_hoa', t.n > 0 ? t.sl : 0, now);
}
function thStop(p) { p.th = null; removeFx(p, 'thien_phuong'); removeFx(p, 'thien_hoa'); }
// Mỗi bước, sau pdStep: niệm, đếm giờ Thiên Phượng + các tầng
function thStep(room, p) {
  const now = Date.now(), live = !(room.rk && room.rk.phase !== 'round');
  if (p.thc) {                                       // đang niệm: bị ngắt thì hủy, không tính hồi chiêu
    if (p.dead || !live || p.kb || now < p.frozen || stunLeft(p, now)) p.thc = null;
    else if (--p.thc.left <= 0) {
      p.thc = null; p.cdAt.thaihu = now + TH_CD;     // hồi chiêu bắt đầu khi niệm xong
      const t = p.th || (p.th = { left: 0, n: 0, sl: 0 });
      t.left = TH_STEPS;
      room.thFx.push({ id: room.nextId++, k: 0, o: p.i, x: p.x, y: p.y, t: room.simT });
    }
  }
  const t = p.th; if (!t) return;
  if (p.dead || !live) return thStop(p);
  if (t.left > 0 && --t.left <= 0) room.thFx.push({ id: room.nextId++, k: 2, o: p.i, x: p.x, y: p.y, t: room.simT }); // Thiên Phượng tan (tầng còn hạn vẫn giữ)
  if (t.sl > 0 && --t.sl <= 0) t.n = 0;
  if (t.left <= 0 && t.n <= 0) return thStop(p);
  thSync(room, p, now);
}
function cast(room, p, id, m) {
  const now = Date.now();
  if (id === 'thunder') {
    const t = thunderAt(p, m);
    room.zones.push({ k: 'thunder', o: p, x: t.x, y: t.y, r: THUNDER_R, end: now + THUNDER_MS, hit: now + THUNDER_DELAY, ox: p.x, oy: p.y });
  } else if (id === 'wind') line(room, p, 350, 90, 12, '#a8e6ff');
  else if (id === 'fireball') hlCast(room, p); // Hỏa Long Đạn
  else if (id === 'honglien') lnCast(room, p); // Hồng Liên Nghiệp Hỏa
  else if (id === 'ice') {
    room.zones.push({ k: 'ice', o: p, x: p.x, y: p.y, r: 150, end: now + 800 });
    room.players.forEach(q => {
      if (q !== p && !q.dead && bwSame(room, p.x, p.y, q) && Math.hypot(q.x - p.x, q.y - p.y) <= 150 + R) {
        q.frozen = now + 3000;
        q.iceFz = q.frozen; // riêng Băng Tỏa: client chỉ vẽ bông tuyết + số giây cho lần đóng băng này
      }
    });
  } else if (id === 'vitality') {
    const h = Math.min(30, MAXHP - p.hp);
    p.hp += h;
    room.ev.push({ x: p.x, y: p.y - R, v: h, c: 'h' });
  } else if (id === 'poison') {
    room.zones.push({ k: 'poison', o: p, x: p.x, y: p.y, r: 120, end: now + 5000, next: now + 500 });
  } else if (id === 'langba') {
    p.dash = null;                               // không bao giờ chạy cùng lúc với Lướt
    p.tp = { pts: tpPath(p, m), n: 0, wait: 1 }; // bước đầu ở bước mô phỏng kế tiếp
  } else if (id === 'kiemanh') {
    kaCast(room, p, now);
  } else if (id === 'khongkiem') {
    kkCast(room, p, now);
  } else if (id === 'huyettien') {
    htCast(room, p);
  } else if (id === 'tuyettan') {
    ttCast(room, p);
  } else if (id === 'tinhvan') {
    tvCast(room, p);
  } else if (id === 'khituong') {
    bwCast(room, p);                              // Nguyên Thủy Khí Tường
  } else if (id === 'khithuan') {
    applyFx(room, p, 'khi_thuan');
  } else if (id === 'cankhon') {
    ckCast(room, p);                              // Càn Khôn Phản Chấn
  } else if (id === 'tamkhi') {
    heal(room, p, QI_HEAL_NOW);                  // hồi ngay (không vượt MAXHP)
    applyFx(room, p, 'qi_drain');                // mất dần HP (debuff): theo dõi riêng
    applyFx(room, p, 'qi_power');                // +50% sát thương 7 giây: theo dõi riêng, áp lại chỉ làm mới thời gian
    room.zones.push({ k: 'qi', o: p, x: p.x, y: p.y, r: 0, end: now + QI_MS }); // chỉ để hai bên cùng thấy hiệu ứng hình ảnh
  }
}

// Bật / tắt chế độ Active. Cả hai chiều đều đặt lại sạch: đầy máu, hết hiệu ứng. Tắt (hoặc hết máu) thì đưa về chỗ cũ.
function setDummy(d, on) {
  d.active = on; d.hp = DUM_HP;
  d.frozen = 0; d.iceFz = 0; d.fx = []; d.burn = null; d.kb = null; d.atkAt = Date.now() + DUM_ATK_MS;
  if (!on) { d.x = d.home.x; d.y = d.home.y; d.dx = -1; d.dy = 0; d.tj = (d.tj | 0) + 1; } // tj: client nhảy thẳng, không trượt
}
// Một bước của hình nộm đang Active: đuổi theo người chơi rồi đánh. Bị đẩy / choáng / đóng băng thì chịu như người thường.
function dummyAct(room, d, now, dt) {
  if (d.kb) return kbStep(d);
  if (stunLeft(d, now) || now < d.frozen) return;
  const t = room.players.find(q => q !== d && !q.dead);
  if (!t) return;                           // người chơi đang chết: đứng chờ
  if (room.leash && Math.hypot(t.x - d.home.x, t.y - d.home.y) > room.leash) return setDummy(d, false); // sảnh: rời sân luyện = dừng luyện
  const dx = t.x - d.x, dy = t.y - d.y, n = Math.hypot(dx, dy);
  if (n >= 1) { d.dx = dx / n; d.dy = dy / n; }
  if (n > DUM_STOP) {
    const k = Math.min(DUM_SPEED * dt, n - DUM_STOP);
    const m = obMove(d.x, d.y, Math.max(R, Math.min(W - R, d.x + d.dx * k)), Math.max(R, Math.min(H - R, d.y + d.dy * k))); d.x = m[0]; d.y = m[1];
  }
  if (Math.hypot(t.x - d.x, t.y - d.y) <= DUM_REACH && now >= d.atkAt) {
    d.atkAt = now + DUM_ATK_MS;
    line(room, d, 75, 44, DUM_DMG, '#ffffff'); // cùng đòn đánh thường của người chơi (đi qua dmg() nên Khí Thuẫn chặn được)
  }
}

// Một bước mô phỏng với thời gian cố định. Chỉ server quyết định vị trí thật.
function step(room) {
  useGrid(room.grid || ARENA_GRID);
  const now = Date.now(), dt = STEP / 1000;
  room.simT += STEP;
  if (room.rk) rkStep(room);
  room.players.forEach(p => { p.bx = p.x; p.by = p.y; }); // vị trí đầu bước: để Khí Tường biết người chơi đi từ phía nào tới
  room.players.forEach(p => {
    pdSync(room, p, now); // Phượng Dực Thiển: như trên
    tvSync(p, now);       // Tinh Vẫn Hỏa: kéo hạn hiệu ứng hiển thị theo bước TRƯỚC khi tickFx xét hết hạn
    thSync(room, p, now); // Thái Hư Thiên Phượng Ấn: như trên
    burnStep(room, p, now); // Hiệu ứng cháy: nhịp mất máu + kéo hạn icon theo bước
    tickFx(room, p, now); // hiệu ứng trạng thái chạy cả lúc bị băng; chết thì đã bị xóa sạch
    if (p.ttAim && (p.dead || p.kb || now < p.frozen || stunLeft(p, now) || now - p.inAt > TT_AIM_TIMEOUT)) p.ttAim = false; // ngắm bị ngắt: không bắn, không hồi chiêu
    if (p.dummy && p.active) return dummyAct(room, p, now, dt);
    if (p.dummy) { // chế độ thường: hình nộm đứng yên; chỉ bị Khí Thuẫn đẩy, hết choáng thì trượt về chỗ cũ
      if (p.kb) kbStep(p);
      else if (!stunLeft(p, now)) {
        const dx = p.home.x - p.x, dy = p.home.y - p.y, d = Math.hypot(dx, dy), k = d > KT_RETURN ? KT_RETURN / d : 1;
        { const m = obMove(p.x, p.y, p.x + dx * k, p.y + dy * k); p.x = m[0]; p.y = m[1]; }
      }
      return;
    }
    if (p.next) { p.mx = p.next.mx; p.my = p.next.my; p.ack = p.next.seq; p.age = 0; p.next = null; }
    p.age += STEP;
    if (now - p.inAt > INPUT_TIMEOUT) p.mx = p.my = 0;
    if (p.dead) { if (!room.rk && now >= p.dead) spawn(p); return; }   // Ranked: chỉ hồi sinh khi vòng mới bắt đầu (rkReset)
    if (room.rk && room.rk.phase === 'between') return;                 // giờ nghỉ giữa vòng: đứng yên
    if (p.kb) { p.dash = null; p.tp = null; kbStep(p); return; } // đang bị đẩy lùi
    if (stunLeft(p, now)) { p.dash = null; p.tp = null; return; } // choáng: không tự di chuyển
    if (now < p.frozen) { p.dash = null; p.tp = null; return; } // bị đóng băng thì ngắt lướt / dịch chuyển
    if (p.tp) { if (--p.tp.wait <= 0) tpHop(room, p); return; } // đang dịch chuyển: bỏ qua đi bộ, mỗi TP_HOP_STEPS bước nhảy một điểm
    if (p.dash) { // đang lướt: đi đúng DASH_DIST chia đều các bước, vẫn bị chặn bởi biên đấu trường
      const k = DASH_DIST / DASH_STEPS;
      { const m = obMove(p.x, p.y, Math.max(R, Math.min(W - R, p.x + p.dash.dx * k)), Math.max(R, Math.min(H - R, p.y + p.dash.dy * k))); p.x = m[0]; p.y = m[1]; } // vật cản chặn lướt
      if (--p.dash.left <= 0) p.dash = null;
      return;
    }
    if (p.ttAim || p.ct) return; // đang ngắm Tuyết Tẫn Phá Thiên / niệm Chu Tước Chân Thân: đứng yên
    if (!(p.mx || p.my)) return;
    { const mn = Math.hypot(p.mx, p.my); if (mn > 1e-6) p.lm = { x: p.mx / mn, y: p.my / mn }; } // hướng đi gần nhất (Càn Khôn Phản Chấn): chỉ cập nhật khi thật sự đi; đứng yên thì giữ nguyên
    const sp = SPEED * speedMul(p, now) * dt;   // tốc độ hiện tại x các hệ số (Phượng Dực Thiển +40%)
    { const m = obMove(p.x, p.y, Math.max(R, Math.min(W - R, p.x + p.mx * sp)), Math.max(R, Math.min(H - R, p.y + p.my * sp))); p.x = m[0]; p.y = m[1]; } // vật cản chặn đường đi
  });
  ckStep(room);                                    // Càn Khôn Phản Chấn: vòm bám theo chủ + hết giờ (sau mọi di chuyển, TRƯỚC đạn)
  bwStep(room);                                    // Nguyên Thủy Khí Tường: va chạm (sau mọi di chuyển) + hết giờ + hồi máu, TRƯỚC đạn / kiếm / vùng
  room.players.forEach(p => kaStep(room, p, now)); // kiếm bám theo vị trí mới nhất của chủ
  const born = []; // đạn mới sinh ra trong bước này do bị Càn Khôn Phản Chấn phản: bay từ bước kế tiếp
  room.proj = room.proj.filter(b => {
    if (ckTry(room, b, dt, born)) return false; // Càn Khôn Phản Chấn: phản đạn (áp dụng chung cho MỌI loại đạn, xem khối CÀN KHÔN PHẢN CHẤN)
    room.dmgScale = b.dm || 1;                   // đạn bị phản: mọi sát thương do đạn này gây ra trong bước bay nhân hệ số này (dmg() / bwAmt() đọc)
    try {
      if (b.k === 'kk') return kkFly(room, b, dt);
      if (b.k === 'ht') return htFly(room, b, dt);
      if (b.k === 'tt') return ttFly(room, b, dt);
      if (b.k === 'tv') return tvFly(room, b, dt);
      if (b.k === 'hl') return hlFly(room, b, dt);
      if (b.k === 'ln') return lnFly(room, b, dt);
      if (b.k === 'ct') return ctFly(room, b, dt);
      return false; // loại đạn không xác định: bỏ
    } finally { room.dmgScale = 1; }
  });
  if (born.length) room.proj.push(...born);
  lcStep(room); // Lôi Cầu: cầu bay + điện trường + nhịp sát thương
  if (room.seFx.length) room.seFx = room.seFx.filter(e => room.simT - e.t < SE_LINGER); // Tĩnh Điện: sự kiện hình ảnh gửi lặp trong SE_LINGER (client nhận diện bằng mã)
  lnStep(room); // Hồng Liên Nghiệp Hỏa: sinh Hỏa Chủng khi sen tàn (trước fsStep để hạt vừa sinh bắt đầu tính từ bước này)
  room.players.forEach(p => ctStep(room, p)); // Chu Tước Chân Thân: hút hạt (trước fsStep: hạt bị hút không nổ / hết hạn trong bước này)
  fsStep(room); // Hỏa Chủng: sau phần đạn (hạt vừa sinh ra trong bước này bắt đầu tính từ bước này)
  if (room.htEnd.length) room.htEnd = room.htEnd.filter(b => room.simT - b.e[0] < HT_LINGER);
  if (room.ttEnd.length) room.ttEnd = room.ttEnd.filter(b => room.simT - b.e[0] < TT_LINGER);
  if (room.tvEnd.length) room.tvEnd = room.tvEnd.filter(b => room.simT - b.e[0] < TV_LINGER);
  if (room.hlEnd.length) room.hlEnd = room.hlEnd.filter(b => room.simT - b.e[0] < HL_LINGER);
  if (room.fsEnd.length) room.fsEnd = room.fsEnd.filter(e => room.simT - e.t1 < FS_LINGER);
  if (room.cboom.length) room.cboom = room.cboom.filter(e => room.simT - e.t0 < CT_LINGER);
  if (room.thFx.length) room.thFx = room.thFx.filter(e => room.simT - e.t < TH_LINGER);
  if (room.traps.length) room.traps = room.traps.filter(t => room.simT - t.t < TT_TRAP_LINGER);
  if (room.blasts.length) room.blasts = room.blasts.filter(b => room.simT - b.t < KT_LINGER);
  if (room.wallEnd.length) room.wallEnd = room.wallEnd.filter(e => room.simT - e.t < BW_END_LINGER);
  if (room.wallHit.length) room.wallHit = room.wallHit.filter(e => room.simT - e.t < BW_HIT_LINGER);
  if (room.domeEnd.length) room.domeEnd = room.domeEnd.filter(e => room.simT - e.t < CK_END_LINGER);
  room.players.forEach(p => kkStep(room, p)); // sau phần đạn: thanh vừa phóng bắt đầu tính từ bước kế tiếp
  room.players.forEach(p => tvStep(room, p)); // Tinh Vẫn Hỏa: sau phần đạn nên đạn vừa bắn bắt đầu bay từ bước kế tiếp
  room.players.forEach(p => pdStep(room, p)); // Phượng Dực Thiển: sau khi mọi người đã di chuyển xong bước này
  room.players.forEach(p => thStep(room, p)); // Thái Hư Thiên Phượng Ấn: niệm + đếm giờ (sau mọi sát thương của bước này)
  ptStep(room);
  if (room.pdFx.length) room.pdFx = room.pdFx.filter(e => room.simT - e.t < PD_LINGER);
  room.zones = room.zones.filter(z => {
    if (z.k === 'thunder' && z.hit && now >= z.hit) { // sét chạm đất: tính sát thương một lần, đúng vị trí người chơi lúc này
      z.hit = 0;
      room.players.forEach(q => {
        if (q !== z.o && !q.dead && bwSame(room, z.ox, z.oy, q) && Math.hypot(q.x - z.x, q.y - z.y) <= z.r + R) seHit(room, q, THUNDER_DMG, undefined, z.o, 'thunder');
      });
      bwAoe(room, z.o, z.ox, z.oy, z.x, z.y, z.r, THUNDER_DMG, null); // Khí Tường: SAU khi xét người (tường vỡ bởi chính đòn này vẫn che được đòn này); sét chạm tường của đối phương (từ ngoài) thì tường chịu sát thương
    }
    if (z.k === 'qi') { z.x = z.o.x; z.y = z.o.y; } // hiệu ứng hình ảnh bám theo người tung
    if (now >= z.end) return false;
    if (z.k === 'poison' && now >= z.next) {
      z.next += 500;
      room.players.forEach(q => {
        if ((POISON_HITS_OWNER || q !== z.o) && !q.dead && bwSame(room, z.x, z.y, q) && Math.hypot(q.x - z.x, q.y - z.y) <= z.r + R) dmg(room, q, 5, 'poison', z.o);
      });
      bwAoe(room, z.o, z.x, z.y, z.x, z.y, z.r, 5, null); // Khí Tường: sau khi xét người
    }
    return true;
  });
  room.fx = room.fx.filter(f => now < f.end);
  if (room.rk && room.rk.clear) { room.rk.clear = false; room.walls = []; room.domes = []; room.domeEnd = []; room.proj = []; room.zones = []; room.seeds = []; room.lotus = []; room.orbs = []; room.orbEnd = []; room.lcFx = []; room.seFx = []; room.players.forEach(q => { q.se = 0; }); room.cboom = []; } // hết vòng: không để đạn / vùng còn bay tiếp
}

function snapshot(room) {
  const now = Date.now(), ph = kaPhase(room);
  const S = {
    t: 's',
    st: Math.round(room.simT),   // đồng hồ mô phỏng, client dùng để nội suy
    p: room.players.map(p => ({
      x: +p.x.toFixed(1), y: +p.y.toFixed(1), hp: p.hp,
      act: p.active ? 1 : undefined,   // hình nộm đang Active
      ack: p.ack, age: Math.round(p.age),   // lệnh di chuyển đã áp dụng và đã chạy bao lâu
      di: p.dashId, dl: p.dash ? p.dash.left : 0, dc: Math.max(0, p.dashAt - now),  // lướt: mã lệnh gần nhất, số bước còn lại, hồi chiêu (ms)
      tv: p.tv ? [+p.tv.x.toFixed(1), +p.tv.y.toFixed(1), Math.round(p.tv.left * STEP)] : 0,   // Tinh Vẫn Hỏa: [x, y, ms còn lại] của ngọn lửa (0 = không có)
      pd: p.pd ? Math.round(p.pd.left * STEP) : 0, pc: p.pdc ? Math.round(p.pdc.left * STEP) : 0, sm: +speedMul(p, now).toFixed(3),   // Phượng Dực Thiển: ms còn lại, ms niệm còn lại, hệ số tốc độ (client dự đoán di chuyển)
      th: p.th ? [Math.round(p.th.left * STEP), p.th.n, p.th.n > 0 ? Math.round(p.th.sl * STEP) : 0] : 0, tc: p.thc ? Math.round(p.thc.left * STEP) : 0,   // Thái Hư Thiên Phượng Ấn: [ms Thiên Phượng còn lại, số tầng Thiên Hỏa, ms còn lại của các tầng] (0 = không có), ms niệm còn lại
      ck: p.ct ? [p.ct.ph, Math.round(p.ct.left * STEP), p.ct.n, +p.ct.dx.toFixed(2), +p.ct.dy.toFixed(2)] : 0,   // Chu Tước Chân Thân: [pha (0 niệm, 1 đã hiện thân), ms niệm còn lại, số hạt đã hút, hướng ngắm x, y] (0 = không niệm)
      se: p.se | 0,   // Tĩnh Điện: số tầng đang có trên người này (hai client đều thấy)
      lw: lcWinMs(room, p),   // Lôi Cầu: ms còn lại để bấm lại (0 = không có cầu đang chờ kích hoạt lại)
      ta: p.ttAim ? 1 : 0,   // đang ngắm Tuyết Tẫn Phá Thiên (hướng ngắm lấy từ dx, dy)
      mv: p.mv || null, mc: p.mv ? Math.max(0, (p.cdAt[p.mv] || 0) - now) : 0,  // Thân Pháp đang trang bị (thay Lướt) + hồi chiêu còn lại (ms)
      tj: p.tj | 0, tl: p.tp ? (p.tp.pts.length - p.tp.n - 1) * TP_HOP_STEPS + Math.max(0, p.tp.wait) : 0,  // dịch chuyển: số lần đã nhảy (để client không nội suy qua chỗ nhảy), số bước còn lại
      dx: +p.dx.toFixed(2), dy: +p.dy.toFixed(2),
      fz: Math.max(0, p.frozen - now),   // đóng băng còn lại (ms), mọi nguồn
      fi: Math.max(0, (p.iceFz || 0) - now),   // phần đóng băng của Băng Tỏa (chỉ để vẽ bông tuyết)
      st: Math.round(stunLeft(p, now)),   // choáng còn lại (ms)
      kl: p.kb ? Math.round(((p.kb.s || KT_KB_STEPS) - p.kb.n) * STEP) : 0,   // đang bị đẩy lùi: ms còn lại (client coi như bị khóa di chuyển, không dự đoán)
      rs: p.dead ? Math.max(0, p.dead - now) : 0,
      sk: p.sk,
      cd: p.sk.map(id => id ? Math.max(0, (p.cdAt[id] || 0) - now) : 0),
      ps: room.zones.some(z => z.k === 'poison' && z.o !== p && bwSame(room, z.x, z.y, p) && Math.hypot(p.x - z.x, p.y - z.y) <= z.r + R),
      fx: p.fx.map(e => [e.id, Math.max(0, e.end - now), e.dur]),  // hiệu ứng trạng thái: [loại, ms còn lại, tổng ms]
      ka: p.swords.map(s => [s.id, +kaNorm(ph + s.o).toFixed(2), Math.round(s.r), now - s.born, Math.max(0, s.end - now)])  // Kiếm Ảnh: [mã, góc tuyệt đối (rad), bán kính, tuổi (ms), ms còn lại]
    })),
    b: room.proj.filter(b => !b.k).map(b => [Math.round(b.x), Math.round(b.y), b.id]),
    // Khống Kiếm: chỉ gửi thông số đã chốt lúc phóng [mã (= mã Kiếm Ảnh), chủ, x0, y0, góc bay, thời điểm phóng theo đồng hồ mô phỏng]; hai client tự tính cùng một quỹ đạo
    kk: room.proj.filter(b => b.k === 'kk').map(b => [b.id, b.o.i, +b.x0.toFixed(1), +b.y0.toFixed(1), +b.a.toFixed(4), +b.t0.toFixed(1), +(b.sm || 1).toFixed(3)]),   // phần tử cuối = hệ số tốc độ (1 = bình thường, 1,2 = đạn bị Càn Khôn Phản Chấn phản)
    // Huyết Tiễn: toàn bộ đường bay (đỉnh + điểm kết thúc) của tên đang bay và tên vừa kết thúc; gói nào cũng đầy đủ nên không phụ thuộc sự kiện lẻ, không thể trùng
    ht: room.htEnd.concat(room.proj.filter(b => b.k === 'ht')).map(htPack),
    // Tuyết Tẫn Phá Thiên: mũi tên đang bay + vừa kết thúc (thông số phóng + điểm kết thúc: client tự tính quỹ đạo thẳng); tx = các "băng giam" gần đây [mã, người bị trúng, thời điểm trúng]; gửi lặp, client nhận diện bằng mã
    tt: room.ttEnd.concat(room.proj.filter(b => b.k === 'tt')).map(ttPack),
    tx: room.traps.map(t => [t.id, t.i, +t.t.toFixed(1)]),
    // Hỏa Long Đạn: đạn đang bay + vừa kết thúc (thông số phóng + điểm kết thúc: client tự tính quỹ đạo thẳng); gửi lặp, client nhận diện bằng mã
    hl: room.hlEnd.concat(room.proj.filter(b => b.k === 'hl')).map(hlPack),
    // Hồng Liên Nghiệp Hỏa: ln = nụ sen đang bay [mã, chủ, x0, y0, góc, thời điểm phóng]; lx = vụ nổ [mã (= mã nụ sen), chủ, x, y, góc, thời điểm nổ, lý do, x0, y0, thời điểm phóng (để client vẽ nốt nụ sen cho tới đúng lúc nổ)]; gửi lặp trong LN_LINGER, client nhận diện bằng mã nên hiệu ứng một-lần chỉ phát một lần
    ln: room.proj.filter(b => b.k === 'ln').map(b => [b.id, b.o.i, +b.x0.toFixed(1), +b.y0.toFixed(1), +b.a.toFixed(4), +b.t0.toFixed(1)]),
    lc: room.orbEnd.concat(room.orbs).map(lcPack),
    // Tĩnh Điện: sx = sự kiện [mã, loại (0 cộng tầng, 1 kích nổ), người bị trúng, số tầng (sau khi cộng / số tầng đã tiêu), thời điểm]; gửi lặp trong SE_LINGER, client nhận diện bằng mã nên chỉ phát một lần
    sx: room.seFx.map(e => [e.id, e.k, e.i, e.n, +e.t.toFixed(1)]),
    lf: room.lcFx.map(e => [e.id, e.k, e.o, Math.round(e.x), Math.round(e.y), +e.t.toFixed(1)]),
    lx: room.lotus.map(l => [l.id, l.o, +l.x.toFixed(1), +l.y.toFixed(1), +l.a.toFixed(4), +l.t0.toFixed(1), l.why, +l.x0.toFixed(1), +l.y0.toFixed(1), +l.tl.toFixed(1)]),
    // Hỏa Chủng: fs = hạt đang có [mã, chủ, x, y, thời điểm sinh (đồng hồ mô phỏng), sống bao nhiêu ms]; fe = hạt vừa kết thúc [mã, chủ, x, y, thời điểm sinh, thời điểm kết thúc, lý do]; gửi lặp trong FS_LINGER, client nhận diện bằng mã
    fs: room.seeds.map(s => [s.id, s.o, +s.x.toFixed(1), +s.y.toFixed(1), +s.t0.toFixed(1), s.pull != null ? Math.round(room.simT - s.t0 + s.left * STEP) : Math.round(s.life)]),   // hạt đang bị hút: hạn còn lại đứng yên nên hạn gửi đi luôn dời theo đồng hồ
    // Chu Tước Chân Thân: ct = đạn đang bay [mã, chủ, x0, y0, góc, thời điểm phóng, số hạt]; cx = vụ nổ [mã (= mã đạn), chủ, x, y, góc, thời điểm nổ, lý do, x0, y0, thời điểm phóng, số hạt]; gửi lặp trong CT_LINGER, client nhận diện bằng mã
    ct: room.proj.filter(b => b.k === 'ct').map(b => [b.id, b.o.i, +b.x0.toFixed(1), +b.y0.toFixed(1), +b.a.toFixed(4), +b.t0.toFixed(1), b.n, +(b.sm || 1).toFixed(3)]),
    cx: room.cboom.map(e => [e.id, e.o, +e.x.toFixed(1), +e.y.toFixed(1), +e.a.toFixed(4), +e.t0.toFixed(1), e.why, +e.x0.toFixed(1), +e.y0.toFixed(1), +e.tl.toFixed(1), e.n, +(e.sm || 1).toFixed(3)]),
    fe: room.fsEnd.map(e => [e.id, e.o, +e.x.toFixed(1), +e.y.toFixed(1), +e.t0.toFixed(1), +e.t1.toFixed(1), e.why]),
    // Tinh Vẫn Hỏa: đạn đang bay + vừa kết thúc, dạng đường bay rút gọn (xem tvPack); gói nào cũng đầy đủ nên không phụ thuộc sự kiện lẻ, không thể trùng
    tv: room.tvEnd.concat(room.proj.filter(b => b.k === 'tv')).map(b => tvPack(room, b)),
    // Khí Thuẫn: các vụ nổ gần đây [mã, người có khiên, x, y, thời điểm theo đồng hồ mô phỏng]; gửi lặp trong KT_LINGER, client nhận diện bằng mã nên không phát trùng
    // Phượng Dực Thiển: pt = vệt lửa [mã, chủ, x, y, thời điểm sinh, loại (0 mảng lớn, 1 đốm nhỏ)]; pf = sự kiện hình ảnh [mã, loại (0 nổ, 1 chạm người, 2 cánh tan), chủ, x, y, thời điểm] gửi lặp trong PD_LINGER, client nhận diện bằng mã
    pt: room.trails.map(s => [s.id, s.o, Math.round(s.x), Math.round(s.y), +s.t0.toFixed(1), s.k]),
    pf: room.pdFx.map(e => [e.id, e.k, e.o, Math.round(e.x), Math.round(e.y), +e.t.toFixed(1)]),
    // Thái Hư Thiên Phượng Ấn: tf = sự kiện hình ảnh [mã, loại (0 kích hoạt, 1 nổ 10 tầng, 2 Thiên Phượng tan), chủ, x, y, thời điểm] gửi lặp trong TH_LINGER, client nhận diện bằng mã
    tf: room.thFx.map(e => [e.id, e.k, e.o, Math.round(e.x), Math.round(e.y), +e.t.toFixed(1)]),
    kx: room.blasts.map(b => [b.id, b.o, +b.x.toFixed(1), +b.y.toFixed(1), +b.t.toFixed(1)]),
    // Nguyên Thủy Khí Tường: w = tường đang có [mã, chủ, x, y, thời điểm dựng (đồng hồ mô phỏng), ms còn lại, độ bền (chỉ để đồng bộ, client KHÔNG hiển thị)];
    // wh = lượt trúng tường [mã, mã tường, góc trúng (rad, tính từ tâm tường), thời điểm]; we = tường vừa hết [mã, chủ, x, y, thời điểm, 1 = bị đánh vỡ / 0 = hết giờ, thời điểm dựng]; gửi lặp trong BW_*_LINGER, client nhận diện bằng mã nên không phát trùng
    w: room.walls.map(b => [b.id, b.o, +b.x.toFixed(1), +b.y.toFixed(1), +b.t0.toFixed(1), Math.round(b.left * STEP), b.hp]),
    wh: room.wallHit.map(h => [h.id, h.w, +h.a.toFixed(3), +h.t.toFixed(1)]),
    we: room.wallEnd.map(e => [e.id, e.o, +e.x.toFixed(1), +e.y.toFixed(1), +e.t.toFixed(1), e.why === 'brk' ? 1 : 0, +e.t0.toFixed(1)]),
    // Càn Khôn Phản Chấn: dm = vòm đang có [mã, chủ, x, y, góc bảo vệ (rad), thời điểm dựng (đồng hồ mô phỏng), ms còn lại]; de = vòm vừa hết [mã, chủ, x, y, góc, thời điểm hết, 1 = đã phản đạn / 0 = hết giờ, thời điểm dựng, x chạm, y chạm]; gửi lặp trong CK_END_LINGER, client nhận diện bằng mã
    dm: room.domes.map(d => [d.id, d.o, +d.x.toFixed(1), +d.y.toFixed(1), +d.a.toFixed(3), +d.t0.toFixed(1), Math.round(d.left * STEP)]),
    de: room.domeEnd.map(e => [e.id, e.o, +e.x.toFixed(1), +e.y.toFixed(1), +e.a.toFixed(3), +e.t.toFixed(1), e.why, +e.t0.toFixed(1), +e.qx.toFixed(1), +e.qy.toFixed(1)]),
    z: room.zones.map(z => ({ k: z.k, o: z.o.i, x: z.x, y: z.y, r: z.r, l: z.end - now })),
    f: room.fx,
    ev: room.ev,
    sc: room.sc || undefined,   // phòng thường: tỉ số [người 0, người 1] cho bảng điểm cạnh rương
    // Ranked: ph = s (khu an toàn) / r (đang đấu) / b (nghỉ giữa vòng); sc = số vòng thắng; rd = vòng hiện tại (hoặc vừa xong); l = ms còn lại của pha; w = người thắng vòng vừa xong; dc = ms còn lại để nối lại (0 = đang kết nối)
    rk: room.rk ? { ph: room.rk.phase === 'safe' ? 's' : room.rk.phase === 'between' ? 'b' : 'r', sc: room.rk.score, rd: room.rk.round, l: Math.round(room.rk.left * STEP), w: room.rk.w, dc: [0, 0] } : undefined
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
    if (r.rk) {
      if (!rkLive(r.rk)) return;   // đang chờ / kiểm tra sẵn sàng / đã xong: không mô phỏng
      const off = r.players.filter(p => p.off);
      if (off.length) return rkPause(r, off);   // có người mất kết nối: tạm dừng cả trận
    }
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
  useGrid(room.grid || ARENA_GRID);
  const rk = room.rk;
  if (rk && (!rkLive(rk) || p.off)) return;                 // Ranked: chưa bắt đầu / đã xong thì không nhận lệnh chơi
  if (rk && rk.phase === 'between' && m.t !== 'in') return; // giờ nghỉ giữa vòng: chỉ nhận lệnh di chuyển (server cũng giữ đứng yên)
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
    if (p.mv || p.tp || p.ttAim || p.ct || p.dead || now < p.frozen || stunLeft(p, now) || now < p.dashAt || p.dash || !Number.isFinite(n) || n < 0.01) return send(ws, { t: 'dr', id });
    p.dashAt = now + DASH_CD; p.dashId = id;
    p.dash = { dx: x / n, dy: y / n, left: DASH_STEPS };
    setAim(p, m);
  } else if (m.t === 'tt' && !m.on) p.ttAim = false; // huỷ ngắm (luôn được phép)
  else if (m.t === 'ct' && (m.op === 'x' || m.op === 'aim' || m.op === 'fire')) ctMsg(room, p, m, now); // Chu Tước Chân Thân: hủy / hướng ngắm / thả tay (chỉ có tác dụng khi đang niệm)
  else if (p.dead) return;
  else if (rk && rk.phase !== 'round' && (m.t === 'atk' || m.t === 'skill' || m.t === 'tt' || m.t === 'ct')) { if (m.t === 'tt') send(ws, { t: 'ttx' }); return; } // Khu an toàn: không đánh, không dùng kỹ năng
  else if (rk && m.t === 'equip' && rk.phase !== 'safe') return;                                  // Ranked: chỉ được chọn kỹ năng trong Khu an toàn ban đầu
  else if (m.t === 'dummy') { // chỉ phòng tập, phải đứng gần hình nộm; client gửi rõ trạng thái muốn đặt nên bấm lặp không bị đảo ngược
    const d = room.players[1], on = !!m.on;
    if (!d.dummy || !!d.active === on || Math.hypot(p.x - d.x, p.y - d.y) > DUM_RANGE + 30) return;
    setDummy(d, on);
  }
  else if (m.t === 'equip') {
    if (!Array.isArray(m.sk) || Math.hypot(p.x - room.chest.x, p.y - room.chest.y) > CHEST_RANGE + 30) return;
    const used = new Set();
    p.sk = [0, 1, 2, 3, 4].map(i => {
      const id = m.sk[i];
      if (SK[id] && !SK[id].mv && !used.has(id)) { used.add(id); return id; } // kỹ năng Thân Pháp (mv) không vào 5 ô này
      return null;
    });
    p.ttAim = false; // đổi trang bị: huỷ ngắm đang dở
    ctStop(room, p); // đổi trang bị: hủy niệm Chu Tước Chân Thân (hồi chiêu vẫn tính)
    p.mv = typeof m.mv === 'string' && SK[m.mv] && SK[m.mv].mv ? m.mv : null; // ô Thân Pháp: thay thế Lướt (null = dùng Lướt như cũ)
  } else if (now < p.frozen || stunLeft(p, now)) return; // băng / choáng: không đánh, không dùng kỹ năng (không tính hồi chiêu)
  else if (m.t === 'tt') { // bắt đầu ngắm Tuyết Tẫn Phá Thiên (m.i = ô kỹ năng): đủ điều kiện thì server giữ nhân vật đứng yên cho tới khi thả (lệnh 'skill') hoặc huỷ
    const i = m.i | 0;
    if (p.sk[i] !== 'tuyettan' || now < (p.cdAt.tuyettan || 0) || p.dash || p.tp || p.kb || p.ct) { p.ttAim = false; return send(ws, { t: 'ttx' }); }
    p.ttAim = true; p.mx = p.my = 0; p.next = null; p.inAt = now; setAim(p, m);
  }
  else if (m.t === 'ct') ctStart(room, p, m, now); // Chu Tước Chân Thân: bắt đầu niệm (các lệnh còn lại đã xử lý ở trên)
  else if (m.t === 'atk') {
    if (now < p.atkAt) return;
    p.atkAt = now + 600;
    setAim(p, m);
    line(room, p, 75, 44, 5, '#ffffff');
  } else if (m.t === 'mv') { // nút Lướt khi đã trang bị Thân Pháp: dùng kỹ năng Thân Pháp (hướng gửi kèm trong m.dx, m.dy)
    const id = p.mv;
    if (!id || p.tp || p.ttAim || p.ct || now < (p.cdAt[id] || 0)) return;
    p.cdAt[id] = now + (SK[id].cd || CD);
    setAim(p, m);
    cast(room, p, id, m);
  } else if (m.t === 'skill') {
    const id = p.sk[m.i | 0];
    if (!id || id === 'chutuoc' || now < (p.cdAt[id] || 0)) return; // Chu Tước Chân Thân chỉ dùng qua lệnh 'ct'
    if (id === 'loicau') return lcPress(room, p, m); // Lôi Cầu: phóng / kích hoạt lại; hồi chiêu tự tính trong lcReact / lcEnd / lcTick (không dùng hồi chiêu chung bên dưới)
    if (id === 'khongkiem' && !p.swords.some(s => now < s.end)) return; // không có Kiếm Ảnh: không làm gì, không tính hồi chiêu
    if (id === 'phuongduc') { if (p.dead || p.pd || p.pdc) return; setAim(p, m); p.pdc = { left: PD_CAST_STEPS }; return; } // niệm 0,5s; hồi chiêu tính khi niệm xong (pdStep), đang dùng / đang niệm thì không dùng lại
    if (id === 'thaihu') { if (p.dead || p.thc || (p.th && p.th.left > 0)) return; setAim(p, m); p.thc = { left: TH_CAST_STEPS }; return; } // niệm; hồi chiêu tính khi niệm xong (thStep); đang niệm / Thiên Phượng còn thì không dùng lại
    if (id === 'tinhvan' && p.tv) return;      // đang có Tinh Vẫn Hỏa: không dùng lại, không tính hồi chiêu (chỉ một hiệu ứng mỗi người)
    if (id === 'tuyettan' && !p.ttAim) return; // chỉ bắn được khi đang ngắm (lệnh thả); không ngắm thì không làm gì, không tính hồi chiêu
    p.cdAt[id] = now + (SK[id].cd || CD); // kỹ năng có thể khai báo hồi chiêu riêng (SK[id].cd); không khai báo thì dùng CD chung
    setAim(p, m);
    cast(room, p, id, m);
  }
}

const LOBBY_MSG = new Set(['create', 'quick', 'join', 'pve', 'lobby', 'rooms', 'ready', 'lb']); // các lệnh vào phòng: bắt buộc phải đăng nhập
wss.on('connection', (ws, req) => {
  ws.ip = clientIp(req); ws.user = null;
  ws.on('error', () => {}); // gói tin quá lớn / kết nối hỏng: ws tự đóng kết nối, không để lỗi làm sập server
  send(ws, { t: 'hello', W: ARENA_GRID.W, H: ARENA_GRID.H, R, OBM: OB_B64, SPEED, MAXHP, CD, CHEST, CHEST_RANGE, SK, DASH_DIST, DASH_MS: DASH_STEPS * STEP, DASH_CD, THUNDER_R, THUNDER_RANGE, THUNDER_DELAY, THUNDER_MS, QI_MS, KA_SPIN, KA_MAX, KA_LIFE, KA_LEN, KA_HALFW, KK_SPEED, KK_WINDUP_MS: KK_WINDUP_STEPS * STEP, HT_SPEED, HT_TRAIL, HT_WALL, TT_SPEED, TT_TRAIL, TT_TRAP_MS, TV_SPEED, TV_TRAIL, TV_MS, HL_SPEED, LN_SPEED, LN_RANGE, LN_R, LN_ANIM_MS, LC_V1, LC_V2, LC_CORE, LC_R0, LC_R1, LC_FAST_MS: LC_FAST_STEPS * STEP, LC_WIN_MS: LC_WIN_STEPS * STEP, LC_EXP_MS: LC_EXP_STEPS * STEP, LC_LINGER, SE_DMG, SE_STUN_MS, SE_LINGER, PD_MS, TH_MS, TH_CAST_MS, TH_STACK_MAX, TH_STACK_MS, PD_TRAIL_MS, PD_EXP_R, PD_TRAIL_R, TT_HALFW, TT_TAIL, KT_R, BW_R, BW_MS, BW_HP, CK_R, CK_MS, DUM_RANGE, CT_CAST_MS, CT_SPEED, CT_R, CT_ANIM_MS, CT_FIRE_MS, CT_SEED_SPEED, FX: FX_PUBLIC });
  ws.on('message', raw => {
    let m; try { m = JSON.parse(raw); } catch { return; }
    if (!m || typeof m !== 'object') return;
    if (m.t === 'register' || m.t === 'login' || m.t === 'chpw') return void authMsg(ws, m);
    if (m.t === 'resume') return void resumeMsg(ws, m);
    // Chưa đăng nhập thì không vào được phòng / không chơi được gì
    if (!ws.user) { if (LOBBY_MSG.has(m.t)) send(ws, { t: 'authreq' }); return; }
    // đang đánh Ranked (đã bắt đầu): không được vào phòng khác; chỉ 'exit' (đầu hàng) mới rời được
    if (ws.room && ws.room.rk && rkLive(ws.room.rk) && ['create', 'pve', 'lobby', 'quick', 'join'].includes(m.t)) return send(ws, { t: 'err', m: 'Bạn đang trong trận xếp hạng.' });
    if (m.t === 'create') { leave(ws); const ranked = m.mode === 'ranked'; join(ws, mkRoom(ranked || m.pub === true, ranked), profile(m, ws)); } // Ranked luôn công khai; trận thường: công khai nếu client yêu cầu (client cũ không gửi = riêng tư như trước)
    else if (m.t === 'rooms') { const n = Date.now(); if (n - (ws.rlAt || 0) < 400) return; ws.rlAt = n; watchers.add(ws); send(ws, { t: 'rooms', l: roomList() }); }
    else if (m.t === 'roomsoff') watchers.delete(ws);
    else if (m.t === 'ready') rkReady(ws, !!m.on);
    else if (m.t === 'lb') { const n = Date.now(); if (n - (ws.lbAt || 0) < 1500) return; ws.lbAt = n; lbWatch.add(ws); lbSend(ws); }
    else if (m.t === 'lboff') lbWatch.delete(ws);
    else if (m.t === 'pve') { leave(ws); joinPve(ws, profile(m, ws)); }
    else if (m.t === 'lobby') { leave(ws); joinPve(ws, profile(m, ws), LOBBY); } // sảnh riêng: cùng hệ thống phòng tập, bản đồ + lưới vật cản riêng
    else if (m.t === 'exit') leave(ws);
    else if (m.t === 'quick') {
      leave(ws);
      join(ws, [...rooms.values()].find(r => r.pub && !r.rk && r.players.length === 1) || mkRoom(true), profile(m, ws));
    } else if (m.t === 'join') {
      leave(ws);
      const r = rooms.get(String(m.code));
      if (!r) return send(ws, { t: 'err', m: 'Không tìm thấy phòng.' });
      if (r.players.length >= 2 || (r.rk && r.rk.phase !== 'wait')) return send(ws, { t: 'err', m: r.players.length >= 2 ? 'Phòng đã đầy.' : 'Trận đang diễn ra.' });
      if (r.players.some(q => q.name === ws.user)) return send(ws, { t: 'err', m: 'Bạn đã ở trong phòng này.' });
      join(ws, r, profile(m, ws));
    } else if (ws.p) game(ws, m);
  });
  ws.on('close', () => { watchers.delete(ws); lbWatch.delete(ws); leave(ws, 'drop'); if (ws.user && sessions.get(ws.user) === ws) sessions.delete(ws.user); });
});
