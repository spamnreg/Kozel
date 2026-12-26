// Козёл (хвалёный, 2 на 2). Запуск: node server.js
'use strict';
const http = require('http');
const fs = require('fs');
const path = require('path');
const crypto = require('crypto');

const SUITS = ['C', 'S', 'H', 'D'];
const RANKS = ['6', '7', '8', '9', 'Q', 'K', 'T', 'A']; // от младшей к старшей, валеты отдельно
const JACK = { D: 0, H: 1, S: 2, C: 3 };
const POINTS = { T: 10, A: 11, J: 2, Q: 3, K: 4 };
const SUIT_NAME = { C: '♣ крести', S: '♠ пики', H: '♥ черви', D: '♦ бубны' };
const PAUSE = +process.env.PAUSE || 1800;
const BOT_DELAY = +process.env.BOT_DELAY || 900;
const TRICK_MS = +process.env.TRICK_MS || 1000, TOSS_MS = +process.env.TOSS_MS || 3000;
const DEAL_MS = +process.env.DEAL_MS || 2000; // длится анимация раздачи

const rank = c => c[0], suit = c => c[1];
const isTrump = (c, t) => rank(c) === 'J' || suit(c) === t;
const group = (c, t) => (isTrump(c, t) ? 'trump' : suit(c));
const teamOf = s => s % 2;
const next = s => (s + 1) % 4;

function strength(c, lead, t) {
  if (rank(c) === 'J') return 300 + JACK[suit(c)];
  if (suit(c) === t) return 200 + RANKS.indexOf(rank(c));
  if (suit(c) === lead) return 100 + RANKS.indexOf(rank(c));
  return RANKS.indexOf(rank(c));
}
function trickWinner(table, t) {
  const first = table[0].card;
  const lead = group(first, t) === 'trump' ? t : suit(first);
  return table.reduce((b, p) => (strength(p.card, lead, t) > strength(b.card, lead, t) ? p : b)).seat;
}
function legal(hand, table, t, strict) {
  if (!strict || !table.length) return hand.slice();
  const g = group(table[0].card, t);
  const same = hand.filter(c => group(c, t) === g);
  return same.length ? same : hand.slice();
}
// «мухлёж» в нечистой игре: бьют козырем, хотя есть масть хода, или не кладут козырь, когда он есть
function slyCards(hand, table, t) {
  if (!table.length) return [];
  const g = group(table[0].card, t);
  if (!hand.some(c => group(c, t) === g)) return [];
  return hand.filter(c => (g === 'trump' ? !isTrump(c, t) : isTrump(c, t)));
}
// в нечистой игре правило «ходить в масть» действует всегда, иначе палить было бы нечего
const mustFollow = r => r.strict || r.cheat;
const CAUGHT_MS = 6000; // столько висит ярлык на пойманном
const GESTURE_NAME = { wink: 'подмигивание', roll: 'глаза вверх', nose: 'почесать нос', brow: 'поднятая бровь' };
const SLY_MS = 4000; // столько как минимум можно спалить после того, как утаённая масть показана
const suitCards = (hand, s) => hand.filter(c => suit(c) === s && rank(c) !== 'J');
const jacks = hand => hand.filter(c => rank(c) === 'J').length;
const trumpCount = (hand, s) => suitCards(hand, s).length + jacks(hand);
const maxTrumps = hand => Math.max(...SUITS.map(s => trumpCount(hand, s)));

// Кто называет козырь: больше всех карт; при споре туз, затем самая старшая «молодая»,
// а если молодые равны, следующая по старшинству от младших (и так дальше).
// ключ масти: [есть ли туз, остальные карты от младшей к старшей]
function compareKeys(a, b) {
  for (let i = 0; i < Math.max(a.length, b.length); i++) {
    const d = (a[i] ?? -1) - (b[i] ?? -1);
    if (d) return d;
  }
  return 0;
}
function resolveBids(hands, bids, order) {
  const said = order.filter(s => bids[s] > 0);
  if (!said.length) return null;
  const n = Math.max(...said.map(s => bids[s]));
  const tied = said.filter(s => bids[s] === n);
  const key = (seat, su) => {
    const idx = suitCards(hands[seat], su).map(c => RANKS.indexOf(rank(c))).sort((a, b) => a - b);
    const ace = idx[idx.length - 1] === RANKS.indexOf('A');
    if (ace) idx.pop();
    return [ace ? 1 : 0, ...idx];
  };
  const options = seat => SUITS.filter(su => trumpCount(hands[seat], su) >= n);
  if (tied.length === 1) return { seat: tied[0], suits: options(tied[0]), why: 'больше всех: ' + n };
  const best = seat => options(seat).map(su => key(seat, su)).reduce((a, k) => (compareKeys(k, a) > 0 ? k : a));
  const win = tied.reduce((b, s) => (compareKeys(best(s), best(b)) > 0 ? s : b));
  const top = best(win);
  const aces = tied.filter(s => best(s)[0]);
  const compare = aces.length > 1 ? aces : aces.length ? [] : tied;
  // сколько карт от младших пришлось открыть, пока победитель не оказался старше всех
  let depth = 0;
  for (const s of compare) {
    if (s === win) continue;
    const k = best(s);
    let i = 1;
    while (i < Math.max(k.length, top.length) && k[i] === top[i]) i++;
    depth = Math.max(depth, i);
  }
  depth = Math.min(depth, Math.max(1, ...compare.map(s => best(s).length - 1)));
  const equal = tied.filter(s => !compareKeys(best(s), top)).length;
  const why = equal > 1 ? 'полное равенство, первый по кругу'
    : aces.length === 1 ? 'спор решил туз' : depth > 1 ? 'спор решила следующая карта' : 'спор решила «молодая» карта';
  // то, что в споре объявляется вслух: есть ли туз и достоинства карт от «молодой» (масть не называется)
  const shown = s => best(s).slice(1, depth + 1).map(i => RANKS[i]);
  const dispute = { n, winner: win, why, rows: tied.map(s => ({ seat: s, ace: aces.includes(s),
    low: compare.includes(s) ? shown(s) : null })) };
  return { seat: win, suits: options(win).filter(su => !compareKeys(key(win, su), top)), why, dispute };
}

function penalty(points) {
  if (points >= 60) return 0;
  if (points >= 30) return 2;
  if (points >= 15) return 3;
  if (points > 0) return 4;
  return 6;
}

function shuffle() {
  const d = [];
  for (const s of SUITS) for (const r of [...RANKS, 'J']) d.push(r + s);
  for (let i = d.length - 1; i > 0; i--) {
    const j = crypto.randomInt(i + 1);
    [d[i], d[j]] = [d[j], d[i]];
  }
  return d;
}

// Способы сдачи и вероятность, что соседние карты из прошлых взяток так и лягут рядом
const MODES = {
  9: { name: 'по 9', stick: .25 }, 1: { name: 'по 1', stick: .03 }, 2: { name: 'по 2', stick: .05 }, 3: { name: 'по 3', stick: .08 },
  updown: { name: '«верх-низ»', stick: .15 }, middle: { name: '«середина»', stick: .20 }, trick: { name: '«на взятку»', stick: 0 },
};
// Реплики за столом
const pickOne = list => list[crypto.randomInt(list.length)];
const ASK = ['Ваш выбор?', 'Чего желаете?', 'Как раздавать?', 'Что вам?', 'Нус?', 'Говори!'];
const CHOICE = {
  9: ['По 9!', 'Давай по девять'], 1: ['По одной!', 'Давай по 1'], 2: ['По две!', 'Давай по 2'], 3: ['По три!', 'Давай по 3'],
  updown: ['Верх-низ!', 'Давай верх-низ'], middle: ['Середину!', 'Из середины'], trick: ['На взятку!', 'Давай на взятку'],
};
const NUMBERS = ['', 'Один', 'Два', 'Три', 'Четыре', 'Пять', 'Шесть', 'Семь', 'Восемь', 'Девять', 'Десять', 'Одиннадцать', 'Двенадцать', 'Тринадцать'];
const trumpsWord = n => (n % 10 === 1 && n !== 11 ? 'козырь' : n % 10 >= 2 && n % 10 <= 4 && (n < 12 || n > 14) ? 'козыря' : 'козырей');
// held — сколько карт на руке: если козыри все, кроме одной-двух, изредка говорят «в бок»
const bidPhrase = (n, held) => {
  if (!n) return 'Пас';
  const short = held - n;
  if ((short === 1 || short === 2) && crypto.randomInt(3) === 0) return `${short} в бок`;
  return pickOne([`Хвалю ${n}`, `У меня ${n}`, `У меня ${n} ${trumpsWord(n)}`, `${n} ${trumpsWord(n)}`, `${NUMBERS[n]}!`, `Хвалюсь на ${n}`]);
};
const ACE_YES = ['С тузом!', 'Туз на месте', 'Есть туз'], ACE_NO = ['Без туза!', 'Туз эйоле...', 'Нету туза'];

// Колода на раздачу. В начале игры полностью случайная; потом пары из прошлых взяток
// с заданной вероятностью остаются склеенными, а сами склейки перемешиваются.
function buildDeck(old, stick) {
  if (!old || !stick) return shuffle();
  const chunks = [];
  for (const trick of old) trick.forEach((c, i) => {
    if (i && crypto.randomInt(1000) < stick * 1000) chunks[chunks.length - 1].push(c);
    else chunks.push([c]);
  });
  for (let i = chunks.length - 1; i > 0; i--) {
    const j = crypto.randomInt(i + 1);
    [chunks[i], chunks[j]] = [chunks[j], chunks[i]];
  }
  return chunks.flat();
}

// ---------- комнаты ----------
const rooms = new Map();

function say(r, text) { r.log.push(text); if (r.log.length > 30) r.log.shift(); }
const cardName = c => ({ J: 'В', Q: 'Д', K: 'К', A: 'Т', T: '10' }[c[0]] || c[0]) + { C: '♣', S: '♠', H: '♥', D: '♦' }[c[1]];
const nameOf = (r, s) => (r.seats[s] ? r.seats[s].name : '—');
const teamName = (r, t) => `${nameOf(r, t)} и ${nameOf(r, t + 2)}`;

function newRoom() {
  let code;
  do code = String(crypto.randomInt(1000, 10000)); while (rooms.has(code));
  const r = { code, seats: [null, null, null, null], phase: 'lobby', strict: true, cheat: false, log: [], touched: Date.now() };
  rooms.set(code, r);
  return r;
}

function startMatch(r) {
  r.penalty = [0, 0];
  r.mult = 1;
  r.old = null;
  r.weather = pickOne(['', 'snow', 'rain']); // держится всю игру
  r.dealer = crypto.randomInt(4);
  r.chooser = next(r.dealer);
  say(r, `${teamName(r, 0)} против: ${teamName(r, 1)}`);
  prepare(r);
}
function prepare(r) {
  Object.assign(r, { phase: 'choose', turn: r.chooser, hands: [[], [], [], []], table: [], bids: [null, null, null, null],
    trump: null, caller: null, dispute: null, talk: true, fines: [0, 0], gestures: [], sly: [], piles: [[], []], tricks: [0, 0], options: [], result: null, winner: null,
    ask: pickOne(ASK), choice: null, says: [null, null, null, null] });
}

function deal(r, mode) {
  const d = buildDeck(r.old, MODES[mode].stick);
  const order = [0, 1, 2, 3].map(i => (r.chooser + i) % 4);
  const toHand = mode === 'trick' ? 8 : 9;
  const pack = mode === 'trick' ? 1 : mode === 'middle' ? 3 : +mode;
  if (mode === 'middle') d.unshift(...d.splice(18)); // колоду снимают на середине и сдают оттуда
  while (order.some(s => r.hands[s].length < toHand))
    for (const s of order) {
      const need = toHand - r.hands[s].length;
      // «верх-низ»: каждому по карте сверху и снизу колоды
      if (mode === 'updown') { if (need) r.hands[s].push(d.shift()); if (need > 1) r.hands[s].push(d.pop()); }
      else r.hands[s].push(...d.splice(0, Math.min(pack, need)));
    }
  r.fromDeal = mode === 'trick';
  r.dealNo = (r.dealNo || 0) + 1;
  r.pack = mode === 'trick' ? 1 : mode === 'updown' ? 2 : mode === 'middle' ? 3 : +mode; // пачками по сколько летят карты
  r.dealtAt = Date.now();
  r.choice = pickOne(CHOICE[mode]);
  say(r, `${nameOf(r, r.chooser)}: раздача ${MODES[mode].name}`);
  if (mode === 'trick') layTrick(r, order.map(s => ({ seat: s, card: d.shift() })));
  else { r.phase = 'bid'; r.turn = r.chooser; }
}
// «на взятку»: четыре карты ложатся на стол по одной, потом начинается хваление
function layTrick(r, cards) {
  const table = r.table = [cards.shift()];
  r.phase = 'laying';
  r.turn = null;
  const step = () => {
    if (r.phase !== 'laying' || r.table !== table) return;
    if (cards.length) table.push(cards.shift());
    if (cards.length) setTimeout(step, TRICK_MS);
    else { r.phase = 'bid'; r.turn = r.chooser; }
    broadcast(r);
  };
  setTimeout(step, TRICK_MS);
}

// «скинуться на тузы»: пары случайные, перед игрой на столе лежат тузы — у напарников одного цвета
function showAces(r) {
  const red = crypto.randomInt(2); // какой паре достались красные
  const aces = [['AH', 'AD'], ['AS', 'AC']];
  const table = r.table = [0, 1, 2, 3].map(s => ({ seat: s, card: aces[(s + red) % 2][s >> 1] }));
  r.phase = 'toss';
  r.turn = null;
  setTimeout(() => {
    if (r.phase !== 'toss' || r.table !== table) return;
    r.table = [];
    r.phase = 'choose';
    r.turn = r.chooser;
    broadcast(r);
  }, TOSS_MS);
}

function afterBid(r) {
  if (r.bids.some(b => b === null)) { r.turn = next(r.turn); return; }
  const order = [0, 1, 2, 3].map(i => (r.chooser + i) % 4);
  const res = resolveBids(r.hands, r.bids, order);
  if (!res) { say(r, 'Все спасовали, пересдача'); const fines = r.fines; prepare(r); r.fines = fines; return; }
  r.options = res.suits;
  r.caller = res.seat;
  r.dispute = res.dispute;
  if (!r.dispute) return callTrump(r, res);
  r.dispute.rows.forEach(x => { x.say = pickOne(x.ace ? ACE_YES : ACE_NO); });
  r.phase = 'dispute';
  r.turn = null;
  r.dispute.stage = 1;
  const last = 1 + Math.max(0, ...r.dispute.rows.map(x => (x.low ? Math.max(1, x.low.length) : 0))); // туз, потом по одной карте
  const step = () => {
    if (r.phase !== 'dispute') return;
    if (r.dispute.stage < last) { r.dispute.stage++; setTimeout(step, PAUSE); }
    else callTrump(r, res);
    broadcast(r);
  };
  setTimeout(step, PAUSE);
}
function callTrump(r, res) {
  r.phase = 'trump';
  r.turn = res.seat;
  say(r, `Козырь называет ${nameOf(r, res.seat)} (${res.why})`);
}

function finishTrick(r) {
  const winner = trickWinner(r.table, r.trump);
  r.phase = 'trickEnd';
  r.winner = winner;
  r.trickAt = Date.now();
  r.turn = null;
  say(r, `Взятку берёт ${nameOf(r, winner)}: ${cardName(r.table.find(p => p.seat === winner).card)}`);
  setTimeout(() => {
    if (r.phase !== 'trickEnd') return;
    const t = teamOf(winner);
    r.piles[t].push(...r.table.map(p => p.card));
    r.tricks[t]++;
    r.table = [];
    r.winner = null;
    r.phase = 'play';
    if (!r.fromDeal) r.talk = false; // облачка висят до первой разыгранной взятки
    // первым всегда ходит тот, кто хвалил; дальше — забравший взятку
    r.turn = r.fromDeal ? r.caller : winner;
    r.fromDeal = false;
    if (r.hands.every(h => !h.length)) finishHand(r);
    broadcast(r);
  }, PAUSE);
}

function finishHand(r) {
  const points = r.piles.map(p => p.reduce((a, c) => a + (POINTS[rank(c)] || 0), 0));
  const add = [0, 0];
  const eggs = points[0] === points[1], mult = r.mult;
  if (eggs) r.mult *= 2; // «яйца»: следующая игра дороже
  else {
    const loser = points[0] < points[1] ? 0 : 1;
    add[loser] = (penalty(points[loser]) + (teamOf(r.caller) === loser ? 1 : 0)) * mult;
    r.mult = 1;
  }
  const total = add.map((x, i) => x + r.fines[i]);
  r.penalty = r.penalty.map((p, i) => p + total[i]);
  // запоминаем взятки в том порядке, в каком они легли в стопки
  r.old = r.piles.flatMap(p => Array.from({ length: p.length / 4 }, (_, i) => p.slice(i * 4, i * 4 + 4)));
  r.result = { points, add: total, fines: r.fines.slice(), eggs, mult };
  r.turn = null;
  r.phase = 'handEnd';
  if (r.penalty.some(p => p >= 12)) endMatch(r);
}

// конец игры: проигравшие получают по козлу
function endMatch(r) {
  r.phase = 'gameOver';
  r.turn = null;
  const top = Math.max(...r.penalty);
  r.seats.forEach((p, s) => { if (r.penalty[teamOf(s)] === top) p.goats = (p.goats || 0) + 1; });
}

// ---------- нечистая игра ----------
const GESTURE_MS = { wink: 350, roll: 350, nose: 1800, brow: 350 }, CATCH_MS = 2000;
const inHand = r => ['laying', 'bid', 'dispute', 'trump', 'play', 'trickEnd'].includes(r.phase);

function gesture(r, seat, kind) {
  const p = r.seats[seat];
  if (!r.cheat || !inHand(r)) return 'Сейчас нельзя';
  if (!Object.keys(GESTURE_MS).includes(kind)) return 'Неизвестный знак';
  if (Date.now() - (p.gestureAt || 0) < 3000) return 'Не так часто';
  p.gestureAt = Date.now();
  p.gesture = kind === 'brow' ? (crypto.randomInt(2) ? 'browL' : 'browR') : kind; // какая бровь — решает случай
  r.gestures.push({ seat, at: p.gestureAt, gesture: kind, caught: false });
  setTimeout(() => { p.gesture = null; broadcast(r); }, GESTURE_MS[kind]);
  return null;
}

function catchCheat(r, seat) {
  const p = r.seats[seat], now = Date.now();
  if (!r.cheat) return 'Сейчас нельзя';
  if (now < (p.catchBlock || 0)) return 'Ложная тревога: подождите немного';
  const trick = r.tricks[0] + r.tricks[1];
  const sly = r.sly && r.sly.find(x => !x.caught && x.shown && teamOf(x.seat) !== teamOf(seat) && (x.trick === trick && inHand(r) || now - x.shown <= SLY_MS));
  const g = sly || r.gestures.find(x => !x.caught && teamOf(x.seat) !== teamOf(seat) && now - x.at <= CATCH_MS);
  if (!g) { p.catchBlock = now + 10000; return 'Палить некого. Кнопка закрыта на 10 секунд'; }
  g.caught = true;
  const t = teamOf(g.seat);
  const why = !sly ? `Знак: ${GESTURE_NAME[g.gesture]}`
    : sly.suit === 'trump' ? `Не кладёт козырь, а он есть: ${cardName(sly.proof)}`
    : `Бьёт козырем ${cardName(sly.card)}, а масть есть: ${cardName(sly.proof)}`;
  say(r, `${p.name} спалил${sly ? ' мухлёж' : ''}: ${nameOf(r, g.seat)}! +2 балла`);
  say(r, why);
  const cheater = r.seats[g.seat];
  cheater.busted = { at: now, why };
  setTimeout(() => broadcast(r), CAUGHT_MS + 50); // убрать ярлык
  if (inHand(r)) r.fines[t] += 2;
  else if (r.result) { // взятка уже посчитана
    r.penalty[t] += 2; r.result.add[t] += 2; r.result.fines[t] += 2;
    if (r.penalty[t] >= 12) endMatch(r);
  }
  return null;
}

function botCheat(r) {
  if (r.quit || !r.cheat || !inHand(r) || r.cheatTimer) return;
  r.cheatTimer = setTimeout(() => {
    r.cheatTimer = null;
    const bots = [0, 1, 2, 3].filter(s => r.seats[s].bot);
    if (!bots.length || !inHand(r)) return;
    const s = bots[crypto.randomInt(bots.length)];
    if (gesture(r, s, Object.keys(GESTURE_MS)[crypto.randomInt(4)])) return;
    broadcast(r);
  }, 5000 + crypto.randomInt(9000));
}

const ITEM_COUNT = 10, USE_MS = 1800, CHEERS_MS = 3000, CLINK_MS = 900;
const isDrink = item => item >= 0 && item <= 4; // дальше снеки и пепельница
const CHAT_MAX = 80, CHAT_MS = 6000;
const PORTIONS = 10, REFILL_MS = 3000; // за 10 подходов порция кончается, потом появляется новая
const leftOf = p => (p.left && p.left[p.item] !== undefined ? p.left[p.item] : PORTIONS);
const itemId = n => (Number.isInteger(n) && n >= 0 && n < ITEM_COUNT ? n : -1);

function useItem(r, seat) {
  const p = r.seats[seat];
  if (!r.cheat || r.phase === 'lobby') return 'Сейчас нельзя';
  if (Date.now() - (p.usedAt || 0) < USE_MS || (r.clink && r.clink.seats.includes(seat))) return null;
  if (!(p.item >= 0)) return 'Сначала выберите еду или напиток';
  if (!leftOf(p)) return null; // порция кончилась, новую ещё несут
  if (!isDrink(p.item)) { consumeNow(r, p); return null; }
  if (r.toast) { if (!r.toast.seats.includes(seat)) r.toast.seats.push(seat); return null; }
  r.toast = { seats: [seat] }; // 3 секунды, чтобы кто-то присоединился
  setTimeout(() => endToast(r), CHEERS_MS);
  r.seats.forEach((q, s) => {
    if (s === seat || !q.bot || !isDrink(q.item) || crypto.randomInt(100) >= (p.bot ? 30 : 55)) return;
    setTimeout(() => { if (r.toast) { useItem(r, s); broadcast(r); } }, 400 + crypto.randomInt(1200));
  });
  return null;
}
function consumeNow(r, p) {
  const item = p.item, left = leftOf(p);
  if (!left) return;
  p.left = { ...p.left, [item]: left - 1 };
  if (left === 1) setTimeout(() => { p.left[item] = PORTIONS; broadcast(r); }, USE_MS + REFILL_MS);
  p.usedAt = Date.now();
  setTimeout(() => broadcast(r), USE_MS + 30);
}
function endToast(r) {
  const seats = r.toast.seats.filter(s => isDrink(r.seats[s].item));
  r.toast = null;
  if (seats.length < 2) seats.forEach(s => consumeNow(r, r.seats[s]));
  else {
    r.clink = { seats, at: Date.now() };
    say(r, `Дзынь! Чокнулись: ${seats.map(s => nameOf(r, s)).join(', ')}`);
    setTimeout(() => { r.clink = null; seats.forEach(s => consumeNow(r, r.seats[s])); broadcast(r); }, CLINK_MS);
  }
  broadcast(r);
}

function botUse(r) {
  if (r.quit || !r.cheat || r.useTimer || r.phase === 'lobby' || r.phase === 'gameOver') return;
  r.useTimer = setTimeout(() => {
    r.useTimer = null;
    const bots = [0, 1, 2, 3].filter(s => r.seats[s].bot);
    if (!bots.length || r.phase === 'gameOver') return;
    useItem(r, bots[crypto.randomInt(bots.length)]);
    broadcast(r);
  }, 7000 + crypto.randomInt(9000));
}

// бот-соперник иногда замечает мухлёж человека
function botsSpot(r, x) {
  if (r.seats[x.seat].bot) return;
  const foe = [0, 1, 2, 3].find(s => teamOf(s) !== teamOf(x.seat) && r.seats[s].bot);
  if (foe === undefined || crypto.randomInt(10) >= 4) return;
  setTimeout(() => { if (!r.quit && !x.caught && !catchCheat(r, foe)) broadcast(r); }, 800);
}

// боты-соперники иногда замечают знак человека
function botsWatch(r, seat) {
  const foe = [0, 1, 2, 3].find(s => teamOf(s) !== teamOf(seat) && r.seats[s].bot);
  if (foe === undefined || crypto.randomInt(10) >= 3) return;
  setTimeout(() => { if (!catchCheat(r, foe)) broadcast(r); }, 800 + crypto.randomInt(900));
}

const LOOK_SIZES = { g: 2, skin: 6, hair: 8, eyes: 6, brows: 5, mouth: 5, beard: 5, mus: 4, style: 9, hat: 11, glasses: 5 };
// своё фото: небольшой JPEG в виде data-ссылки, ничего другого не принимаем
const validPhoto = p => typeof p === 'string' && p.length <= 16000 && /^data:image\/jpeg;base64,[A-Za-z0-9+\/]+=*$/.test(p);
const cleanLook = l => {
  const out = Object.fromEntries(Object.entries(LOOK_SIZES).map(([k, n]) => [k, l && Number.isInteger(l[k]) && l[k] >= 0 && l[k] < n ? l[k] : 0]));
  if (l && validPhoto(l.photo)) {
    out.photo = l.photo;
    if (Number.isInteger(l.gap) && l.gap >= -5 && l.gap <= 20) out.gap = l.gap; // разъезд глаз на фото
    if (Number.isInteger(l.bh) && l.bh >= -8 && l.bh <= 8) out.bh = l.bh; // высота бровей на фото
    if (l.nb === 1) out.nb = 1; // без бровей поверх фото
  }
  return out;
};
function randomLook() {
  const any = n => crypto.randomInt(n), rare = n => (crypto.randomInt(3) ? 0 : any(n)), g = any(2);
  return { g, skin: any(6), hair: any(8), eyes: any(6), brows: any(5), mouth: any(5), beard: g ? 0 : rare(5), mus: g ? 0 : rare(4),
    style: g ? 1 + any(6) : [0, 0, 1, 3, 7, 8][any(6)], hat: rare(11), glasses: rare(5) };
}

const newBot = i => ({ name: 'Бот ' + (i + 1), bot: true, look: randomLook(), item: crypto.randomInt(ITEM_COUNT) });
const cleanDecor = d => Object.fromEntries(['table', 'face'].map(k => [k, d && Number.isInteger(d[k]) && d[k] >= 0 && d[k] < 20 ? d[k] : 0]));

// ---------- выход из игры ----------
// Живые игроки за столом: без ботов и без ушедших.
const humansAt = r => [0, 1, 2, 3].filter(s => r.seats[s] && !r.seats[s].bot && !r.seats[s].gone);
// Остальные решают: бот на место ушедшего или конец партии. Большинство решает сразу, при ничьей садится бот.
function settleQuit(r) {
  const q = r.quit;
  if (!q) return;
  const voters = humansAt(r);
  if (!voters.length) { rooms.delete(r.code); return; }
  for (const s of Object.keys(q.votes)) if (!voters.includes(+s)) delete q.votes[s];
  const count = c => Object.values(q.votes).filter(v => v === c).length, need = Math.floor(voters.length / 2) + 1;
  const pick = count('bot') >= need ? 'bot' : count('end') >= need ? 'end' : Object.keys(q.votes).length === voters.length ? 'bot' : null;
  if (!pick) return;
  r.quit = null;
  if (pick === 'bot') {
    for (const s of q.seats) { const old = r.seats[s]; r.seats[s] = { ...newBot(s), goats: old.goats || 0 }; say(r, `Бот занял место игрока: ${old.name}`); }
    return;
  }
  for (const s of q.seats) r.seats[s] = null;
  Object.assign(r, { phase: 'lobby', turn: null, table: [], toast: null, clink: null, talk: false });
  if (!r.seats.some(p => p && p.host)) r.seats[voters[0]].host = true;
  say(r, 'Партия остановлена: игроки решили закончить');
}

// Одно действие игрока. Возвращает текст ошибки или null.
function act(r, seat, a) {
  const p = r.seats[seat];
  if (r.quit && !['leave', 'quitVote', 'chat'].includes(a.type)) return 'Игра на паузе: остальные решают, что делать';
  if (a.type === 'leave' && r.phase !== 'lobby') {
    const wasHost = p.host;
    Object.assign(p, { gone: true, token: null, host: false, gesture: null });
    if (!humansAt(r).length) { rooms.delete(r.code); return null; }
    if (wasHost) r.seats[humansAt(r)[0]].host = true;
    say(r, `${p.name} вышел из комнаты`);
    r.quit = r.quit || { seats: [], votes: {} };
    r.quit.seats.push(seat);
    settleQuit(r);
    return null;
  }
  if (a.type === 'quitVote') {
    if (!r.quit) return 'Сейчас голосовать не о чем';
    if (p.gone) return 'Вы уже вышли';
    if (!['bot', 'end'].includes(a.choice)) return 'Нужно выбрать: бот или конец партии';
    r.quit.votes[seat] = a.choice;
    settleQuit(r);
    return null;
  }
  if (a.type === 'seat' && r.phase === 'lobby') {
    const to = a.seat;
    if (![0, 1, 2, 3].includes(to) || r.seats[to]) return 'Место занято';
    r.seats[to] = p; r.seats[seat] = null; return null;
  }
  if (a.type === 'bot' && r.phase === 'lobby') {
    if (!p.host) return 'Только создатель комнаты';
    const i = r.seats.indexOf(null);
    if (i >= 0) r.seats[i] = newBot(i);
    return null;
  }
  // долгое нажатие на место: пустое — посадить бота, бот — убрать, игрок — выкинуть из комнаты
  if (a.type === 'hold' && r.phase === 'lobby') {
    if (!p.host) return 'Только создатель комнаты';
    const i = a.seat;
    if (![0, 1, 2, 3].includes(i) || i === seat) return null;
    const q = r.seats[i];
    if (!q) r.seats[i] = newBot(i);
    else {
      r.seats[i] = null;
      for (const res of q.streams || []) { res.write('data: {"kicked":true}\n\n'); res.end(); }
    }
    return null;
  }
  if (a.type === 'toss' && r.phase === 'lobby') { if (!p.host) return 'Только создатель комнаты'; r.toss = !!a.value; return null; }
  if (a.type === 'decor' && r.phase === 'lobby') { if (!p.host) return 'Стол и колоду выбирает создатель комнаты'; r.decor = cleanDecor({ ...r.decor, ...a.decor }); return null; }
  if (a.type === 'strict' && r.phase === 'lobby' && p.host) { r.strict = !!a.value; return null; }
  if (a.type === 'cheat' && r.phase === 'lobby' && p.host) { r.cheat = !!a.value; return null; }
  if (a.type === 'look' && r.phase === 'lobby') { p.look = cleanLook(a.look); return null; }
  if (a.type === 'item') { p.item = itemId(a.item); return null; }
  if (a.type === 'use') return useItem(r, seat);
  if (a.type === 'gesture') { const e = gesture(r, seat, a.kind); if (!e) botsWatch(r, seat); return e; }
  if (a.type === 'catch') return catchCheat(r, seat);
  if (a.type === 'leave' && r.phase === 'lobby') { // освобождаем место, создателем становится следующий
    r.seats[seat] = null;
    const next = r.seats.find(q => q && !q.bot);
    if (!next) rooms.delete(r.code);
    else if (p.host) next.host = true;
    return null;
  }
  if (a.type === 'chat' && r.phase !== 'lobby') {
    const text = String(a.text ?? '').replace(/\s+/g, ' ').trim().slice(0, CHAT_MAX);
    if (!text) return null;
    if (p.chat && Date.now() - p.chat.at < 1000) return 'Не так часто';
    p.chat = { text, at: Date.now() };
    say(r, `${p.name}: «${text}»`);
    setTimeout(() => broadcast(r), CHAT_MS + 30); // убрать реплику со стола
    return null;
  }
  if (a.type === 'start' && r.phase === 'lobby') {
    if (!p.host) return 'Только создатель комнаты';
    if (r.seats.includes(null)) return 'Нужно 4 игрока';
    const toss = a.byAces ?? r.toss;
    if (toss) drawTeams(r);
    startMatch(r);
    if (toss) showAces(r);
    return null;
  }
  if (a.type === 'nextHand' && r.phase === 'handEnd') {
    r.dealer = r.chooser; r.chooser = next(r.dealer); prepare(r); return null;
  }
  if (a.type === 'newMatch' && r.phase === 'gameOver') { startMatch(r); return null; }
  if (r.turn !== seat) return 'Сейчас не ваш ход';
  if (a.type === 'deal' && r.phase === 'choose') {
    if (!Object.hasOwn(MODES, a.mode)) return 'Неизвестная раздача';
    deal(r, a.mode); return null;
  }
  if (a.type === 'bid' && r.phase === 'bid') {
    const n = a.n;
    if (!Number.isInteger(n) || n < 0 || n > maxTrumps(r.hands[seat])) return 'Столько козырей у вас нет';
    r.bids[seat] = n;
    r.says[seat] = bidPhrase(n, r.hands[seat].length);
    say(r, `${p.name}: ${n || 'пас'}`);
    afterBid(r); return null;
  }
  if (a.type === 'trump' && r.phase === 'trump') {
    if (!r.options.includes(a.suit)) return 'Эту масть назвать нельзя';
    r.trump = a.suit;
    say(r, `${p.name} хвалит: ${SUIT_NAME[a.suit]}`);
    if (r.fromDeal) finishTrick(r); else { r.phase = 'play'; r.turn = seat; }
    return null;
  }
  if (a.type === 'play' && r.phase === 'play') {
    const hand = r.hands[seat];
    const cheating = r.cheat && slyCards(hand, r.table, r.trump).includes(a.card);
    if (!cheating && !legal(hand, r.table, r.trump, mustFollow(r)).includes(a.card)) return 'Этой картой ходить нельзя';
    const trick = r.tricks[0] + r.tricks[1];
    if (cheating) {
      const g = group(r.table[0].card, r.trump);
      if (!r.sly.some(x => x.seat === seat && x.suit === g && !x.shown)) r.sly.push({ seat, suit: g, card: a.card, proof: null, shown: 0, trick: null, caught: false });
    }
    // игрок показал масть, которую раньше «не имел»: теперь его можно спалить
    for (const x of r.sly)
      if (x.seat === seat && !x.shown && x.suit === group(a.card, r.trump)) { x.shown = Date.now(); x.proof = a.card; x.trick = trick; botsSpot(r, x); }
    hand.splice(hand.indexOf(a.card), 1);
    r.table.push({ seat, card: a.card });
    if (r.table.length === 4) finishTrick(r); else r.turn = next(seat);
    return null;
  }
  return 'Сейчас так нельзя';
}

// Жеребьёвка: карты по кругу, пока тузы одного цвета не выпадут двум разным игрокам.
function drawTeams(r) {
  for (;;) {
    const d = shuffle(), aces = [];
    for (let i = 0; i < d.length; i++) {
      if (rank(d[i]) !== 'A') continue;
      const s = i % 4, red = 'HD'.includes(suit(d[i]));
      const mate = aces.find(x => x.red === red && x.s !== s);
      if (mate) {
        const pair = [mate.s, s], rest = [0, 1, 2, 3].filter(x => !pair.includes(x));
        const old = r.seats.slice();
        r.seats = [old[pair[0]], old[rest[0]], old[pair[1]], old[rest[1]]];
        say(r, `Тузы одного цвета: ${old[pair[0]].name} и ${old[pair[1]].name} играют вместе`);
        return;
      }
      aces.push({ s, red });
    }
  }
}

function botAction(r, s) {
  const h = r.hands[s];
  if (r.phase === 'choose') return { type: 'deal', mode: Object.keys(MODES)[crypto.randomInt(Object.keys(MODES).length)] };
  if (r.phase === 'bid') { const m = maxTrumps(h); return { type: 'bid', n: m >= 3 ? m : 0 }; }
  if (r.phase === 'trump') return { type: 'trump', suit: r.options[0] };
  const ok = legal(h, r.table, r.trump, mustFollow(r));
  const cost = c => (POINTS[rank(c)] || 0) * 20 + (isTrump(c, r.trump) ? 15 : 0) + RANKS.indexOf(rank(c));
  const cheap = list => list.slice().sort((x, y) => cost(x) - cost(y));
  if (!r.table.length) return { type: 'play', card: cheap(ok)[0] };
  if (teamOf(trickWinner(r.table, r.trump)) === teamOf(s)) {
    const give = ok.filter(c => !isTrump(c, r.trump)).sort((x, y) => (POINTS[rank(y)] || 0) - (POINTS[rank(x)] || 0));
    return { type: 'play', card: give[0] || cheap(ok)[0] };
  }
  const wins = c => trickWinner([...r.table, { seat: s, card: c }], r.trump) === s;
  const beat = ok.filter(wins);
  // изредка бот и сам мухлюет, если честно взятку не взять
  if (r.cheat && !beat.length) {
    const sly = slyCards(h, r.table, r.trump).filter(wins);
    if (sly.length && crypto.randomInt(5) === 0) return { type: 'play', card: cheap(sly)[0] };
  }
  return { type: 'play', card: cheap(beat.length ? beat : ok)[0] };
}

function scheduleBot(r) {
  const s = r.turn;
  if (r.botTimer || r.quit || s == null || r.phase === 'lobby' || !r.seats[s] || !r.seats[s].bot) return;
  r.botTimer = setTimeout(() => {
    r.botTimer = null;
    if (r.quit) return;
    if (r.turn != null && r.seats[r.turn].bot) act(r, r.turn, botAction(r, r.turn));
    broadcast(r);
  }, BOT_DELAY * (r.phase === 'choose' || (r.phase === 'bid' && s === r.chooser) || (r.phase === 'trump' && r.dispute) ? 3 : 1)
    + (r.phase === 'bid' && r.dealtAt ? Math.max(0, DEAL_MS - (Date.now() - r.dealtAt)) : 0)); // боты ждут конца раздачи
}

// Что видит конкретный игрок: чужие карты и взятки не отправляются.
function view(r, seat) {
  const game = r.phase !== 'lobby';
  return {
    code: r.code, phase: r.phase, you: seat, host: !!r.seats[seat].host, strict: r.strict, private: !!r.private, toss: !!r.toss, decor: r.decor || null, cheat: r.cheat, log: r.log,
    quit: r.quit ? { names: r.quit.seats.map(s => r.seats[s].name), mine: r.quit.votes[seat] || null, voted: Object.keys(r.quit.votes).length, voters: humansAt(r).length } : null,
    seats: r.seats.map(p => p && { name: p.name, look: cleanLook(p.look), gesture: p.gesture || null, gestureMs: p.gesture ? Date.now() - p.gestureAt : 0, item: p.item >= 0 ? p.item : -1, left: leftOf(p), chat: p.chat && Date.now() - p.chat.at < CHAT_MS ? p.chat.text : null, goats: p.goats || 0,
      busted: p.busted && Date.now() - p.busted.at < CAUGHT_MS ? p.busted.why : null,
      using: p.usedAt && Date.now() - p.usedAt < USE_MS ? Date.now() - p.usedAt : null, online: p.bot || !!(p.streams && p.streams.size) }),
    ...(game && {
      dealer: r.dealer, chooser: r.chooser, turn: r.turn, trump: r.trump, caller: r.caller, dispute: r.dispute, toast: r.toast ? r.toast.seats : [],
      clink: r.clink ? { seats: r.clink.seats, ms: Date.now() - r.clink.at } : null, talk: r.talk, mult: r.mult, weather: r.weather, ask: r.ask, choice: r.choice, says: r.says,
      hand: r.hands[seat], counts: r.hands.map(h => h.length), table: r.table, bids: r.bids,
      tricks: r.tricks, trickMs: r.phase === 'trickEnd' ? Date.now() - r.trickAt : 0, pause: PAUSE, penalty: r.penalty, result: r.result, winner: r.winner,
      max: maxTrumps(r.hands[seat]),
      options: r.phase === 'trump' && r.turn === seat ? r.options : [],
      legal: r.phase === 'play' && r.turn === seat ? legal(r.hands[seat], r.table, r.trump, mustFollow(r)) : [],
      sly: r.cheat && r.phase === 'play' && r.turn === seat ? slyCards(r.hands[seat], r.table, r.trump) : [],
      dealNo: r.dealNo || 0, pack: r.pack || 9, chooser: r.chooser,
    }),
  };
}

function broadcast(r) {
  r.touched = Date.now();
  r.seats.forEach((p, s) => {
    if (!p || !p.streams) return;
    const msg = `data: ${JSON.stringify(view(r, s))}\n\n`;
    for (const res of p.streams) res.write(msg);
  });
  scheduleBot(r);
  botCheat(r);
  botUse(r);
}

// ---------- веб-сервер ----------
const PAGE = fs.readFileSync(path.join(__dirname, 'index.html'));
// страница берётся из сети, а без связи — из последней сохранённой копии; игру (/events, /api) не трогаем
const SW = `self.addEventListener('install', () => self.skipWaiting());
self.addEventListener('fetch', e => {
  const u = new URL(e.request.url);
  if (e.request.method !== 'GET' || u.origin !== location.origin || !(u.pathname === '/' || u.pathname.startsWith('/icon-'))) return;
  e.respondWith(fetch(e.request).then(res => {
    const copy = res.clone();
    if (res.ok) caches.open('kozel').then(c => c.put(u.pathname, copy));
    return res;
  }).catch(() => caches.match(u.pathname)));
});`;
const json = (res, code, data) => { res.writeHead(code, { 'Content-Type': 'application/json' }); res.end(JSON.stringify(data)); };
const findSeat = (r, token) => r.seats.findIndex(p => p && p.token === token);

// открытые комнаты для кнопки «Найти комнату»: без приватных и брошенных
function publicRooms() {
  return [...rooms.values()]
    .filter(r => !r.private && r.seats.some(p => p && p.streams && p.streams.size))
    .slice(-50).reverse()
    .map(r => ({
      room: r.code, host: (r.seats.find(p => p && p.host) || r.seats.find(p => p && !p.bot)).name,
      players: r.seats.filter(Boolean).length, playing: r.phase !== 'lobby',
      open: r.phase === 'lobby' && r.seats.includes(null), cheat: !!r.cheat,
    }));
}

function api(url, body, res) {
  if (url === '/api/list') return json(res, 200, { rooms: publicRooms() });
  const name = String(body.name || '').trim().slice(0, 16);
  if (url === '/api/create' || url === '/api/join') {
    if (!name) return json(res, 400, { error: 'Введите имя' });
    if (url === '/api/create' && rooms.size >= 500) return json(res, 503, { error: 'Слишком много комнат' });
    const r = url === '/api/create' ? newRoom() : rooms.get(String(body.room));
    if (!r) return json(res, 404, { error: 'Комната не найдена' });
    if (url === '/api/create') { r.private = body.private === true; r.decor = cleanDecor(body.decor); }
    const i = r.seats.indexOf(null);
    if (i < 0 || r.phase !== 'lobby') return json(res, 409, { error: 'Комната занята' });
    const token = crypto.randomBytes(16).toString('hex');
    r.seats[i] = { name, token, look: cleanLook(body.look), item: itemId(body.item), host: url === '/api/create', streams: new Set() };
    broadcast(r);
    return json(res, 200, { room: r.code, token });
  }
  const r = rooms.get(String(body.room));
  const seat = r ? findSeat(r, String(body.token)) : -1;
  if (seat < 0) return json(res, 404, { error: 'Комната не найдена' });
  const error = act(r, seat, body);
  if (error) return json(res, 400, { error });
  broadcast(r);
  json(res, 200, {});
}

function handle(req, res) {
  const url = new URL(req.url, 'http://x');
  if (req.method === 'GET' && url.pathname === '/') {
    res.writeHead(200, { 'Content-Type': 'text/html; charset=utf-8' });
    return res.end(PAGE);
  }
  if (req.method === 'GET' && url.pathname === '/manifest.json')
    return json(res, 200, { id: '/', name: 'Сиверский козёл', short_name: 'Козёл', lang: 'ru', start_url: '/', scope: '/', display: 'fullscreen', background_color: '#22100a', theme_color: '#22100a',
      icons: [192, 512].map(n => ({ src: `/icon-${n}.png`, sizes: `${n}x${n}`, type: 'image/png', purpose: 'any maskable' })) });
  if (req.method === 'GET' && url.pathname === '/sw.js') {
    res.writeHead(200, { 'Content-Type': 'text/javascript; charset=utf-8', 'Cache-Control': 'no-cache' });
    return res.end(SW);
  }
  const icon = req.method === 'GET' && /^\/icon-(192|512)\.png$/.exec(url.pathname);
  if (icon) return fs.readFile(path.join(__dirname, `icon-${icon[1]}.png`), (err, png) => {
    res.writeHead(err ? 404 : 200, { 'Content-Type': 'image/png' });
    res.end(png);
  });
  if (req.method === 'GET' && url.pathname === '/events') {
    const r = rooms.get(url.searchParams.get('room'));
    const seat = r ? findSeat(r, url.searchParams.get('token') || '') : -1;
    if (seat < 0) { res.writeHead(404); return res.end(); }
    const p = r.seats[seat];
    res.writeHead(200, { 'Content-Type': 'text/event-stream', 'Cache-Control': 'no-cache', 'X-Accel-Buffering': 'no' });
    p.streams.add(res);
    const ping = setInterval(() => res.write(': ping\n\n'), 20000);
    req.on('close', () => { clearInterval(ping); p.streams.delete(res); broadcast(r); });
    return broadcast(r);
  }
  if (req.method === 'POST' && url.pathname.startsWith('/api/')) {
    let raw = '';
    req.on('data', c => { raw += c; if (raw.length > 24000) req.destroy(); });
    req.on('end', () => {
      let body;
      try { body = JSON.parse(raw); } catch { return json(res, 400, { error: 'Ошибка запроса' }); }
      if (!body || typeof body !== 'object') return json(res, 400, { error: 'Ошибка запроса' });
      api(url.pathname, body, res);
    });
    return;
  }
  res.writeHead(404); res.end();
}

if (require.main === module) {
  setInterval(() => { for (const [k, r] of rooms) if (Date.now() - r.touched > 6 * 3600e3) rooms.delete(k); }, 3600e3);
  const port = process.env.PORT || 3000;
  http.createServer(handle).listen(port, () => console.log('Козёл: http://localhost:' + port));
}

module.exports = { handle, act, view, botAction, resolveBids, trickWinner, legal, penalty, drawTeams, newRoom, rooms };
