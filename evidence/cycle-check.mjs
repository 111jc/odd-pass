import assert from "node:assert/strict";

// Each generated rule has at most 12 moves, so a bit corresponds to a nimber
// within a 32-bit mask. The two sequences are computed from moves alone.
function mex(mask) {
  let j = 0;
  while ((mask & (1 << j)) !== 0) j++;
  return j;
}

function findCycle(moves, positiveHeap) {
  const width = moves.at(-1);
  const base = moves.length + 2;
  assert.ok(moves.length < 29);
  const g = [], h = [], seen = new Map();
  let word = "";
  for (let x = 0; ; x++) {
    if (x >= width) {
      // Past this point all moves and the pass are legal. Equal windows of
      // width max(moves) in the pair (g,h) determine identical futures.
      const window = word.slice(x - width, x);
      if (seen.has(window)) {
        const prior = seen.get(window);
        const start = prior - width;
        const period = x - prior;
        const get = (seq, t) => t < seq.length ? seq[t] : seq[start + (t - start) % period];
        return {start, period, g: t => get(g, t), h: t => get(h, t)};
      }
      seen.set(window, x);
    }
    let plainOptions = 0, passOptions = 0, hasRemoval = false;
    for (const s of moves) {
      if (s > x) break;
      hasRemoval = true;
      plainOptions |= 1 << g[x - s];
      passOptions |= 1 << h[x - s];
    }
    g.push(mex(plainOptions));
    if (positiveHeap ? x > 0 : hasRemoval) passOptions |= 1 << g[x];
    h.push(mex(passOptions));
    word += String.fromCharCode(base * g[x] + h[x]);
  }
}

function observe(moves, positiveHeap) {
  const {start, period, g, h} = findCycle(moves, positiveHeap);
  let hp = 1;
  for (; hp <= period; hp++) {
    let repeats = true;
    for (let j = 0; j < period; j++) {
      if (h(start + j) !== h(start + j + hp)) { repeats = false; break; }
    }
    if (repeats) break;
  }
  let firstPeriodic = start;
  while (firstPeriodic > 0 && h(firstPeriodic - 1) === h(firstPeriodic - 1 + hp)) {
    firstPeriodic--;
  }
  // Once x-max(moves) is on the cycle, both mex tests are periodic.
  // Inspect the whole transient and one complete cycle of such tests.
  const stableOptions = start + moves.at(-1);
  const rows = [];
  let lastFailure = -1;
  for (let x = 0; x < stableOptions + period; x++) {
    let down = 0, up = 0, ordinaryUp = 0;
    for (const s of moves) {
      if (s <= x) down |= 1 << h(x - s);
      up |= 1 << h(x + s);
      ordinaryUp |= 1 << g(x + s);
    }
    assert.equal(mex(ordinaryUp), g(x));
    const omissionFails = mex(down) !== h(x), reverseFails = mex(up) !== h(x);
    if (omissionFails || reverseFails) {
      assert.ok(x < stableOptions, "unexpected recurrent failure");
      lastFailure = x;
    }
    rows.push([g(x), h(x), omissionFails, reverseFails]);
  }
  return {g, h, rows, hp, firstPeriodic, firstBoth: lastFailure + 1};
}

let games = 0, comparisons = 0;
function check(D, a, positiveHeap) {
  const game = observe(D.map(s => a * s), positiveHeap);
  const M = D.at(-1), members = new Set(D), pal = new Set(), bits = [];
  for (let s = 1; s <= M; s += 2) {
    bits.push(Number(members.has(s)));
    if (bits.join("") === bits.slice().reverse().join("")) pal.add(bits.length);
  }
  const delta = Number(pal.has(bits.length));
  assert.equal(game.hp, 2 * a);
  assert.equal(game.firstPeriodic, positiveHeap ? a*M+1 : a*(M+1));
  assert.equal(game.firstBoth, positiveHeap ? a*(M+delta)+1 : a*(M+delta+1));
  for (let x = 0; x < game.rows.length; x++) {
    const q = Math.floor(x/a), parity = q%2;
    const live = positiveHeap && x%a !== 0;
    const inD = members.has(q);
    const expectedH = live ? 1-parity : q === 0 ? 0 : parity === 0 ? 1 : inD ? 2 : 0;
    const expectedOmit = live ? q === 0 : q === 1 || (q%2 === 0 && pal.has(q/2));
    const [g,h,omit,reverse] = game.rows[x];
    if (g !== parity || h !== expectedH || omit !== expectedOmit || reverse !== (!live && inD)) {
      throw new Error(JSON.stringify({D,a,positiveHeap,x,g,h,omit,reverse}));
    }
  }
  games++;
  comparisons += game.rows.length;
}

for (let mask = 0; mask < 2**11; mask++) {
  const D = [1];
  for (let j = 0; j < 11; j++) if (mask & (1 << j)) D.push(3 + 2*j);
  for (const a of [1,2,4,8]) for (const mode of [true,false]) check(D,a,mode);
}
const exhaustive = games;
for (const n of [1,2,3,10,31,47]) for (const d of [1,2,4,10,31,47]) {
  for (const a of [3,13]) for (const mode of [false,true]) check([1,2*n+1,2*(n+d)+1],a,mode);
}
console.log(JSON.stringify({exhaustive, extra:games-exhaustive, games, comparisons}));

for (const [moves,x,positiveHeap] of [
  [[1,3,5],6,true], [[1,5,9],10,true],
  [[2,14,18],19,true], [[2,14,18],19,false]
]) {
  const game = observe(moves,positiveHeap);
  const down = moves.filter(s => s <= x).map(s => game.h(x-s));
  const up = moves.map(s => game.h(x+s));
  const valuesMex = vs => mex(vs.reduce((m,v) => m | (1 << v),0));
  console.log(JSON.stringify({moves,x,positiveHeap,g:game.g(x),h:game.h(x),down,
    downMex:valuesMex(down),up,upMex:valuesMex(up),period:game.hp,
    firstPeriodic:game.firstPeriodic,firstBoth:game.firstBoth}));
}
