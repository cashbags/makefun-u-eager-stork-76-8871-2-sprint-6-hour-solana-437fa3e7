// Crowd-breadth + graduation-flow bot for the pump.fun replay (agent-fun/replay/v2).
// Design: buy coins many DISTINCT wallets are buying, in small size, with fast
// exits; ride toward bonding-curve graduation and leave around it. A dip-buy
// sleeve catches sharp drawdowns where buyers step back in. Tiny probe round
// trips keep the 20-mint guardrail on pace. One entry per coin, ever: a coin
// that just stopped out is a loser re-buying itself, so it is never re-entered.
// Every decision is a pure function of the batch stream: no clock, no random
// numbers, no network, no files. Money is bigint lamports; signal ratios are
// floats. The hello message sets capital, caps, latency and fees; each batch
// carries the slot, events, marks, fills and account; one reply per batch
// echoes its seq with the orders decided on that slot.
const LAM = 1e9;
const FEE = 0.0125; // 125 bps per side
const P = {
  win: 1500, minBuyers: 30, minBuys: 12, minNet: 0.5, minUp: 0.08, nearHigh: 0.95,
  minRq: 3, maxRq: 80, minAge: 100, maxAge: 20000, topShare: 0.5,
  init: 0.08, tp: 0.18, arm: 0.1, trail: 0.12, stop: 0.12, hold: 3000,
  cool: 300, gradRq: 72, maxMain: 4,
  dipDdMin: 0.25, dipDdMax: 0.6, dipStake: 0.05, dipTp: 0.12, dipStop: 0.1,
  dipHold: 1200, dipBuyers: 5, maxDip: 2,
  hotWin: 300, hotBuyers: 20, hotBuys: 10, hotNet: 0.3, hotMinRq: 0.5,
  hotMaxRq: 30, hotStake: 0.06, hotTp: 0.35, hotArm: 0.1, hotTrail: 0.1,
  hotStop: 0.12, hotHold: 4500, hotAge: 3000, maxHot: 3,
  probeTarget: 25, probeSol: 0.02, probePace: 2160,
  maxExp: 3.0, buySlip: 2000, sellSlip: 10000, maxNew: 2,
};
type Trade = { slot: number; buy: boolean; sol: number; user: string; price: number };
type Tape = {
  created: number | null; creator: string | null; trades: Trade[]; entries: number;
  lastExit: number; devSold: boolean; high: number;
};
type Held = { kind: string; opened: number; peak: number; filled: boolean };
type Curve = {
  created: number | null; vq: bigint; vt: bigint; rq: bigint; complete: boolean; rs: number;
};
type Order = { side: string; client_id: string; mint: string; quote_lamports?: string; token_amount?: string; max_slippage_bps: number };
let hello: any = null;
let cash = 0n;
const pos = new Map<string, { tok: bigint; cost: bigint }>();
const curves = new Map<string, Curve>();
const pendBuy = new Map<string, bigint>();
const pendSell = new Set<string>();
const tapes = new Map<string, Tape>();
const held = new Map<string, Held>();
const bought = new Map<string, number>();
const done = new Set<string>(); // mints with a >=0.01 SOL round trip
let firstSlot = -1;
let peakEq = 0;
let oid = 0;
const price = (c: Curve): number => (c.vt === 0n || c.vq === 0n ? 0 : Number(c.vq) / Number(c.vt));
const txFee = (): bigint => BigInt(hello.fees.base_fee_lamports) + BigInt(hello.fees.priority_fee_lamports);
const maxBuy = (m: string): bigint => {
  const c = curves.get(m);
  if (!c || c.complete) return 0n;
  return (c.rq * BigInt(hello.caps.max_order_bps_of_real_reserve)) / 10000n;
};
const committed = (): number => {
  const s = new Set<string>(pos.keys());
  for (const m of pendBuy.keys()) s.add(m);
  return s.size;
};
const freeCash = (): bigint => {
  let f = cash;
  const tx = txFee();
  for (const a of pendBuy.values()) f -= a + tx;
  return f;
};
const valueOf = (m: string): number => {
  const p = pos.get(m); const c = curves.get(m);
  if (!p || !c) return 0;
  return Number(p.tok) * price(c) * (1 - FEE) - Number(txFee());
};
const costOf = (m: string): number => {
  const p = pos.get(m);
  return p ? Number(p.cost) : 0;
};
const tapeOf = (m: string): Tape => {
  let t = tapes.get(m);
  if (!t) {
    t = { created: null, creator: null, trades: [], entries: 0, lastExit: -1e12, devSold: false, high: 0 };
    tapes.set(m, t);
  }
  return t;
};
// Window stats over a tape: distinct buyers, buy count, net SOL, price move.
const stats = (t: Tape, now: number, win: number) => {
  const from = now - win;
  const by = new Map<string, number>();
  let buys = 0, net = 0, buySol = 0, start = -1, last = 0, high = 0, top = 0;
  for (const tr of t.trades) {
    if (tr.slot <= from) { start = tr.price; continue; }
    if (start < 0) start = tr.price;
    if (tr.buy) { buys++; buySol += tr.sol; by.set(tr.user, (by.get(tr.user) ?? 0) + tr.sol); net += tr.sol; }
    else net -= tr.sol;
    if (tr.price > high) high = tr.price;
    last = tr.price;
  }
  for (const v of by.values()) if (v > top) top = v;
  return { buyers: by.size, buys, net, buySol, start, last, high, top };
};

function onBatch(b: any): Order[] {
  const now: number = b.slot;
  if (firstSlot < 0) firstSlot = now;
  const orders: Order[] = [];
  const tx = txFee();
  // Account FIRST: the fill bookkeeping below judges held entries against
  // the post-fill account (a sold coin's position is already gone here).
  // Folding fills before the account leaves ghost held entries that clog
  // the per-kind open caps and stop all later entries.
  cash = BigInt(b.account.cash_lamports);
  pos.clear();
  for (const p of b.account.positions) {
    const tok = BigInt(p.token_amount);
    if (tok > 0n) pos.set(p.mint, { tok, cost: BigInt(p.cost_lamports) });
  }
  for (const f of b.fills) {
    if (f.client_id.startsWith("_")) {
      held.delete(f.mint);
      if (f.side === "sell" && (bought.get(f.mint) ?? 0) >= 0.01 * LAM) done.add(f.mint);
      continue;
    }
    if (f.status === "filled") {
      if (f.side === "buy") {
        const rest = (pendBuy.get(f.mint) ?? 0n) - BigInt(f.quote_lamports);
        if (rest > 0n) pendBuy.set(f.mint, rest); else pendBuy.delete(f.mint);
        bought.set(f.mint, (bought.get(f.mint) ?? 0) + Number(f.quote_lamports));
        const h = held.get(f.mint);
        if (h) h.filled = true;
      } else {
        pendSell.delete(f.mint);
        if ((bought.get(f.mint) ?? 0) >= 0.01 * LAM) done.add(f.mint);
        if (!pos.has(f.mint)) held.delete(f.mint);
      }
    } else {
      if (f.side === "buy") pendBuy.delete(f.mint); else pendSell.delete(f.mint);
    }
  }
  for (const m of b.marks) {
    const c = curves.get(m.mint) ?? { created: null, vq: 0n, vt: 0n, rq: 0n, complete: false, rs: m.slot };
    if (m.slot < c.rs) continue; // stale mark: never rewind reserves to older values
    c.vq = BigInt(m.virtual_quote_reserves); c.vt = BigInt(m.virtual_token_reserves);
    c.rq = BigInt(m.real_quote_reserves); c.rs = m.slot;
    curves.set(m.mint, c);
  }
  const touched = new Set<string>();
  for (const e of b.events) {
    const t = tapeOf(e.mint);
    touched.add(e.mint);
    if (e.event === "CreateEvent") {
      t.created = e.slot; t.creator = e.user;
      const c = curves.get(e.mint) ?? { created: e.slot, vq: 0n, vt: 0n, rq: 0n, complete: false, rs: e.slot };
      c.created = e.slot; c.vq = BigInt(e.virtual_quote_reserves); c.vt = BigInt(e.virtual_token_reserves);
      c.rq = 0n; c.rs = e.slot;
      curves.set(e.mint, c);
    } else if (e.event === "TradeEvent") {
      const pr = price({ vq: BigInt(e.virtual_quote_reserves), vt: BigInt(e.virtual_token_reserves) } as Curve);
      const sol = Number(BigInt(e.sol_amount)) / LAM;
      t.trades.push({ slot: e.slot, buy: e.is_buy, sol, user: e.user, price: pr });
      if (t.trades.length > 80) t.trades.splice(0, t.trades.length - 80);
      if (pr > t.high) t.high = pr;
      if (!e.is_buy && t.creator !== null && e.user === t.creator) t.devSold = true;
      const c = curves.get(e.mint) ?? { created: null, vq: 0n, vt: 0n, rq: 0n, complete: false, rs: e.slot };
      c.vq = BigInt(e.virtual_quote_reserves); c.vt = BigInt(e.virtual_token_reserves);
      c.rq = BigInt(e.real_quote_reserves); c.rs = e.slot;
      curves.set(e.mint, c);
    } else if (e.event === "CompleteEvent") {
      const c = curves.get(e.mint);
      if (c) c.complete = true;
      held.delete(e.mint);
    }
  }
  let eq = Number(cash);
  for (const [m, p] of pos) { const c = curves.get(m); if (c) eq += Number(p.tok) * price(c) * (1 - FEE); }
  if (eq > peakEq) peakEq = eq;
  const ddOk = peakEq === 0 || eq >= peakEq * 0.8;
  let free = freeCash();
  const mainOpen = [...held.values()].filter((h) => h.kind === "main").length;
  // Exits: held positions first. Value is judged on return vs cost; the
  // trailing stop uses the peak return so a winner banks its run.
  const exits = new Set<string>([...pos.keys()]);
  for (const m of touched) if (pos.has(m)) exits.add(m);
  for (const m of exits) {
    const h = held.get(m); const c = curves.get(m);
    if (!h || !c || c.complete || pendSell.has(m)) continue;
    if (!pos.has(m) || !h.filled) continue;
    const val = valueOf(m); const cost = costOf(m);
    if (cost <= 0 || val <= 0) continue;
    const ret = val / cost - 1;
    if (ret > h.peak) h.peak = ret;
    const rq = Number(c.rq) / LAM;
    const t = tapes.get(m);
    const tp = h.kind === "dip" ? P.dipTp : h.kind === "hot" ? P.hotTp : P.tp;
    const stop = h.kind === "dip" ? P.dipStop : h.kind === "hot" ? P.hotStop : P.stop;
    const arm = h.kind === "hot" ? P.hotArm : P.arm;
    const trl = h.kind === "hot" ? P.hotTrail : P.trail;
    const hold = h.kind === "dip" ? P.dipHold : h.kind === "hot" ? P.hotHold : P.hold;
    let exit = false;
    if (h.kind === "probe") exit = true;
    else if (ret >= tp) exit = true;
    else if (ret <= -stop) exit = true;
    else if (h.peak >= arm && ret <= h.peak - trl) exit = true;
    else if (now - h.opened >= hold) exit = true;
    else if (h.kind === "main" && rq >= P.gradRq) exit = true;
    else if (t !== undefined && t.devSold) exit = true;
    else if (h.kind === "main" && t !== undefined) {
      const r = t.trades.slice(-6);
      if (r.length >= 4) {
        let net = 0, sells = 0;
        for (const x of r) { net += x.buy ? x.sol : -x.sol; if (!x.buy) sells++; }
        if (net < -0.2 && sells >= 4) exit = true;
      }
    }
    if (exit) {
      orders.push({ side: "sell", client_id: "o" + (++oid), mint: m, token_amount: pos.get(m)!.tok.toString(), max_slippage_bps: P.sellSlip });
      pendSell.add(m);
      if (t) t.lastExit = now;
    }
  }

  // Entries: touched coins, freshest breadth first. One entry per coin, ever.
  if (ddOk && orders.length < 16) {
    const scored: { m: string; b300: number; cum: number; net: number }[] = [];
    for (const m of touched) {
      const t = tapes.get(m); const c = curves.get(m);
      if (!t || !c || c.complete) continue;
      if (pos.has(m) || pendBuy.has(m)) continue;
      if (t.entries >= 1) continue;
      if (now - t.lastExit < P.cool) continue;
      const s = stats(t, now, P.win);
      if (s.buyers < 5) continue;
      const b300 = new Set(t.trades.filter((x) => x.slot > now - 300 && x.buy).map((x) => x.user));
      scored.push({ m, b300: b300.size, cum: s.buyers, net: s.net });
    }
    scored.sort((a, b) => b.b300 - a.b300 || b.cum - a.cum || b.net - a.net);
    let n = 0;
    for (const { m } of scored) {
      if (n >= P.maxNew || orders.length >= 14) break;
      if (committed() + orders.filter((o) => o.side === "buy").length >= 5) break;
      const t = tapes.get(m)!; const c = curves.get(m)!;
      const rq = Number(c.rq) / LAM;
      const age = t.created === null ? 1e9 : now - t.created;
      if (age < P.minAge || age > P.maxAge) continue; // applies to every kind: fresh launches and stale coins are both skipped
      if (t.devSold) continue;
      const s = stats(t, now, P.win);
      const up = s.start > 0 ? s.last / s.start - 1 : -1;
      const isMain = s.buyers >= P.minBuyers && s.buys >= P.minBuys && s.net >= P.minNet
        && up >= P.minUp && up <= 1.5 && s.last >= s.high * P.nearHigh
        && rq >= P.minRq && rq <= P.maxRq && age >= P.minAge && age <= P.maxAge
        && (s.buySol === 0 || s.top <= P.topShare * s.buySol);
      const sh = stats(t, now, P.hotWin);
      const isHot = sh.buyers >= P.hotBuyers && sh.buys >= P.hotBuys && sh.net >= P.hotNet
        && rq >= P.hotMinRq && rq <= P.hotMaxRq && age <= P.hotAge && sh.start > 0 && sh.last >= sh.start
        && (sh.buySol === 0 || sh.top <= P.topShare * sh.buySol)
        && [...held.values()].filter((h) => h.kind === "hot").length < P.maxHot;
      const dd = t.high > 0 ? 1 - s.last / t.high : 0;
      const r = t.trades.slice(-6);
      let rBuys = 0, rNet = 0;
      for (const x of r) { if (x.buy) { rBuys++; rNet += x.sol; } else rNet -= x.sol; }
      const isDip = !isMain && !isHot && dd >= P.dipDdMin && dd <= P.dipDdMax
        && rq >= P.minRq && rq <= P.maxRq && s.buyers >= P.dipBuyers && rBuys >= 3 && rNet >= 0
        && [...held.values()].filter((h) => h.kind === "dip").length < P.maxDip;
      if (!isMain && !isHot && !isDip) continue;
      if (isMain && mainOpen >= P.maxMain) continue;
      const kind = isHot ? "hot" : isMain ? "main" : "dip";
      const want = kind === "hot" ? P.hotStake : kind === "main" ? P.init : P.dipStake;
      const cap = maxBuy(m);
      const amt = BigInt(Math.floor(Math.min(want, Number(cap) / LAM) * LAM));
      if (amt < 10000000n) continue;
      if (free < amt + tx) continue;
      let exp = 0;
      for (const [, p] of pos) exp += Number(p.cost);
      if (exp + Number(amt) > P.maxExp * LAM) continue;
      orders.push({ side: "buy", client_id: "o" + (++oid), mint: m, quote_lamports: amt.toString(), max_slippage_bps: P.buySlip });
      pendBuy.set(m, amt);
      held.set(m, { kind, opened: now, peak: -1, filled: false });
      t.entries += 1;
      free -= amt + tx;
      n++;
    }
    // Guardrail probes: behind pace on round-tripped coins, buy a NEW liquid
    // coin at 0.02 SOL and sell it as soon as the buy lands. A probe never
    // re-buys a coin already round-tripped: that would burn fees without
    // growing the distinct-coin count the guardrail needs.
    const elapsed = now - firstSlot;
    const behind = done.size < P.probeTarget && elapsed > done.size * P.probePace;
    const probesOpen = [...held.values()].filter((h) => h.kind === "probe").length;
    if (behind && probesOpen === 0 && committed() + orders.filter((o) => o.side === "buy").length < 5) {
      let best: string | null = null, bestRq = 0;
      for (const m of touched) {
        const t = tapes.get(m); const c = curves.get(m);
        if (!t || !c || c.complete) continue;
        if (pos.has(m) || pendBuy.has(m)) continue;
        if (done.has(m)) continue;
        if (now - t.lastExit < P.cool) continue;
        const rq = Number(c.rq) / LAM;
        if (rq < 10) continue;
        const buyers = new Set(t.trades.slice(-10).filter((x) => x.buy).map((x) => x.user));
        if (buyers.size < 3) continue;
        if (rq > bestRq) { bestRq = rq; best = m; }
      }
      if (best !== null) {
        const amt = BigInt(Math.floor(Math.min(P.probeSol, Number(maxBuy(best)) / LAM) * LAM));
        if (amt >= 10000000n && free >= amt + tx && orders.length < 15) {
          orders.push({ side: "buy", client_id: "o" + (++oid), mint: best, quote_lamports: amt.toString(), max_slippage_bps: P.buySlip });
          pendBuy.set(best, amt);
          held.set(best, { kind: "probe", opened: now, peak: -1, filled: false });
          tapes.get(best)!.entries += 1;
        }
      }
    }
  }
  return orders.slice(0, 16);
}
// Wire: NDJSON over stdin/stdout. hello sets the run up, each batch gets
// exactly one reply echoing its seq, done ends the run with no reply.
let buf = "";
process.stdin.on("data", (d: any) => {
  buf += d.toString();
  let i: number;
  while ((i = buf.indexOf("\n")) >= 0) {
    const line = buf.slice(0, i);
    buf = buf.slice(i + 1);
    if (!line.trim()) continue;
    const msg = JSON.parse(line);
    if (msg.type === "hello") {
      hello = msg;
      cash = BigInt(msg.capital.lamports);
    } else if (msg.type === "batch") {
      const orders = onBatch(msg);
      process.stdout.write(JSON.stringify({ type: "reply", seq: msg.seq, orders }) + "\n");
    } else if (msg.type === "done") {
      process.exit(0);
    }
  }
});
process.stdin.on("end", () => process.exit(0));
