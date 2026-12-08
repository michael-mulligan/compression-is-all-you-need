"""Numeric check of the A_1 regime paragraphs of Section 3.7 (Discriminating between regimes).

For a macro set M in A_1 = N (primitive 1), compute for every value v <= N:
  L[v]     = |v|_{G'}, the fewest generators of G' = {1} u M summing to v;
  D[v]     = min over optimal representations r of v of the largest macro depth in r (0 if r uses only 1);
and for each macro m:
  W[m]     = |m|_{G' \\ {m}}, the wrapped length;
  depth(m) = 1 + min over optimal representations r of m in G' \\ {m} of the largest macro depth in r.
A non-macro v >= 2 has wrapped length L[v] and depth 1 + D[v].
Every optimal representation of v is a coin c plus an optimal representation of v - c, so
D[v] = min over coins c with L[v-c] = L[v] - 1 of max(depth(c), D[v-c]).
"""
import math, sys
import numpy as np

INF = 10**9

def run(macros, N):
    macros = sorted(set(m for m in macros if 2 <= m <= N))
    is_macro = np.zeros(N + 1, bool); is_macro[macros] = True
    coins = np.array([1] + macros)
    dep = {1: 0}
    L = np.full(N + 1, INF, np.int64); L[0] = 0
    D = np.zeros(N + 1, np.int64)
    W = {}
    for v in range(1, N + 1):
        cs = coins[coins <= v]
        if is_macro[v]:
            cs = cs[cs < v]                      # representations of v that do not use v itself
        rest = v - cs
        Lr = L[rest]
        best = Lr.min() + 1
        sel = Lr == best - 1
        dc = np.array([dep[int(c)] for c in cs[sel]])
        dmin = int(np.maximum(dc, D[rest[sel]]).min())
        if is_macro[v]:
            W[v] = int(best); dep[v] = 1 + dmin
            L[v] = 1; D[v] = dep[v]
        else:
            L[v] = best; D[v] = dmin
    return L, D, W, dep

def generic(L, D, lo, hi, base):
    """mean wrapped length and depth of the non-macro values in [lo, hi), with log_base of the midpoint."""
    xs = np.arange(lo, hi)
    return float(L[xs].mean()), float((1 + D[xs]).mean()), math.log((lo + hi) / 2, base)

def fib(n):
    a, b = 0, 1
    for _ in range(n): a, b = b, a + b
    return a

if __name__ == "__main__":
    out = []
    # 1. place notation, b = 2, 3
    for b, N in [(2, 2**18), (3, 3**11)]:
        ms = [b**j for j in range(1, 40) if b**j <= N]
        L, D, W, dep = run(ms, N)
        out.append(f"place b={b}: W(b^j) = {[W[m] for m in ms]}; depth(b^j) = {[dep[m] for m in ms]}")
        for j in range(4, len(ms)):
            lo, hi = b**j, b**(j + 1)
            w, d, lg = generic(L, D, lo, hi, b)
            out.append(f"   generic x in [b^{j}, b^{j+1}): mean wrapped {w:.2f} (= {(w/(j+1)):.3f} per digit), depth {d:.2f}, log_b x ~ {lg:.2f}")
    # 2. Fibonacci odd-indexed, M = {F_{2j+1} : j >= 1}
    N = 10**6
    ms = [fib(2*j + 1) for j in range(1, 40) if fib(2*j + 1) <= N]
    L, D, W, dep = run(ms, N)
    out.append(f"fibonacci: m_j = {ms}")
    out.append(f"   W(m_j) = {[W[m] for m in ms]} (theorem: j+1)")
    out.append(f"   depth(m_j) = {[dep[m] for m in ms]} (theorem: j)")
    for j in range(4, len(ms) - 1):
        lo, hi = ms[j - 1], ms[j]
        w, d, lg = generic(L, D, lo, hi, (1 + 5**0.5) / 2)
        out.append(f"   generic x in [m_{j}, m_{j+1}): mean wrapped {w:.2f}, depth {d:.2f}, log_phi x ~ {lg:.1f}")
    # 3. double exponential b^{b^j}, j >= 0
    for b, N in [(2, 2**17), (3, 3**9 * 4)]:
        ms = [b**(b**j) for j in range(0, 6) if b**(b**j) <= N]
        L, D, W, dep = run(ms, N)
        out.append(f"double-log b={b}: m_j = {ms}; W = {[W[m] for m in ms]}; depth = {[dep[m] for m in ms]}")
        out.append(f"   predicted W = b^(b^(j-1)(b-1)) for j>=1: {[b**(b**(j-1)*(b-1)) for j in range(1, len(ms))]}")
    # 4. Waring, k = 2, 3: wrapped length of m^k vs g(k), depth of m^k vs m
    for k, N, g in [(2, 250_000, 4), (3, 1_000_000, 9)]:
        ms = [m**k for m in range(2, 10**4) if m**k <= N]
        L, D, W, dep = run(ms, N)
        Ws = [W[m] for m in ms]; ds = [dep[m] for m in ms]
        out.append(f"waring k={k}: m = 2..{len(ms)+1}; max W(m^k) = {max(Ws)} (g(k) = {g}); W counts {dict(sorted({w: Ws.count(w) for w in set(Ws)}.items()))}")
        out.append(f"   depth(m^k) for m = 2..21: {ds[:20]}")
        for lo in [2, 4, 8, 16, 32, 64, 128, 256]:
            sel = [ds[i] for i in range(len(ms)) if lo <= i + 2 < 2 * lo]
            if sel: out.append(f"   m in [{lo}, {2*lo}): depth mean {np.mean(sel):.2f}, max {max(sel)}, log2 m ~ {math.log2(1.5*lo):.2f}")
    print("\n".join(out))
