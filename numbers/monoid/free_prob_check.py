"""Numeric check of the F_n probabilistic regime of Section 3.7 (Theorem free-probabilistic), n = 2.

The macro set is M = P u R as in the proof:
  P = words w of length >= 2 with least period <= B log(e + |w|), with C = 2.8 > 4 log 2 and B = 2C;
  R = each word of length l >= 2 independently with probability 1/log(e + l),
      decided by a keyed hash of the word, so every occurrence of a word gets the same answer.
A macro m of length r is a uniformly random word (its own membership is independent of its subwords').
For m and, recursively, every macro inside it that a shortest representation uses, compute
  W     = |m|_{G' \\ {m}}, the fewest generators whose concatenation is m;
  depth = 1 + min over those shortest representations of the largest macro depth (primitives 0).
Usage: python3 free_prob_check.py [--no-P] seed r1 r2 ...  prints "r W depth" for one random macro per r.
"""
import sys, math, random, hashlib
from functools import lru_cache

args = sys.argv[1:]
useP = "--no-P" not in args
args = [a for a in args if a != "--no-P"]
seed, rs = int(args[0]), [int(a) for a in args[1:]]
C = 2.8; B = 2 * C
KEY = seed.to_bytes(8, "little")
sys.setrecursionlimit(100000)

def in_R(w):
    h = int.from_bytes(hashlib.blake2b(w, digest_size=8, key=KEY).digest(), "little")
    return h / 2**64 < 1 / math.log(math.e + len(w))

def in_P(w):
    l = len(w); dmax = B * math.log(math.e + l)
    if l <= dmax: return True
    for d in range(1, int(dmax) + 1):
        if all(w[k] == w[k + d] for k in range(l - d)): return True
    return False

def run(m):
    r = len(m)
    @lru_cache(maxsize=None)
    def gen(i, j):                       # is m[i:j] a generator (primitive or macro)?
        if j - i == 1: return True
        w = m[i:j]
        return (useP and in_P(w)) or in_R(w)
    def d(i, j):                         # depth of the generator m[i:j]
        return 0 if j - i == 1 else solve(i, j)[1]
    @lru_cache(maxsize=None)
    def solve(i, j):                     # (W, depth) of the macro m[i:j], excluding m[i:j] itself
        splits = [k for k in range(i + 1, j) if gen(i, k) and gen(k, j)]
        if splits:
            return 2, 1 + min(max(d(i, k), d(k, j)) for k in splits)
        INF = 10**9                      # no two-piece representation: shortest segmentation by dynamic programming
        Lf = {i: 0}
        for b in range(i + 1, j + 1):
            Lf[b] = min(Lf[a] + 1 for a in range(i, b) if (a, b) != (i, j) and gen(a, b))
        W = Lf[j]
        Lb = {j: 0}
        for a in range(j - 1, i - 1, -1):
            Lb[a] = min(Lb[b] + 1 for b in range(a + 1, j + 1) if (a, b) != (i, j) and gen(a, b))
        D = {i: 0}
        for b in range(i + 1, j + 1):
            if Lf[b] + Lb[b] != W: continue
            D[b] = min(max(D[a], d(a, b)) for a in range(i, b)
                       if (a, b) != (i, j) and a in D and Lf[a] + 1 == Lf[b] and gen(a, b))
        return W, 1 + D[j]
    return solve(0, r)

rng = random.Random(seed)
for r in rs:
    m = bytes(rng.randrange(2) for _ in range(r))
    W, dep = run(m)
    print(r, W, dep, flush=True)
