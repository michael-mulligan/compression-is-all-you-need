#!/usr/bin/env python3
"""Paper §5.2: the Hodge (October release) and RH (Alpöge's release) works "share almost no code". A text comparison
that ignores names: declarations are split at column-0 keywords, comments stripped, every qualified identifier cut to
its last component and the declared name dropped.
  exact: share of Alpöge's declarations whose normalized text equals one of the October release's (record: 0.01%);
  near:  for Alpöge's declarations of >= 30 tokens under SUBTREE, the share of their 8-token shingles found anywhere
         in the October release (containment; record: median 0.10).
Usage: code_reuse.py GRH_SRC OAI_SRC [SUBTREE ...]     (GRH_SRC: the release's src/; OAI_SRC: openai/math lean/OAI)
"""
import hashlib
import os
import re
import sys
from collections import Counter, defaultdict

import numpy as np

KEYWORDS = ("theorem", "lemma", "def", "instance", "structure", "class", "inductive", "abbrev", "example", "opaque")
KW = re.compile(r"^(?:@\[[^\n]*\]\s*)?(?:(?:private|protected|noncomputable|unsafe|partial|nonrec)\s+)*("
                + "|".join(KEYWORDS) + r")\b", re.M)
TOK = re.compile(r"[A-Za-z_Ͱ-Ͽᴀ-ᶿ℀-⅏][\w'Ͱ-Ͽ₀-ₜᴀ-ᶿ℀-⅏!?]*(?:\.[A-Za-z_Ͱ-Ͽ][\w'Ͱ-Ͽ₀-ₜ!?]*)*|\d+|\S")


def declarations(path):
    """Normalized token lists of the declarations of a file."""
    s = open(path, encoding="utf-8", errors="replace").read()
    s = re.sub(r"--[^\n]*", " ", re.sub(r"/-.*?-/", " ", s, flags=re.S))
    starts = [m.start() for m in KW.finditer(s)]
    for a, b in zip(starts, starts[1:] + [len(s)]):
        t = TOK.findall(s[a:b])
        k = next((i for i, x in enumerate(t) if x in KEYWORDS), None)
        if k is None:
            continue
        named = k + 1 < len(t) and t[k + 1] not in (":", "(", "{", "[", "where")
        body = [x.rsplit(".", 1)[-1] if ("." in x and x[0] != ".") else x for x in t[k:]]
        yield body[:1] + body[2:] if named else body


def files(root):
    for d, _, fs in os.walk(root):
        for f in fs:
            if f.endswith(".lean"):
                yield os.path.join(d, f)


def h(words):
    return hashlib.blake2b(" ".join(words).encode(), digest_size=8).digest()


def shingles(body, k=8):
    return [int.from_bytes(h(body[i:i + k]), "little") for i in range(len(body) - k + 1)]


def main():
    grh, oai, subs = sys.argv[1], sys.argv[2], sys.argv[3:]
    exact, shing = set(), []
    for p in files(oai):
        for body in declarations(p):
            exact.add(h(body)); shing += shingles(body)
    shing = np.unique(np.array(shing, dtype=np.uint64))
    n, n_exact, cont = Counter(), Counter(), defaultdict(list)
    for p in files(grh):
        rel = os.path.relpath(p, grh)
        sub = next((s for s in subs if rel.startswith(s)), None)
        for body in declarations(p):
            n[rel.split(os.sep)[0]] += 1; n_exact[rel.split(os.sep)[0]] += h(body) in exact
            if sub and len(body) >= 30:
                s = np.unique(np.array(shingles(body), dtype=np.uint64))
                i = np.minimum(np.searchsorted(shing, s), len(shing) - 1)
                cont[sub].append(float((shing[i] == s).mean()))
    print(f"§5.2 exact copies of an October declaration: {sum(n_exact.values()):,} of {sum(n.values()):,} "
          f"({100 * sum(n_exact.values()) / sum(n.values()):.2f}%)")
    for s, v in cont.items():
        print(f"§5.2 near copies under {s}: median containment of 8-token shingles {np.median(v):.2f} ({len(v):,} declarations)")


if __name__ == "__main__":
    main()
