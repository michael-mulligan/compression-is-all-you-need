#!/usr/bin/env python3
"""Paper §3.7, Waring macros: "depth(m^k) grows like c log2 m, with c ≈ 1.2, 3.3 and 1.2" (k = 2, 3, 4; m up to 2000,
464, 100). Least-squares slope of depth on log2 m over the output of waring_depth.c ("m W depth" per line).

Usage: waring_fit.py FILE_k2 FILE_k3 FILE_k4      e.g. ./waring_depth 2 4000000 > k2.txt (N = 10^8 for k = 3, 4)
"""
import sys

import numpy as np

for lo in (8, 16):
    out = []
    for path in sys.argv[1:]:
        a = np.loadtxt(path)
        sel = a[:, 0] >= lo
        out.append(f"{np.polyfit(np.log2(a[sel, 0]), a[sel, 2], 1)[0]:.2f} (m <= {int(a[:, 0].max())})")
    print(f"m >= {lo}: c = " + ", ".join(out))
