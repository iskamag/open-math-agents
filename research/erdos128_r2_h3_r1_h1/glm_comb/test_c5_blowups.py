"""Key test: is  min_{|S|=k} e(S) <= n^2/50  true for ALL 3-colourable TF graphs,
or only under alpha < 2n/5 ?

Test all C5 blow-ups with given part sizes, and all blow-ups of small bases.
"""
import numpy as np
from itertools import product
from core import (min_half_exact, alpha_exact, color3, blowup, family_values,
                  andrasfai, mobius, cycle, petersen, c5, d2_exact)


def test_c5_blowups(maxpart=8):
    print("C5 blow-ups: parts (s1..s5), n even")
    print(f"{'parts':20s} {'n':>3s} {'min/n^2':>9s} {'alpha/n':>8s} {'F1':>8s} {'Xu':>8s} {'min(F1,Xu)':>11s}")
    worst = (-1, None)
    for s in product(range(0, maxpart + 1), repeat=5):
        n = sum(s)
        if n < 4 or n % 2 or min(s) == 0:
            continue
        A, part = blowup(c5(), s)
        w = np.ones(n) / n
        mh = min_half_exact(A, w)
        al = alpha_exact(A, w)
        fv = family_values(A, np.array(part), w)
        if mh > worst[0]:
            worst = (mh, s, al, fv)
        if mh > 0.0199:
            print(f"{str(s):20s} {n:3d} {mh:9.6f} {al:8.4f} {fv['F1']:8.5f} {fv['Xu']:8.5f} {min(fv['F1'],fv['Xu']):11.6f}")
    print("WORST C5 blow-up:", worst[0], worst[1], "alpha/n=", round(worst[2], 4), "F1,Xu=", round(worst[3]['F1'], 5), round(worst[3]['Xu'], 5))


def test_base_blowups():
    print("\nBlow-ups of other bases (Petersen, A3, A4, Mob10, C7, C9):")
    bases = {"Petersen": petersen(), "A3": andrasfai(3), "A4": andrasfai(4),
             "Mob10": mobius(10), "C7": cycle(7), "C9": cycle(9), "C11": cycle(11)}
    for name, H in bases.items():
        h = H.shape[0]
        best = (-1, None, None)
        # integer blow-ups with total <= 24, even
        for mult in product(range(0, 5), repeat=h):
            n = sum(mult)
            if n < 4 or n % 2 or max(mult) == 0:
                continue
            A, part = blowup(H, mult)
            if not np.any(A):
                continue
            col = color3(A)
            if col is None:
                continue
            w = np.ones(n) / n
            mh = min_half_exact(A, w)
            if mh > best[0]:
                best = (mh, mult, alpha_exact(A, w))
        print(f"  {name}: worst min/n^2 = {best[0]:.6f} at mult={best[1]}, alpha/n={best[2]:.4f}")


if __name__ == "__main__":
    test_c5_blowups(8)
    test_base_blowups()
