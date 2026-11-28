"""Weighted SA: try to break the conjecture  min(F1_sort, X_u) <= 1/50
and  exact min_half <= 1/50, over all 3-colourable TF weighted graphs.
"""
import numpy as np
import search
from core import min_half_exact, alpha_exact, d2_exact


def run(m, objective, steps, seeds, constraints=None, label=""):
    best = (-1, None, None)
    for sd in range(seeds):
        v, st, d = search.sa_weighted(m=m, steps=steps, seed=sd * 101 + m,
                                      objective=objective, constraints=constraints,
                                      exact=True)
        if v > best[0]:
            best = (v, st, d)
    A, w, part = best[1]
    print(f"[{label}] m={m} obj={objective}: best = {best[0]:.6f}")
    print("   A =", A.astype(int).tolist())
    print("   part =", part.tolist(), " w =", np.round(w, 4).tolist())
    dd = {k: (round(v, 5) if isinstance(v, float) else v) for k, v in best[2].items() if k != "Xu_all"}
    print("   d =", dd)
    return best


if __name__ == "__main__":
    import sys
    which = sys.argv[1] if len(sys.argv) > 1 else "quick"
    if which == "quick":
        for m in [6, 7, 8]:
            run(m, "families", 1200, 3, None, "unconstrained")
    elif which == "exact":
        for m in [7, 8]:
            run(m, "exact", 1200, 3, None, "unconstrained-exact")
    elif which == "h1":
        cons = dict(alpha_cap=0.4)
        for m in [8, 9]:
            run(m, "exact", 1500, 3, cons, "alpha<=0.40")
        cons = dict(alpha_cap=0.39)
        for m in [8, 9]:
            run(m, "exact", 1500, 3, cons, "alpha<=0.39")
