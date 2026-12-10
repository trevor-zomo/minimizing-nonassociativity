"""Unbiased and h^2-biased random-start L-BFGS-B sweeps on S(Sym^3(R^m))."""

from __future__ import annotations

import argparse
import json
import math
import numpy as np
from scipy.optimize import minimize

from algebra_phases.core import DATA_DIR, loss_and_grad, pack, riemannian_stats, sym3, unpack


def run_sweep(m: int, n_seeds: int, alpha_mult: float, gamma_mult: float, trace_mix: float = 0.0, maxiter: int = 450, gtol: float = 1e-8) -> list[dict]:
    rng = np.random.default_rng(1000 + m + int(round(100 * alpha_mult)) + int(round(1000 * trace_mix)))
    D = m * (m + 1) * (m + 2) // 6
    alpha = alpha_mult * 2.0 / (m - 2)
    gamma = gamma_mult / (m * (m - 1))
    e0 = np.zeros(m)
    e0[0] = 1.0
    u_tr = pack(sym3(e0[:, None, None] * np.eye(m)[None, :, :]))
    u_tr /= np.linalg.norm(u_tr)
    rows = []
    for s in range(n_seeds):
        z = rng.standard_normal(D)
        z /= np.linalg.norm(z)
        v0 = z if trace_mix == 0.0 else (trace_mix * u_tr + math.sqrt(1.0 - trace_mix**2) * z)

        def fj(v: np.ndarray):
            vn = float(np.linalg.norm(v))
            u = v / vn
            val, g = loss_and_grad(unpack(u, m), alpha=alpha, gamma=gamma)
            return val, (pack(g) - 4.0 * val * u) / vn

        res = minimize(fj, v0, jac=True, method="L-BFGS-B", options={"maxiter": maxiter, "ftol": 0.0, "gtol": gtol, "maxcor": 20})
        T = unpack(res.x / np.linalg.norm(res.x), m)
        st = riemannian_stats(T, alpha=alpha, gamma=gamma)
        rows.append({"seed": s, "nit": int(res.nit), **st})
    n_traps = sum(r["L"] > 1e-4 for r in rows)
    print(f"m={m:2d} alpha={alpha_mult:.2f}x gamma={gamma_mult:.2f}x mix={trace_mix:.2f}: traps={n_traps}/{n_seeds} max_L={max(r['L'] for r in rows):.2e}")
    return rows


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--ms", type=int, nargs="+", default=[8, 15, 25, 36, 45, 50])
    ap.add_argument("--seeds", type=int, default=4)
    ap.add_argument("--alpha-mult", type=float, default=1.0)
    ap.add_argument("--gamma-mult", type=float, default=1.0)
    ap.add_argument("--trace-mix", type=float, default=0.0)
    ap.add_argument("--out", type=str, default="random_basins_custom.json")
    args = ap.parse_args()
    out = {str(m): run_sweep(m, args.seeds, args.alpha_mult, args.gamma_mult, args.trace_mix) for m in args.ms}
    DATA_DIR.mkdir(parents=True, exist_ok=True)
    (DATA_DIR / args.out).write_text(json.dumps(out, indent=2) + "\n")


if __name__ == "__main__":
    main()
