"""Ambient Hessian stability probe (and optional instability escape flows) for the
upper compressed-Jordan branch of Triang T(n) = R*1 (+) [n-2, 2], dim m = (n-1)(n-2)/2."""

from __future__ import annotations

import argparse
import json
import numpy as np
from scipy.optimize import minimize

from algebra_phases.core import (
    DATA_DIR,
    FastSphereHessian,
    find_triang_upper,
    loss_and_grad,
    pack,
    riemannian_stats,
    unpack,
)


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--ns", type=int, nargs="+", default=[7, 8, 9, 10, 11])
    ap.add_argument("--gamma-mult", type=float, default=1.0)
    ap.add_argument("--k", type=int, default=8)
    ap.add_argument("--tol", type=float, default=1e-7)
    ap.add_argument("--flows", action="store_true")
    ap.add_argument("--out", type=str, default="triang_low_results.json")
    args = ap.parse_args()

    rows = []
    for n in args.ns:
        Tc, gamma, ratio = find_triang_upper(n, gamma_mult=args.gamma_mult)
        m = Tc.shape[0]
        st = riemannian_stats(Tc, gamma=gamma)
        fsh = FastSphereHessian(Tc, gamma=gamma, shift=1.0)
        ev, vecs = fsh.smallest_normal_eigs(k=args.k, tol=args.tol, ncv=max(32, 3 * args.k + 10), return_vecs=True, seed=99)
        dhvs = [float(np.linalg.norm(np.einsum("abb->a", unpack(vecs[:, j], m))[1:])) for j in range(len(ev))]
        L = fsh.val
        row = {
            "n": n,
            "m": m,
            "D": fsh.D,
            "L": L,
            "grad_r": fsh.grad_r,
            "h2": fsh.h2,
            "sch_over_mat": ratio,
            "J_def": st["J_def"],
            "dim_aut": fsh.dim_aut,
            "eigs": [float(x) for x in ev],
            "eigs_over_L": [float(x / L) for x in ev],
            "dhV": dhvs,
        }
        if args.flows:
            u0 = pack(Tc)
            flow_final = []
            for mode_idx in range(min(2, len(ev))):
                if ev[mode_idx] >= 0:
                    continue
                for sgn in (1.0, -1.0):
                    v_init = u0 + sgn * 0.02 * vecs[:, mode_idx]
                    v_init /= np.linalg.norm(v_init)

                    def fj(v: np.ndarray):
                        vn = float(np.linalg.norm(v))
                        u = v / vn
                        val, g = loss_and_grad(unpack(u, m), gamma=gamma)
                        return val, (pack(g) - 4.0 * val * u) / vn

                    res = minimize(fj, v_init, jac=True, method="L-BFGS-B", options={"maxiter": 600, "ftol": 0.0, "gtol": 1e-8, "maxcor": 20})
                    flow_final.append({"mode": mode_idx, "sgn": sgn, "L_final": float(res.fun), "nit": int(res.nit)})
            row["flows"] = flow_final
        rows.append(row)
        print(f"T({n:2d}) m={m:3d} L={L:.6f} |g|={fsh.grad_r:.1e} sch/mat={ratio:+.4f} J={st['J_def']:.3f} aut={fsh.dim_aut} | eigs/L={[round(x, 4) for x in row['eigs_over_L'][:4]]}")

    DATA_DIR.mkdir(parents=True, exist_ok=True)
    (DATA_DIR / args.out).write_text(json.dumps({"gamma_mult": args.gamma_mult, "rows": rows}, indent=2) + "\n")


if __name__ == "__main__":
    main()
