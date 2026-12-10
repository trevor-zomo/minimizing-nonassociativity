"""Verify exact undeformed criticality and lowest normal Hessian eigenvalues of all
21 simple Euclidean Jordan algebras tested across all five JNW families under L_*,
record full dense normal spectra for D <= 850, and evaluate the Matsuo curve M_eta(S_10)."""

from __future__ import annotations

import json
import numpy as np

from algebra_phases.core import (
    DATA_DIR,
    FastSphereHessian,
    loss_and_grad,
    make_albert_j3_oct,
    make_herm_c,
    make_herm_h,
    make_matsuo_sn,
    make_spin,
    make_sym_jordan,
    norm2_jordan,
    pack,
    riemannian_stats,
    self_test,
    unpack,
)


def cluster_eigs(vals: np.ndarray, tol: float = 1e-5) -> list[list[float | int]]:
    out: list[list[float | int]] = []
    for v in np.sort(vals):
        if not out or abs(v - out[-1][0]) > tol:
            out.append([float(v), 1])
        else:
            out[-1][1] = int(out[-1][1]) + 1
    return [[round(v, 6), c] for v, c in out]


def run_jnw() -> tuple[list[dict], dict]:
    cases = [
        ("Spin(3)", "Spin", 2, 2, make_spin(4)),
        ("Spin(5)", "Spin", 2, 4, make_spin(6)),
        ("Spin(9)", "Spin", 2, 8, make_spin(10)),
        *[(f"Sym({n},R)", "Sym(n,R)", n, 1, make_sym_jordan(n)) for n in range(3, 11)],
        *[(f"Herm({n},C)", "Herm(n,C)", n, 2, make_herm_c(n)) for n in range(3, 8)],
        *[(f"Herm({n},H)", "Herm(n,H)", n, 4, make_herm_h(n)) for n in range(3, 7)],
        ("J_3(O)", "Albert", 3, 8, make_albert_j3_oct()),
    ]
    rows: list[dict] = []
    spectra: dict[str, list] = {}
    for name, family, n, beta, T in cases:
        m = T.shape[0]
        n2 = float(np.sum(T * T))
        assert abs(n2 - norm2_jordan(n, beta)) < 1e-11
        g_star = 1.5 / (m * (m - 1))
        st = riemannian_stats(T, gamma=g_star)
        L_th = beta * n * (m - 1) / (8.0 * m * n2)
        assert abs(st["L"] - L_th) < 1e-13
        fsh = FastSphereHessian(T, gamma=g_star, shift=1.0)
        ev = fsh.smallest_normal_eigs(k=6, tol=1e-7, maxiter=500, ncv=28)
        unnorm_lam = float(ev[0]) * n2
        unnorm_hw = 0.5 * beta * (n - 4.0 - 4.0 / beta)
        assert fsh.grad_r < 1e-14 and abs(unnorm_lam - unnorm_hw) < 1e-12
        status = "local_min" if ev[0] > 1e-8 else ("marginal" if abs(ev[0]) <= 1e-8 else "saddle")
        rows.append({
            "name": name,
            "family": family,
            "n": n,
            "beta": beta,
            "m": m,
            "dim_aut": fsh.dim_aut,
            "norm2": n2,
            "grad_r": fsh.grad_r,
            "J_def": st["J_def"],
            "L_star": st["L"],
            "L_std": st["L0"],
            "h2": st["h2"],
            "lam_min": float(ev[0]),
            "lam_min_unnorm": unnorm_lam,
            "lam_hw_unnorm": unnorm_hw,
            "status": status,
        })
        print(f"{name:10s} m={m:2d} aut={fsh.dim_aut:2d} |g|={fsh.grad_r:.1e} lam*||T||^2={unnorm_lam:+7.3f} [{status}]")
        if fsh.D <= 850 and name in {"Spin(3)", "Spin(5)", "Sym(3,R)", "Sym(4,R)", "Sym(5,R)", "Herm(3,C)", "Herm(4,C)", "Herm(3,H)"}:
            fsh_d = FastSphereHessian(T, gamma=g_star, shift=10.0)
            eye = np.eye(fsh_d.D)
            H = np.empty((fsh_d.D, fsh_d.D), dtype=np.float64)
            for i in range(fsh_d.D):
                Vp, rad, orb_T = fsh_d.project_tangent_tensor(unpack(eye[:, i], m))
                hv_p, _, _ = fsh_d.project_tangent_tensor(fsh_d.raw_hvp_tensor(Vp))
                H[:, i] = pack(hv_p + 10.0 * (rad * fsh_d.T + orb_T))
            n_norm = fsh_d.D - 1 - fsh_d.dim_orb
            spectra[name] = cluster_eigs(np.linalg.eigvalsh(0.5 * (H + H.T))[:n_norm] * n2)
    return rows, spectra


def run_matsuo_s10() -> list[dict]:
    etas = [-0.09, -0.06, -0.03, 0.0, 0.05, 0.10, 0.15, 0.20, 0.25, 0.30, 0.33, 0.35, 0.37, 0.40, 0.45, 0.50, 0.55, 0.60, 0.68, 0.75, 0.82, 0.90]
    m = 45
    g_star = 1.5 / (m * (m - 1))
    rows = []
    for eta in etas:
        T = make_matsuo_sn(10, eta)
        L_std = float(loss_and_grad(T)[0])
        L_star = float(loss_and_grad(T, gamma=g_star)[0])
        rows.append({"eta": eta, "L_std": L_std, "L_star": L_star})
    print(f"[OK] Computed Matsuo M_eta(S_10) curve ({len(rows)} points, m=45)")
    return rows


def main() -> None:
    self_test()
    DATA_DIR.mkdir(parents=True, exist_ok=True)
    rows, spectra = run_jnw()
    (DATA_DIR / "jordan_exact_results.json").write_text(json.dumps({"jnw_L_star": rows, "full_spectra": spectra}, indent=2) + "\n")
    matsuo = run_matsuo_s10()
    (DATA_DIR / "matsuo_s10.json").write_text(json.dumps({"n": 10, "m": 45, "points": matsuo}, indent=2) + "\n")


if __name__ == "__main__":
    main()
