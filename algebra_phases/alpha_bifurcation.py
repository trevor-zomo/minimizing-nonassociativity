"""Exact closed-form reduced (a, b, c) energy for trace-deformed simple Euclidean Jordan
algebras J_n(F_beta), universal saddle-node curve alpha_c / alpha_std -> g_m / (2 g_m + 3),
ambient Sym(9, R) stability sweep, and optional Sym(9, R) basin capture-radius test."""

from __future__ import annotations

import argparse
import json
import math
import numpy as np
from scipy.optimize import minimize

from algebra_phases.core import (
    DATA_DIR,
    FastSphereHessian,
    loss_and_grad,
    make_herm_c,
    make_sym_jordan,
    pack,
    sym3,
    unpack,
)


def red_val_grad_hess(a: float, b: float, n: int, beta: int, am: float, gm: float):
    """Exact value, gradient, and Hessian of L_{alpha, gamma}(a, b, 1) / ||T(a, b, 1)||_F^4
    where alpha = am * 2/(m-2) and gamma = gm / (m(m-1))."""
    m = n + beta * n * (n - 1) // 2
    d = float(m - 1)
    kappa = (n - 2.0) * (beta * n + 4.0) / (4.0 * n)
    ns2 = d * kappa
    lam_g0 = 1.0 + beta * (n - 2.0) / 4.0
    rho0 = beta * n / 4.0
    I2_star = 0.25 * ns2 * (4.0 * lam_g0 - 12.0 / n - 2.0 * rho0)
    c4 = d * kappa * kappa - I2_star
    c_r = (am - 1.0) * 2.0 / (m - 2.0)
    c_s = (gm - 1.0) / (m * (m - 1.0)) - c_r / m

    def mul(p: dict, q: dict) -> dict:
        r: dict[tuple[int, int], float] = {}
        for (i1, j1), v1 in p.items():
            for (i2, j2), v2 in q.items():
                r[(i1 + i2, j1 + j2)] = r.get((i1 + i2, j1 + j2), 0.0) + v1 * v2
        return r

    def psum(*ps: tuple[dict, float]) -> dict:
        r: dict[tuple[int, int], float] = {}
        for p, s in ps:
            if s == 0.0:
                continue
            for k, v in p.items():
                r[k] = r.get(k, 0.0) + v * s
        return r

    L = {(4, 0): d * (d + 1.0), (3, 1): -4.0 * d, (2, 2): 2.0 * d, (2, 0): -2.0 * ns2, (0, 0): c4}
    R_uu = {(1, 1): d, (2, 0): -d}
    R_xx = {(1, 1): 1.0, (2, 0): d - 2.0, (0, 0): -kappa}
    s_p = {(1, 1): 2.0 * d, (2, 0): d * (d - 3.0), (0, 0): -ns2}
    P = psum((L, 1.0), (mul(R_uu, R_uu), c_r), (mul(R_xx, R_xx), c_r * d), (mul(s_p, s_p), c_s))
    Q = {(0, 2): 1.0, (2, 0): 3.0 * d, (0, 0): ns2}

    def eval_p(p: dict, x: float, y: float):
        f = fx = fy = fxx = fxy = fyy = 0.0
        for (i, j), v in p.items():
            xi = x**i if i else 1.0
            yj = y**j if j else 1.0
            f += v * xi * yj
            if i >= 1:
                fx += v * i * (x ** (i - 1)) * yj
            if j >= 1:
                fy += v * j * xi * (y ** (j - 1))
            if i >= 2:
                fxx += v * i * (i - 1) * (x ** (i - 2)) * yj
            if i >= 1 and j >= 1:
                fxy += v * i * j * (x ** (i - 1)) * (y ** (j - 1))
            if j >= 2:
                fyy += v * j * (j - 1) * xi * (y ** (j - 2))
        return f, np.array([fx, fy]), np.array([[fxx, fxy], [fxy, fyy]])

    pv, pg, ph = eval_p(P, a, b)
    qv, qg, qh = eval_p(Q, a, b)
    f = pv / (qv * qv)
    g = (pg * qv - 2.0 * pv * qg) / (qv**3)
    h = (
        ph / (qv * qv)
        - 2.0 * (np.outer(pg, qg) + np.outer(qg, pg)) / (qv**3)
        - 2.0 * pv * qh / (qv**3)
        + 6.0 * pv * np.outer(qg, qg) / (qv**4)
    )
    return f, g, h


def solve_ab(n: int, beta: int, am: float, gm: float, z0: np.ndarray) -> tuple[np.ndarray, bool]:
    z = z0.copy()
    for _ in range(40):
        _, g, H = red_val_grad_hess(float(z[0]), float(z[1]), n, beta, am, gm)
        if float(np.linalg.norm(g)) < 1e-13:
            return z, True
        try:
            dz = -np.linalg.solve(H, g)
        except np.linalg.LinAlgError:
            return z, False
        nrm_rel = float(np.linalg.norm(dz)) / max(1.0, float(np.linalg.norm(z)))
        if nrm_rel > 0.5:
            dz *= 0.5 / nrm_rel
        z = z + dz
        if nrm_rel < 1e-13:
            _, g2, _ = red_val_grad_hess(float(z[0]), float(z[1]), n, beta, am, gm)
            return z, float(np.linalg.norm(g2)) < 1e-11
    _, g, _ = red_val_grad_hess(float(z[0]), float(z[1]), n, beta, am, gm)
    return z, float(np.linalg.norm(g)) < 1e-11


def fold_alpha_mult(n: int, beta: int, gm: float) -> tuple[float, float]:
    z = np.array([1.0 / math.sqrt(n), 1.0 / math.sqrt(n)])
    gs = np.geomspace(1.5, gm, 22) if gm > 1.5 else np.linspace(1.5, gm, 18)
    for gc in gs:
        z, ok = solve_ab(n, beta, 1.0, float(gc), z)
        assert ok
    am, step = 1.0, 0.04
    while step > 1e-9 and am > 0.0:
        zt, ok = solve_ab(n, beta, am - step, gm, z)
        if ok and float(np.linalg.norm(zt - z)) / max(1.0, float(np.linalg.norm(z))) < 0.3:
            ev = np.linalg.eigvalsh(red_val_grad_hess(float(zt[0]), float(zt[1]), n, beta, am - step, gm)[2])
            if ev[0] > 0.0:
                am -= step
                z = zt
                continue
        step *= 0.5
    m = n + beta * n * (n - 1) // 2
    d = m - 1
    kappa = (n - 2.0) * (beta * n + 4.0) / (4.0 * n)
    I0 = float(z[1] ** 2 + 3.0 * d * z[0] ** 2 + d * kappa)
    h2 = float((z[1] + d * z[0]) ** 2 / I0)
    return max(0.0, float(am)), h2


def verify_reduced_formula() -> None:
    for n, beta, T0 in [(5, 1, make_sym_jordan(5)), (4, 2, make_herm_c(4))]:
        m = T0.shape[0]
        u = np.zeros(m)
        u[:n] = 1.0 / math.sqrt(n)
        P0 = np.eye(m) - np.outer(u, u)
        T_star = np.einsum("ia,jb,kc,abc->ijk", P0, P0, P0, T0, optimize=True)
        T_cr = 3.0 * sym3(u[:, None, None] * P0[None, :, :])
        T_u3 = np.einsum("a,b,c->abc", u, u, u)
        a, b, am, gm = 0.37, 0.61, 0.73, 1.41
        T = b * T_u3 + a * T_cr + T_star
        T /= np.linalg.norm(T)
        v_full, _ = loss_and_grad(T, alpha=am * 2.0 / (m - 2), gamma=gm / (m * (m - 1)))
        v_red, _, _ = red_val_grad_hess(a, b, n, beta, am, gm)
        assert abs(v_full - v_red) < 1e-13
    print("[OK] Reduced (a, b, c) energy matches full 3-tensor loss to <1e-13")


def sym9_ambient_scan() -> dict:
    n, m = 9, 45
    a_std = 2.0 / (m - 2)
    g_std = 1.0 / (m * (m - 1))
    T0 = make_sym_jordan(n)
    u = np.zeros(m)
    u[:n] = 1.0 / math.sqrt(n)
    P0 = np.eye(m) - np.outer(u, u)
    T_star = np.einsum("ia,jb,kc,abc->ijk", P0, P0, P0, T0, optimize=True)
    T_cr = 3.0 * sym3(u[:, None, None] * P0[None, :, :])
    T_u3 = np.einsum("a,b,c->abc", u, u, u)
    ns2 = float(np.sum(T_star * T_star))

    def scan(gm: float, ams: list[float], shift: float) -> list[dict]:
        z = np.array([1.0 / 3.0, 1.0 / 3.0])
        gs = np.geomspace(1.5, gm, 24) if gm > 1.5 else np.linspace(1.5, gm, 12)
        for gc in gs:
            z, _ = solve_ab(n, 1, 1.0, float(gc), z)
        out = []
        for am in ams:
            zt, ok = solve_ab(n, 1, am, gm, z)
            if not ok:
                continue
            z = zt
            T = float(z[1]) * T_u3 + float(z[0]) * T_cr + T_star
            n2 = float(np.sum(T * T))
            fsh = FastSphereHessian(T / math.sqrt(n2), alpha=am * a_std, gamma=gm * g_std, shift=shift)
            ev = fsh.smallest_normal_eigs(k=2, tol=1e-6)
            out.append({
                "alpha_mult": am,
                "L": fsh.val,
                "grad_r": fsh.grad_r,
                "dim_aut": fsh.dim_aut,
                "h2": fsh.h2,
                "c_frac": ns2 / n2,
                "lam_min": float(ev[0]),
                "lam6_pred": 0.5 / n2,
            })
        return out

    return {
        "fold_gm1": fold_alpha_mult(9, 1, 1.0)[0],
        "gm_1": scan(1.0, [1.2, 1.0, 0.75, 0.5, 0.35, 0.28, 0.25, 0.23, 0.21, 0.20, 0.19, 0.18], 1.0),
        "gamma_1": scan(float(m * (m - 1)), [1.2, 1.0, 0.75, 0.6, 0.5, 0.45, 0.40, 0.35, 0.25, 0.15, 0.10, 0.02], 20.0),
    }


def sym9_basin_radius(n_trials: int = 4) -> dict:
    m = 45
    D = m * (m + 1) * (m + 2) // 6
    a_std, g_std = 2.0 / (m - 2), 1.0 / (m * (m - 1))
    T0 = make_sym_jordan(9)
    u_exact = pack(T0 / np.linalg.norm(T0))
    rng = np.random.default_rng(77)
    thetas = [0.05, 0.10, 0.15, 0.20, 0.30, 0.45]
    out: dict[str, dict] = {"thetas": thetas, "trials": n_trials, "curves": {}, "trapped_max_grad_r": {}}
    for label, alp, gam in [
        ("L_std", a_std, g_std),
        ("L_star", a_std, 1.5 * g_std),
        ("low_alpha_0.15x", 0.15 * a_std, g_std),
    ]:
        counts = []
        max_grs = []
        for th in thetas:
            trapped = 0
            mgr = 0.0
            for _ in range(n_trials):
                z = rng.standard_normal(D)
                z -= float(np.dot(z, u_exact)) * u_exact
                z /= np.linalg.norm(z)
                v0 = math.cos(th) * u_exact + math.sin(th) * z

                def fj(v: np.ndarray):
                    vn = float(np.linalg.norm(v))
                    uv = v / vn
                    val, g = loss_and_grad(unpack(uv, m), alpha=alp, gamma=gam)
                    return val, (pack(g) - 4.0 * val * uv) / vn

                res = minimize(fj, v0, jac=True, method="L-BFGS-B", options={"maxiter": 350, "ftol": 0.0, "gtol": 1e-8, "maxcor": 20})
                if res.fun > 1e-4:
                    trapped += 1
                    uv = res.x / np.linalg.norm(res.x)
                    mgr = max(mgr, float(np.linalg.norm(fj(uv)[1])))
            counts.append(trapped)
            max_grs.append(mgr if trapped else None)
        out["curves"][label] = counts
        out["trapped_max_grad_r"][label] = max_grs
        print(f"  basin {label:16s}: {dict(zip(thetas, counts))} max_grad_r={max_grs}")
    return out


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--with-basins", action="store_true", help="Also run Sym(9, R) capture-radius L-BFGS sweep.")
    args = ap.parse_args()

    verify_reduced_formula()
    gms = [0.2, 0.35, 0.5, 0.75, 1.0, 1.5, 2.5, 5.0, 10.0, 20.0, 50.0]
    fold_curve = []
    for gm in gms:
        row = {"gm": gm, "theory_ac": gm / (2.0 * gm + 3.0), "theory_h2": 1.0 + 1.5 / gm}
        for key, beta in [("R", 1), ("C", 2), ("H", 4)]:
            ac, h2 = fold_alpha_mult(2000, beta, gm)
            row[f"ac_{key}"] = ac
            row[f"h2_{key}"] = h2
        fold_curve.append(row)
    print(f"[OK] Computed n=2000 universal fold curve across {len(gms)} g_m values")

    finite_n = {}
    for gm in (0.5, 1.0, 1.5, 5.0):
        finite_n[str(gm)] = [
            {"n": n, "alpha_c_mult": fold_alpha_mult(n, 1, gm)[0], "h2_c": fold_alpha_mult(n, 1, gm)[1]}
            for n in [6, 8, 9, 10, 15, 25, 50, 100, 500, 2000]
        ]

    ambient = sym9_ambient_scan()
    print(f"[OK] Sym(9, R) ambient alpha scan complete (gm=1 fold at {ambient['fold_gm1']:.6f}x)")

    payload: dict = {"fold_curve_n2000": fold_curve, "sym_finite_n": finite_n, "sym9_ambient": ambient}
    if args.with_basins:
        payload["sym9_basin_radius"] = sym9_basin_radius(n_trials=4)
    DATA_DIR.mkdir(parents=True, exist_ok=True)
    (DATA_DIR / "alpha_bifurcation_results.json").write_text(json.dumps(payload, indent=2) + "\n")


if __name__ == "__main__":
    main()
