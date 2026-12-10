"""Palais-symmetric BFGS search for slice-local minima in the 8-dimensional S_n-invariant
subspace of Sym^3(R^{C(n,2)}) (covering all Matsuo / Ising deformations of M_eta(S_n))
plus unitalized Norton (Griess-type) algebras R*1 (+) V for Hamming, Paley, and exceptional SRGs."""

from __future__ import annotations

import argparse
import itertools
import json
import numpy as np
from scipy.optimize import minimize

from algebra_phases.core import (
    DATA_DIR,
    FastSphereHessian,
    loss_and_grad,
    make_matsuo_sn,
    pack,
    riemannian_stats,
    sym3,
    unpack,
)


def make_sn_johnson_basis(n: int) -> list[np.ndarray]:
    """Exact 8-tensor basis (for n >= 6) of S_n-invariant cubics on R^{C(n,2)}."""
    edges = [(i, j) for i in range(n) for j in range(i + 1, n)]
    m = len(edges)
    orbits: dict[tuple, np.ndarray] = {}
    for a in range(m):
        u1, v1 = edges[a]
        for b in range(a, m):
            u2, v2 = edges[b]
            for c in range(b, m):
                u3, v3 = edges[c]
                deg: dict[int, int] = {}
                for x in (u1, v1, u2, v2, u3, v3):
                    deg[x] = deg.get(x, 0) + 1
                mult = (3,) if a == b == c else ((2, 1) if (a == b or b == c) else (1, 1, 1))
                key = (mult, tuple(sorted(deg.values(), reverse=True)))
                if key not in orbits:
                    orbits[key] = np.zeros((m, m, m), dtype=np.float64)
                T = orbits[key]
                T[a, b, c] = T[a, c, b] = T[b, a, c] = T[b, c, a] = T[c, a, b] = T[c, b, a] = 1.0
    return [orbits[k] for k in sorted(orbits.keys())]


def optimize_in_basis(basis: list[np.ndarray], n_restarts: int = 20, seeds: list[np.ndarray] | None = None) -> list[np.ndarray]:
    m = basis[0].shape[0]
    B_mat = np.column_stack([pack(sym3(t)) for t in basis])
    U, s, _ = np.linalg.svd(B_mat, full_matrices=False)
    B_orth = U[:, s > 1e-11]
    r = B_orth.shape[1]
    B_arr = np.stack([unpack(B_orth[:, i], m) for i in range(r)], axis=0)

    def fj(c: np.ndarray):
        cn = float(np.linalg.norm(c))
        u = c / cn
        val, g = loss_and_grad(np.tensordot(u, B_arr, axes=([0], [0])))
        gu = np.tensordot(B_arr, g, axes=([1, 2, 3], [0, 1, 2]))
        return val, (gu - 4.0 * val * u) / cn

    starts = []
    for st in seeds or []:
        c0 = B_orth.T @ pack(sym3(st))
        if np.linalg.norm(c0) > 1e-10:
            starts.append(c0 / np.linalg.norm(c0))
    rng = np.random.default_rng(2026)
    for _ in range(n_restarts):
        c0 = rng.standard_normal(r)
        starts.append(c0 / np.linalg.norm(c0))

    found: list[tuple[float, float, np.ndarray]] = []
    for c0 in starts:
        res = minimize(fj, c0, jac=True, method="BFGS", options={"gtol": 1e-12, "maxiter": 500})
        u = res.x / np.linalg.norm(res.x)
        T = np.tensordot(u, B_arr, axes=([0], [0]))
        val, g = loss_and_grad(T)
        if val < 1e-6 or float(np.linalg.norm(g - 4.0 * val * T)) > 1e-7:
            continue
        h = np.einsum("abb->a", T)
        h2 = float(np.dot(h, h))
        if not any(abs(val - pv) < 1e-5 and abs(h2 - ph) < 1e-4 for pv, ph, _ in found):
            found.append((float(val), h2, T))
    found.sort(key=lambda x: x[0])
    return [t for _, _, t in found]


def srg_norton_basis(adj: np.ndarray, target_dim: int) -> list[np.ndarray] | None:
    evals, evecs = np.linalg.eigh(adj)
    clusters: list[tuple[float, list[int]]] = []
    for i, ev in enumerate(evals):
        if not clusters or abs(ev - clusters[-1][0]) > 1e-6:
            clusters.append((float(ev), [i]))
        else:
            clusters[-1][1].append(i)
    U = None
    for _, idxs in clusters:
        if len(idxs) == target_dim and np.linalg.norm(evecs[:, idxs].sum(axis=0)) < 1e-6:
            U = evecs[:, idxs]
            break
    assert U is not None, f"Missing eigenspace of dim {target_dim}"
    m = 1 + U.shape[1]
    T_n = np.zeros((m, m, m))
    T_n[1:, 1:, 1:] = np.einsum("xa,xb,xc->abc", U, U, U, optimize=True)
    nrm = float(np.linalg.norm(T_n))
    if nrm <= 1e-10:
        return None
    T_n /= nrm
    T_id3 = np.zeros((m, m, m))
    T_id3[0, 0, 0] = 1.0
    T_cr = np.zeros((m, m, m))
    for a in range(1, m):
        T_cr[0, a, a] = T_cr[a, 0, a] = T_cr[a, a, 0] = 1.0
    return [T_n, T_cr, T_id3]


def adj_hamming2(n: int) -> np.ndarray:
    pts = list(itertools.product(range(n), repeat=2))
    v = len(pts)
    A = np.zeros((v, v))
    for i in range(v):
        for j in range(i + 1, v):
            if pts[i][0] == pts[j][0] or pts[i][1] == pts[j][1]:
                A[i, j] = A[j, i] = 1.0
    return A


def adj_paley(q: int) -> np.ndarray:
    qr = {(x * x) % q for x in range(1, q)}
    A = np.zeros((q, q))
    for i in range(q):
        for j in range(q):
            if i != j and ((i - j) % q) in qr:
                A[i, j] = 1.0
    return A


def adj_petersen() -> np.ndarray:
    edges = list(itertools.combinations(range(5), 2))
    A = np.zeros((10, 10))
    for i in range(10):
        for j in range(i + 1, 10):
            if not (set(edges[i]) & set(edges[j])):
                A[i, j] = A[j, i] = 1.0
    return A


def adj_clebsch() -> np.ndarray:
    pts = [x for x in range(32) if bin(x).count("1") % 2 == 0]
    A = np.zeros((16, 16))
    for i in range(16):
        for j in range(i + 1, 16):
            if bin(pts[i] ^ pts[j]).count("1") == 2:
                A[i, j] = A[j, i] = 1.0
    return A


def adj_schlafli() -> np.ndarray:
    labels = [("a", i) for i in range(6)] + [("b", i) for i in range(6)] + [("c", i, j) for i in range(6) for j in range(i + 1, 6)]
    A = np.zeros((27, 27))
    for p in range(27):
        for q in range(p + 1, 27):
            x, y = labels[p], labels[q]
            if x[0] == "a" and y[0] == "b":
                inter = x[1] != y[1]
            elif x[0] in ("a", "b") and y[0] == "c":
                inter = x[1] in (y[1], y[2])
            elif x[0] == "c" and y[0] == "c":
                inter = len({x[1], x[2]} & {y[1], y[2]}) == 0
            else:
                inter = False
            if not inter:
                A[p, q] = A[q, p] = 1.0
    return A


def adj_hoffman_singleton() -> np.ndarray:
    A = np.zeros((50, 50))
    for i in range(5):
        for k in range(5):
            A[5 * i + k, 5 * i + (k + 1) % 5] = A[5 * i + (k + 1) % 5, 5 * i + k] = 1.0
            A[25 + 5 * i + k, 25 + 5 * i + (k + 2) % 5] = A[25 + 5 * i + (k + 2) % 5, 25 + 5 * i + k] = 1.0
    for i in range(5):
        for j in range(5):
            for k in range(5):
                qk = (i * j + k) % 5
                A[5 * i + k, 25 + 5 * j + qk] = A[25 + 5 * j + qk, 5 * i + k] = 1.0
    return A


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--sn", type=int, nargs="+", default=[6, 7, 8, 9, 10])
    ap.add_argument("--quick", action="store_true")
    args = ap.parse_args()
    sn_list = [6, 7, 8] if args.quick else args.sn
    srg_list = [
        ("Petersen V5", adj_petersen(), 5),
        ("Clebsch V10", adj_clebsch(), 10),
        ("Hamming H(2,4)", adj_hamming2(4), 9),
        ("Paley P(13)", adj_paley(13), 6),
        ("Schlafli V6", adj_schlafli(), 6),
    ]
    if not args.quick:
        srg_list += [
            ("Hamming H(2,5)", adj_hamming2(5), 16),
            ("Hamming H(2,6)", adj_hamming2(6), 25),
            ("Hamming H(2,7)", adj_hamming2(7), 36),
            ("Hamming H(2,8)", adj_hamming2(8), 49),
            ("Paley P(17)", adj_paley(17), 8),
            ("Paley P(29)", adj_paley(29), 14),
            ("Hoffman-Singleton V21", adj_hoffman_singleton(), 21),
            ("Hoffman-Singleton V28", adj_hoffman_singleton(), 28),
        ]

    out = {"sn_johnson_8d": [], "srg_norton": []}
    for n in sn_list:
        basis = make_sn_johnson_basis(n)
        seeds = [make_matsuo_sn(n, eta) for eta in (0.15, 0.25, 0.35, 0.50)]
        sols = optimize_in_basis(basis, n_restarts=16, seeds=seeds)
        for Tc in sols:
            st = riemannian_stats(Tc)
            fsh = FastSphereHessian(Tc, shift=1.0)
            ev = fsh.smallest_normal_eigs(k=4, tol=1e-6, maxiter=2000, ncv=32)
            row = {"n": n, "m": st["m"], "basis_dim": len(basis), "L": st["L"], "h2": st["h2"], "J_def": st["J_def"], "dim_aut": fsh.dim_aut, "lam_min": float(ev[0])}
            out["sn_johnson_8d"].append(row)
            print(f"S_{n:2d} J({n},2) m={st['m']:2d} | L={st['L']:.6f} h2={st['h2']:.4f} aut={fsh.dim_aut:2d} lam_min={ev[0]:+.4e}")

    for name, adj, dim in srg_list:
        basis = srg_norton_basis(adj, dim)
        if basis is None:
            print(f"{name:22s}: vanishing Norton algebra")
            out["srg_norton"].append({"name": name, "status": "vanishing"})
            continue
        sols = optimize_in_basis(basis, n_restarts=12)
        for Tc in sols:
            st = riemannian_stats(Tc)
            fsh = FastSphereHessian(Tc, shift=1.0)
            ev = fsh.smallest_normal_eigs(k=4, tol=1e-6, maxiter=2000, ncv=32)
            row = {"name": name, "m": st["m"], "L": st["L"], "h2": st["h2"], "dim_aut": fsh.dim_aut, "lam_min": float(ev[0]), "lam_over_L": float(ev[0] / st["L"])}
            out["srg_norton"].append(row)
            print(f"{name:22s} m={st['m']:2d} | L={st['L']:.6f} aut={fsh.dim_aut:2d} lam/L={ev[0]/st['L']:+.3f}")

    DATA_DIR.mkdir(parents=True, exist_ok=True)
    (DATA_DIR / "candidates_results.json").write_text(json.dumps(out, indent=2) + "\n")


if __name__ == "__main__":
    main()
