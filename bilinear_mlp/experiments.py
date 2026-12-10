"""Train tiny bilinear MLPs across scalar, superposition, group, and Jordan tasks,
then map their learned 3-tensors onto the exact Weyl-Ricci-scalar curvature plane
and Jordan identity defect.
"""
from __future__ import annotations

import json
from itertools import permutations
from pathlib import Path
import numpy as np

from metrics import (
    analyze_tensor,
    bilinear_layer_tensor,
    gaussian_null_stats,
    make_jordan_herm,
    make_jordan_sym,
    make_lorentzian,
    make_odeco,
    make_regular_simplex,
    random_bilinear_init_stats,
    symmetrize3,
)


class AdamW:
    def __init__(self, params: dict[str, np.ndarray], lr: float = 3e-3, wd: float = 1e-2):
        self.lr = lr
        self.wd = wd
        self.t = 0
        self.m = {k: np.zeros_like(v) for k, v in params.items()}
        self.v = {k: np.zeros_like(v) for k, v in params.items()}

    def step(self, params: dict[str, np.ndarray], grads: dict[str, np.ndarray], no_wd: set[str] = ()):
        self.t += 1
        b1, b2, eps = 0.9, 0.999, 1e-8
        c1 = 1.0 - b1 ** self.t
        c2 = 1.0 - b2 ** self.t
        for k, p in params.items():
            g = grads[k]
            self.m[k] = b1 * self.m[k] + (1.0 - b1) * g
            self.v[k] = b2 * self.v[k] + (1.0 - b2) * (g * g)
            if k not in no_wd and self.wd > 0.0:
                p *= 1.0 - self.lr * self.wd
            p -= self.lr * (self.m[k] / c1) / (np.sqrt(self.v[k] / c2) + eps)


def rand_orth(m: int, rng: np.random.Generator) -> np.ndarray:
    Q, R = np.linalg.qr(rng.standard_normal((m, m)))
    Q *= np.sign(np.diag(R))
    return Q


def train_regression_bilinear(
    m: int,
    h: int,
    sample_fn,
    steps: int = 2500,
    batch: int = 256,
    lr: float = 4e-3,
    wd: float = 1e-3,
    seed: int = 0,
    mode: str = "unconstrained",
) -> tuple[np.ndarray, float]:
    """Train f: R^m -> R^m on MSE loss against y = sample_fn(batch, rng)."""
    rng = np.random.default_rng(seed)
    if mode == "unconstrained":
        params = {
            "W": rng.standard_normal((h, m)) * (0.6 / np.sqrt(m)),
            "V": rng.standard_normal((h, m)) * (0.6 / np.sqrt(m)),
            "D": rng.standard_normal((m, h)) * (0.6 / np.sqrt(h)),
        }
    elif mode == "sym_tensor":
        T0 = symmetrize3(rng.standard_normal((m, m, m))) * (0.3 / m)
        params = {"T": T0}
    else:
        raise ValueError(mode)

    opt = AdamW(params, lr=lr, wd=wd)
    for _ in range(steps):
        X, Y = sample_fn(batch, rng)
        if mode == "unconstrained":
            W, V, D = params["W"], params["V"], params["D"]
            U1 = X @ W.T  # (B, h)
            U2 = X @ V.T
            H = U1 * U2
            pred = H @ D.T
            diff = (2.0 / batch) * (pred - Y)
            gD = diff.T @ H
            gH = diff @ D
            gW = (gH * U2).T @ X
            gV = (gH * U1).T @ X
            opt.step(params, {"W": gW, "V": gV, "D": gD})
        else:
            T = params["T"]
            pred = np.einsum("abc,nb,nc->na", T, X, X)
            diff = (2.0 / batch) * (pred - Y)
            gT = symmetrize3(np.einsum("na,nb,nc->abc", diff, X, X))
            opt.step(params, {"T": gT})
            params["T"] = symmetrize3(params["T"])

    X_ev, Y_ev = sample_fn(2048, np.random.default_rng(seed + 9999))
    if mode == "unconstrained":
        pred = ((X_ev @ params["W"].T) * (X_ev @ params["V"].T)) @ params["D"].T
        A, _ = bilinear_layer_tensor(params["W"], params["V"], params["D"])
    else:
        pred = np.einsum("abc,nb,nc->na", params["T"], X_ev, X_ev)
        A = params["T"]
    rel_mse = float(np.sum((pred - Y_ev) ** 2) / max(np.sum(Y_ev ** 2), 1e-12))
    return A, rel_mse


def train_superposition_autoencoder(
    m: int,
    n_feat: int,
    h: int,
    sparsity: float = 0.08,
    steps: int = 3500,
    batch: int = 256,
    lr: float = 5e-3,
    wd: float = 1e-3,
    seed: int = 0,
    tied_enc: bool = True,
    nonneg_z: bool = True,
    target_pow: int = 2,
) -> tuple[np.ndarray, float, np.ndarray]:
    """Toy Model of Bilinear Superposition:
    z in R^{n_feat} (sparse) -> x = z @ E^T in R^m -> y_hat = f(x) in R^m -> z_hat = y_hat @ E (+ b).
    Learns to compute z^2 inside an m-dimensional bilinear bottleneck!
    """
    rng = np.random.default_rng(seed)
    E = rng.standard_normal((m, n_feat))
    E /= np.linalg.norm(E, axis=0, keepdims=True)
    params = {
        "E": E,
        "W": rng.standard_normal((h, m)) * (0.6 / np.sqrt(m)),
        "V": rng.standard_normal((h, m)) * (0.6 / np.sqrt(m)),
        "D": rng.standard_normal((m, h)) * (0.6 / np.sqrt(h)),
        "b": np.zeros(n_feat),
    }
    if not tied_enc:
        params["U"] = E.copy()
    opt = AdamW(params, lr=lr, wd=wd)

    def draw(bs, r):
        mask = (r.random((bs, n_feat)) < sparsity).astype(float)
        # Ensure nontrivial sample variance
        vals = r.uniform(0.2, 1.2, size=(bs, n_feat)) if nonneg_z else r.standard_normal((bs, n_feat))
        Z = mask * vals
        Zt = Z ** target_pow if target_pow == 2 else Z * np.abs(Z)
        return Z, Zt

    for _ in range(steps):
        Z, Zt = draw(batch, rng)
        E_cur = params["E"]
        U_cur = E_cur if tied_enc else params["U"]
        W, V, D, b = params["W"], params["V"], params["D"], params["b"]
        X = Z @ E_cur.T  # (B, m)
        U1 = X @ W.T
        U2 = X @ V.T
        H = U1 * U2
        Y = H @ D.T  # (B, m)
        Zhat = Y @ U_cur + b  # (B, n_feat)
        diff = (2.0 / batch) * (Zhat - Zt)
        gb = np.sum(diff, axis=0)
        gU = Y.T @ diff
        gY = diff @ U_cur.T
        gD = gY.T @ H
        gH = gY @ D
        gW = (gH * U2).T @ X
        gV = (gH * U1).T @ X
        gX = (gH * U2) @ W + (gH * U1) @ V
        gE = gX.T @ Z
        if tied_enc:
            opt.step(params, {"E": gE + gU, "W": gW, "V": gV, "D": gD, "b": gb}, no_wd={"E", "b"})
        else:
            opt.step(params, {"E": gE, "U": gU, "W": gW, "V": gV, "D": gD, "b": gb}, no_wd={"b"})
        # Keep encoder columns unit-normalized so curvature reflects geometry, not diagonal rescaling
        params["E"] /= np.maximum(np.linalg.norm(params["E"], axis=0, keepdims=True), 1e-8)

    Z, Zt = draw(2048, np.random.default_rng(seed + 9999))
    X = Z @ params["E"].T
    Y = ((X @ params["W"].T) * (X @ params["V"].T)) @ params["D"].T
    U_cur = params["E"] if tied_enc else params["U"]
    Zhat = Y @ U_cur + params["b"]
    rel_mse = float(np.sum((Zhat - Zt) ** 2) / max(np.sum(Zt ** 2), 1e-12))
    A, _ = bilinear_layer_tensor(params["W"], params["V"], params["D"])
    return A, rel_mse, params["E"]


def group_table(name: str) -> np.ndarray:
    """Return Cayley table of shape (G, G) with entries in 0..G-1."""
    if name.startswith("Z"):
        p = int(name[1:])
        a = np.arange(p)
        return (a[:, None] + a[None, :]) % p
    if name == "S3":
        elems = list(permutations(range(3)))
        idx = {e: i for i, e in enumerate(elems)}
        return np.array([[idx[tuple(a[b[k]] for k in range(3))] for b in elems] for a in elems])
    if name == "D4":
        # (r, s) with r in 0..3, s in 0..1; (r1,s1)(r2,s2) = ((r1 + (-1)^s1 r2) % 4, s1^s2)
        elems = [(r, s) for s in range(2) for r in range(4)]
        idx = {e: i for i, e in enumerate(elems)}
        def mul(x, y):
            r1, s1 = x
            r2, s2 = y
            return ((r1 + (r2 if s1 == 0 else -r2)) % 4, s1 ^ s2)
        return np.array([[idx[mul(a, b)] for b in elems] for a in elems])
    if name == "Q8":
        # 0:1, 1:-1, 2:i, 3:-i, 4:j, 5:-j, 6:k, 7:-k
        base = {
            (0, 0): (0, 1), (0, 1): (1, 1), (0, 2): (2, 1), (0, 3): (3, 1),
            (1, 0): (1, 1), (1, 1): (0, -1), (1, 2): (3, 1), (1, 3): (2, -1),
            (2, 0): (2, 1), (2, 1): (3, -1), (2, 2): (0, -1), (2, 3): (1, 1),
            (3, 0): (3, 1), (3, 1): (2, 1), (3, 2): (1, -1), (3, 3): (0, -1),
        }
        tbl = np.zeros((8, 8), dtype=int)
        for a in range(8):
            ua, sa = a // 2, (1 if a % 2 == 0 else -1)
            for b in range(8):
                ub, sb = b // 2, (1 if b % 2 == 0 else -1)
                uc, sc = base[(ua, ub)]
                s = sa * sb * sc
                tbl[a, b] = 2 * uc + (0 if s == 1 else 1)
        return tbl
    if name == "A4":
        def is_even(p):
            inv = sum(1 for i in range(4) for j in range(i + 1, 4) if p[i] > p[j])
            return inv % 2 == 0
        elems = [p for p in permutations(range(4)) if is_even(p)]
        idx = {e: i for i, e in enumerate(elems)}
        return np.array([[idx[tuple(a[b[k]] for k in range(4))] for b in elems] for a in elems])
    if name == "S4":
        elems = list(permutations(range(4)))
        idx = {e: i for i, e in enumerate(elems)}
        return np.array([[idx[tuple(a[b[k]] for k in range(4))] for b in elems] for a in elems])
    raise ValueError(name)


def softmax(logits: np.ndarray) -> np.ndarray:
    z = logits - np.max(logits, axis=1, keepdims=True)
    e = np.exp(z)
    return e / np.sum(e, axis=1, keepdims=True)


def train_group_bilinear(
    group_name: str,
    m: int,
    h: int,
    ordered: bool = True,
    tied_embed: bool = False,
    train_frac: float = 1.0,
    steps: int = 3500,
    lr: float = 6e-3,
    wd: float = 1e-2,
    seed: int = 0,
    record_epochs: tuple[int, ...] = (),
) -> tuple[np.ndarray, float, float, list[dict]]:
    """Train a 1-layer bilinear MLP on group multiplication:
      ordered=True:  x = E_L[a] + E_R[b] -> D((Wx)*(Vx)) -> U  predicting a*b
      ordered=False: x = E[a] + E[b]     -> D((Wx)*(Vx)) -> U  predicting 0.5*(delta_{ab} + delta_{ba})
    """
    tbl = group_table(group_name)
    G = tbl.shape[0]
    pairs = [(a, b) for a in range(G) for b in range(G)]
    rng = np.random.default_rng(seed)
    perm = rng.permutation(len(pairs))
    n_tr = max(1, int(round(train_frac * len(pairs))))
    tr_idx = perm[:n_tr]
    te_idx = perm[n_tr:] if n_tr < len(pairs) else perm

    a_all = np.array([pairs[i][0] for i in range(len(pairs))])
    b_all = np.array([pairs[i][1] for i in range(len(pairs))])
    y_all = np.zeros((len(pairs), G))
    for i, (a, b) in enumerate(pairs):
        if ordered:
            y_all[i, tbl[a, b]] = 1.0
        else:
            y_all[i, tbl[a, b]] += 0.5
            y_all[i, tbl[b, a]] += 0.5

    params = {
        "EL": rng.standard_normal((G, m)) * (0.8 / np.sqrt(m)),
        "W": rng.standard_normal((h, m)) * (0.7 / np.sqrt(m)),
        "V": rng.standard_normal((h, m)) * (0.7 / np.sqrt(m)),
        "D": rng.standard_normal((m, h)) * (0.7 / np.sqrt(h)),
    }
    if ordered and not tied_embed:
        params["ER"] = rng.standard_normal((G, m)) * (0.8 / np.sqrt(m))
    elif ordered and tied_embed:
        # Shared token embedding + learned slot embeddings pL, pR (transformer-style!)
        params["pL"] = rng.standard_normal(m) * (0.3 / np.sqrt(m))
        params["pR"] = rng.standard_normal(m) * (0.3 / np.sqrt(m))
    if not tied_embed:
        params["U"] = rng.standard_normal((m, G)) * (0.8 / np.sqrt(m))

    opt = AdamW(params, lr=lr, wd=wd)
    a_tr, b_tr, y_tr = a_all[tr_idx], b_all[tr_idx], y_all[tr_idx]
    a_te, b_te, y_te = a_all[te_idx], b_all[te_idx], y_all[te_idx]
    B = len(tr_idx)
    traj = []

    def eval_split(aa, bb, yy):
        EL, W, V, D = params["EL"], params["W"], params["V"], params["D"]
        if ordered and not tied_embed:
            X1 = EL[aa] + params["ER"][bb]
            X2 = X1
        elif ordered and tied_embed:
            X1 = EL[aa] + params["pL"]
            X2 = EL[bb] + params["pR"]
        else:
            X1 = EL[aa] + EL[bb]
            X2 = X1
        U = EL.T if tied_embed else params["U"]
        logits = (((X1 @ W.T) * (X2 @ V.T)) @ D.T) @ U
        probs = softmax(logits)
        if ordered:
            acc = float(np.mean(np.argmax(logits, axis=1) == np.argmax(yy, axis=1)))
        else:
            # Cross-entropy gap above target entropy (0 = exact match of 0.5/0.5 symmetrized target)
            ent = -np.sum(np.where(yy > 0, yy * np.log(np.maximum(yy, 1e-12)), 0.0), axis=1)
            ce = -np.sum(yy * np.log(np.maximum(probs, 1e-12)), axis=1)
            acc = float(np.mean((ce - ent) < 0.05))
        return acc

    rec_set = set(record_epochs)
    for ep in range(steps + 1):
        if ep in rec_set:
            A, _ = bilinear_layer_tensor(params["W"], params["V"], params["D"])
            st = analyze_tensor(A, seed=seed)
            st["epoch"] = ep
            st["tr_acc"] = eval_split(a_tr, b_tr, y_tr)
            st["te_acc"] = eval_split(a_te, b_te, y_te)
            traj.append(st)
        if ep == steps:
            break
        EL, W, V, D = params["EL"], params["W"], params["V"], params["D"]
        if ordered and not tied_embed:
            X1 = EL[a_tr] + params["ER"][b_tr]
            X2 = X1
        elif ordered and tied_embed:
            X1 = EL[a_tr] + params["pL"]
            X2 = EL[b_tr] + params["pR"]
        else:
            X1 = EL[a_tr] + EL[b_tr]
            X2 = X1
        U = EL.T if tied_embed else params["U"]
        U1 = X1 @ W.T
        U2 = X2 @ V.T
        H = U1 * U2
        Y = H @ D.T
        logits = Y @ U
        probs = softmax(logits)
        dlog = (probs - y_tr) / B
        gU = Y.T @ dlog
        gY = dlog @ U.T
        gD = gY.T @ H
        gH = gY @ D
        gW = (gH * U2).T @ X1
        gV = (gH * U1).T @ X2
        gX1 = (gH * U2) @ W
        gX2 = (gH * U1) @ V
        gEL = np.zeros_like(EL)
        grads = {"W": gW, "V": gV, "D": gD}
        if ordered and not tied_embed:
            gX = gX1 + gX2
            np.add.at(gEL, a_tr, gX)
            gER = np.zeros_like(EL)
            np.add.at(gER, b_tr, gX)
            grads["ER"] = gER
        elif ordered and tied_embed:
            np.add.at(gEL, a_tr, gX1)
            np.add.at(gEL, b_tr, gX2)
            grads["pL"] = np.sum(gX1, axis=0)
            grads["pR"] = np.sum(gX2, axis=0)
        else:
            gX = gX1 + gX2
            np.add.at(gEL, a_tr, gX)
            np.add.at(gEL, b_tr, gX)
        if tied_embed:
            gEL += gU.T
        else:
            grads["U"] = gU
        grads["EL"] = gEL
        opt.step(params, grads)

    A, _ = bilinear_layer_tensor(params["W"], params["V"], params["D"])
    return A, eval_split(a_tr, b_tr, y_tr), eval_split(a_te, b_te, y_te), traj


def agg(label: str, rows: list[dict], perf_key: str, null_map: dict[int, dict]) -> dict:
    m = rows[0]["m"]
    L_null = null_map[m]["L"]
    keys = ["sym_frac", "h2", "L", "L_over_floor", "f_weyl", "f_ric", "f_scalar", "eff_rank_G", "jordan_defect", "pa_defect", perf_key]
    out = {"label": label, "m": m, "n_seeds": len(rows), "L_over_null": float(np.mean([r["L"] for r in rows]) / L_null)}
    for k in keys:
        vals = [r[k] for r in rows]
        out[k] = float(np.mean(vals))
        out[k + "_std"] = float(np.std(vals))
    return out


def make_sym_basis(n: int) -> np.ndarray:
    basis = [np.eye(n) / np.sqrt(n)]
    for i in range(n):
        for j in range(i + 1, n):
            M = np.zeros((n, n))
            M[i, j] = M[j, i] = 1.0 / np.sqrt(2.0)
            basis.append(M)
    for k in range(1, n):
        M = np.zeros((n, n))
        for i in range(k):
            M[i, i] = 1.0
        M[k, k] = -float(k)
        M /= np.linalg.norm(M)
        basis.append(M)
    return np.array(basis)


def main():
    ms = [6, 8, 10, 12]
    null_map = {m: gaussian_null_stats(m, n_draws=30, seed=100 + m) for m in ms}
    landmarks = []
    for m in [6, 8, 10, 12]:
        landmarks.append({"label": f"Gaussian Sym^3 (m={m})", **null_map[m], "L_over_null": 1.0})
        rb = random_bilinear_init_stats(m, h=4 * m, n_draws=20, seed=300 + m)
        landmarks.append({"label": f"Untrained D(Wx*Vx) (m={m})", **rb, "L_over_null": rb["L"] / null_map[m]["L"]})
        od = analyze_tensor(make_odeco(m))
        landmarks.append({"label": f"ODECO (m={m})", **od, "L_over_null": od["L"] / null_map[m]["L"]})
        sp = analyze_tensor(make_regular_simplex(m))
        landmarks.append({"label": f"Regular simplex (m={m})", **sp, "L_over_null": sp["L"] / null_map[m]["L"]})
        lr_t = analyze_tensor(make_lorentzian(m))
        landmarks.append({"label": f"Lorentzian twin (m={m})", **lr_t, "L_over_null": lr_t["L"] / null_map[m]["L"]})
    for n in [3, 4]:
        m = n * (n + 1) // 2
        jt = analyze_tensor(make_jordan_sym(n, traceless=False))
        landmarks.append({"label": f"Jordan Sym({n}) (m={m})", **jt, "L_over_null": jt["L"] / null_map[m]["L"]})
    jh3 = analyze_tensor(make_jordan_herm(3, traceless=True))
    landmarks.append({"label": "SU(3) d_abc / Herm0(3) (m=8)", **jh3, "L_over_null": jh3["L"] / null_map[8]["L"]})

    # Also compute exact landmark for self-adjoint group algebra R[S3]_sa (m=5) and full R[G] symmetrized product (non-metric)
    for gname in ["Z7", "S3", "D4", "Q8", "A4"]:
        tbl = group_table(gname)
        G = tbl.shape[0]
        A_grp = np.zeros((G, G, G))
        for a in range(G):
            for b in range(G):
                A_grp[tbl[a, b], a, b] += 0.5
                A_grp[tbl[b, a], a, b] += 0.5
        st = analyze_tensor(A_grp)
        ln = gaussian_null_stats(G, n_draws=12, seed=500 + G)["L"]
        landmarks.append({"label": f"Cayley sym R[{gname}] (m={G})", **st, "L_over_null": st["L"] / ln})

    seeds = [0, 1, 2]
    results = []

    # 1. Direct regression controls (rotated random orthogonal basis Q in O(m)):
    #    (a) independent squaring z -> z^2 (should hit ODECO!)
    #    (b) rotated Sym(3) (m=6) and Sym(4) (m=10) matrix squaring X -> X^2 (should hit Jordan!)
    for m in [6, 10]:
        rows_u, rows_s = [], []
        for s in seeds:
            Q = rand_orth(m, np.random.default_rng(1000 + 17 * m + s))
            def sample_ind(bs, r, Q=Q, m=m):
                Z = r.standard_normal((bs, m))
                return Z @ Q.T, (Z * Z) @ Q.T
            Au, mse_u = train_regression_bilinear(m, 4 * m, sample_ind, steps=2400, lr=5e-3, wd=1e-3, seed=s, mode="unconstrained")
            st_u = analyze_tensor(Au, seed=s); st_u["perf"] = mse_u; rows_u.append(st_u)
            As, mse_s = train_regression_bilinear(m, 4 * m, sample_ind, steps=1800, lr=1e-2, wd=1e-4, seed=s, mode="sym_tensor")
            st_s = analyze_tensor(As, seed=s); st_s["perf"] = mse_s; rows_s.append(st_s)
        results.append(agg(f"Indep square D(Wx*Vx) m={m}", rows_u, "perf", null_map))
        results.append(agg(f"Indep square sym-T m={m}", rows_s, "perf", null_map))

    for n in [3, 4]:
        m = n * (n + 1) // 2
        B = make_sym_basis(n)
        T_true = np.einsum("aij,bjk,cki->abc", B, B, B)
        T_true = symmetrize3(T_true)
        rows_u = []
        for s in seeds:
            Q = rand_orth(m, np.random.default_rng(2000 + 19 * n + s))
            Tq = np.einsum("ia,jb,kc,abc->ijk", Q, Q, Q, T_true)
            def sample_j(bs, r, Tq=Tq, m=m):
                X = r.standard_normal((bs, m))
                Y = np.einsum("abc,nb,nc->na", Tq, X, X)
                return X, Y
            Au, mse_u = train_regression_bilinear(m, 5 * m, sample_j, steps=3200, lr=4e-3, wd=5e-4, seed=s, mode="unconstrained")
            st = analyze_tensor(Au, seed=s); st["perf"] = mse_u; rows_u.append(st)
        results.append(agg(f"Rot Sym({n}) X^2 D(Wx*Vx) m={m}", rows_u, "perf", null_map))

    # 1c. Rotated regular simplex polynomial regression (control: N=m+1 simplex)
    for m in [6, 10]:
        T_sp = make_regular_simplex(m) * np.sqrt(m)
        rows_u = []
        for s in seeds:
            Q = rand_orth(m, np.random.default_rng(2500 + m + s))
            Tq = np.einsum("ia,jb,kc,abc->ijk", Q, Q, Q, T_sp)
            def sample_sp(bs, r, Tq=Tq, m=m):
                X = r.standard_normal((bs, m))
                return X, np.einsum("abc,nb,nc->na", Tq, X, X)
            Au, mse_u = train_regression_bilinear(m, 4 * m, sample_sp, steps=2600, lr=4e-3, wd=5e-4, seed=s, mode="unconstrained")
            st = analyze_tensor(Au, seed=s); st["perf"] = mse_u; rows_u.append(st)
        results.append(agg(f"Rot Simplex D(Wx*Vx) m={m}", rows_u, "perf", null_map))

    # 1d. Rotated SU(3) d_abc regression (m=8)
    T_su3 = make_jordan_herm(3, traceless=True) * np.sqrt(8)
    rows_su3 = []
    for s in seeds:
        Q = rand_orth(8, np.random.default_rng(2700 + s))
        Tq = np.einsum("ia,jb,kc,abc->ijk", Q, Q, Q, T_su3)
        def sample_su3(bs, r, Tq=Tq):
            X = r.standard_normal((bs, 8))
            return X, np.einsum("abc,nb,nc->na", Tq, X, X)
        Au, mse_u = train_regression_bilinear(8, 40, sample_su3, steps=3200, lr=4e-3, wd=5e-4, seed=s, mode="unconstrained")
        st = analyze_tensor(Au, seed=s); st["perf"] = mse_u; rows_su3.append(st)
    results.append(agg("Rot SU(3) d_abc D(Wx*Vx) m=8", rows_su3, "perf", null_map))

    # 2. Toy Model of Bilinear Superposition (m=6: N=6, 7, 12, 24; sparse non-neg z -> z^2)
    for m, n_list, sp_p in [(6, [6, 7, 12, 24], 0.08), (10, [10, 11, 20], 0.06)]:
        for nf in n_list:
            rows = []
            for s in seeds:
                A, mse, _ = train_superposition_autoencoder(
                    m=m, n_feat=nf, h=4 * m, sparsity=sp_p, steps=3600, batch=256, lr=6e-3, wd=1e-3, seed=100 + s, tied_enc=True
                )
                st = analyze_tensor(A, seed=s); st["perf"] = mse; rows.append(st)
            results.append(agg(f"Superpos m={m} N={nf} (tied E)", rows, "perf", null_map))
        # Also untied encoder/decoder control at N = m+1 and N = 2m (m=6 only to stay crisp)
    for nf in [7, 12]:
        rows = []
        for s in seeds:
            A, mse, _ = train_superposition_autoencoder(
                m=6, n_feat=nf, h=24, sparsity=0.08, steps=3600, batch=256, lr=6e-3, wd=2e-3, seed=200 + s, tied_enc=False
            )
            st = analyze_tensor(A, seed=s); st["perf"] = mse; rows.append(st)
        results.append(agg(f"Superpos m=6 N={nf} (untied)", rows, "perf", null_map))

    # 3. Group multiplication: Abelian (Z6, Z8, Z10, Z11) vs Non-Abelian (S3, D4, Q8, A4)
    group_specs = [
        ("Z6", 6, 32, False, True, 1.0, 3000, 1e-2, "Z6 sym tied m=6"),
        ("S3", 6, 32, False, True, 1.0, 3000, 1e-2, "S3 sym tied m=6"),
        ("Z6", 6, 32, True, False, 1.0, 3000, 1e-2, "Z6 ord untied m=6"),
        ("S3", 6, 32, True, False, 1.0, 3000, 1e-2, "S3 ord untied m=6"),
        ("Z8", 8, 40, False, True, 1.0, 3500, 1e-2, "Z8 sym tied m=8"),
        ("D4", 8, 40, False, True, 1.0, 3500, 1e-2, "D4 sym tied m=8"),
        ("Q8", 8, 40, False, True, 1.0, 3500, 1e-2, "Q8 sym tied m=8"),
        ("Z8", 8, 40, True, False, 1.0, 3500, 1e-2, "Z8 ord untied m=8"),
        ("D4", 8, 40, True, False, 1.0, 3500, 1e-2, "D4 ord untied m=8"),
        ("Q8", 8, 40, True, False, 1.0, 3500, 1e-2, "Q8 ord untied m=8"),
        ("Z12", 12, 56, False, True, 1.0, 4000, 1e-2, "Z12 sym tied m=12"),
        ("A4", 12, 56, False, True, 1.0, 4000, 1e-2, "A4 sym tied m=12"),
        ("Z12", 12, 56, True, False, 1.0, 4000, 1e-2, "Z12 ord untied m=12"),
        ("A4", 12, 56, True, False, 1.0, 4000, 1e-2, "A4 ord untied m=12"),
        # Overparameterized bottle-wide & transformer-style tied+pos slot
        ("S3", 10, 48, True, True, 1.0, 3500, 2e-2, "S3 ord tied+pos m=10"),
        ("Z10", 10, 48, True, True, 1.0, 3500, 2e-2, "Z10 ord tied+pos m=10"),
        ("D4", 10, 48, True, True, 1.0, 3500, 2e-2, "D4 ord tied+pos m=10"),
        ("A4", 12, 64, True, True, 1.0, 4500, 2e-2, "A4 ord tied+pos m=12"),
        # S4 (order 24, contains two Sym(3) Jordan blocks!) compressed into m=12
        ("S4", 12, 72, False, True, 1.0, 5000, 1e-2, "S4 sym tied m=12"),
        ("S4", 12, 72, True, False, 1.0, 5000, 1e-2, "S4 ord untied m=12"),
    ]
    for gname, m, h, ordered, tied, tf, stp, wd, label in group_specs:
        rows = []
        for s in seeds:
            A, tr_a, te_a, _ = train_group_bilinear(
                gname, m=m, h=h, ordered=ordered, tied_embed=tied, train_frac=tf, steps=stp, lr=8e-3, wd=wd, seed=300 + s
            )
            st = analyze_tensor(A, seed=s)
            st["perf"] = te_a
            st["tr_acc"] = tr_a
            rows.append(st)
        results.append(agg(label, rows, "perf", null_map))

    # 4. Grokking trajectories on Z11 (m=12, 55% train) and A4 (m=12, 60% train) and S4 (m=12, 60% train)
    ep_grid = (0, 100, 250, 500, 1000, 1500, 2000, 3000, 4500, 6000)
    grok_trajs = {}
    for gname, m, h, tf, wd, key in [
        ("Z11", 12, 64, 0.55, 5e-2, "Z11_ord_grok"),
        ("A4", 12, 64, 0.60, 5e-2, "A4_ord_grok"),
        ("A4", 12, 64, 0.60, 5e-2, "A4_sym_grok"),
    ]:
        ordered = not key.endswith("sym_grok")
        tied = not ordered
        _, tr_a, te_a, traj = train_group_bilinear(
            gname, m=m, h=h, ordered=ordered, tied_embed=tied, train_frac=tf, steps=6000, lr=8e-3, wd=wd, seed=7, record_epochs=ep_grid
        )
        for pt in traj:
            pt["L_over_null"] = pt["L"] / null_map[m]["L"]
        grok_trajs[key] = traj

    out_path = Path(__file__).resolve().parent.parent / "data" / "bilinear_results.json"
    with out_path.open("w") as f:
        json.dump({"null": null_map, "landmarks": landmarks, "results": results, "grok": grok_trajs}, f, indent=2)

    print("=== LANDMARKS (selected) ===")
    hdr = f"{'Label':30s} | {'m':>2s} | {'sym':>5s} | {'h^2':>5s} | {'L/null':>6s} | {'f_W':>5s} | {'f_Ric':>5s} | {'f_s':>5s} | {'r_G':>5s} | {'J_def':>6s}"
    print(hdr)
    print("-" * len(hdr))
    for r in landmarks:
        if r["m"] in (6, 8, 10, 12) or r["label"].startswith("Cayley"):
            print(
                f"{r['label']:30s} | {r['m']:2d} | {r['sym_frac']:5.2f} | {r['h2']:5.2f} | "
                f"{r['L_over_null']:6.3f} | {r['f_weyl']:5.2f} | {r['f_ric']:5.2f} | {r['f_scalar']:5.2f} | "
                f"{r['eff_rank_G']:5.2f} | {r['jordan_defect']:6.3f}"
            )

    print("\n=== TRAINED BILINEAR MLPs (mean over 3 seeds) ===")
    hdr2 = hdr + " |  perf "
    print(hdr2)
    print("-" * len(hdr2))
    for r in results:
        print(
            f"{r['label']:30s} | {r['m']:2d} | {r['sym_frac']:5.2f} | {r['h2']:5.2f} | "
            f"{r['L_over_null']:6.3f} | {r['f_weyl']:5.2f} | {r['f_ric']:5.2f} | {r['f_scalar']:5.2f} | "
            f"{r['eff_rank_G']:5.2f} | {r['jordan_defect']:6.3f} | {r['perf']:6.3f}"
        )

    print("\n=== GROKKING TRAJECTORIES (m=12) ===")
    for k, traj in grok_trajs.items():
        print(f"\n-- {k} --")
        for pt in traj:
            print(
                f"  ep={pt['epoch']:4d} tr={pt['tr_acc']:.2f} te={pt['te_acc']:.2f} | "
                f"sym={pt['sym_frac']:.2f} h2={pt['h2']:.2f} L/null={pt['L_over_null']:.3f} "
                f"(W={pt['f_weyl']:.2f}, R={pt['f_ric']:.2f}, s={pt['f_scalar']:.2f}) J={pt['jordan_defect']:.3f}"
            )


if __name__ == "__main__":
    main()
