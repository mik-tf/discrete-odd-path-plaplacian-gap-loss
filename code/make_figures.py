"""Draw publication figures for the discrete Neumann p-Laplacian odd-path gap loss paper."""
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import mpmath as mp
import numpy as np

mp.mp.dps = 40

PAPER_FIG_DIR = Path(__file__).resolve().parent.parent / "figures"
INTRO_FIG_DIR = Path(__file__).resolve().parent.parent / "intro" / "figures"
BLUE, ORANGE, GREEN, GREY = "#0072B2", "#D55E00", "#009E73", "#555555"

plt.rcParams.update({
    "font.family": "serif",
    "mathtext.fontset": "cm",
    "font.size": 9.5,
    "axes.spines.top": False,
    "axes.spines.right": False,
    "legend.frameon": False,
    "pdf.fonttype": 42,
})


def save_both(fig, name, also_intro=False):
    PAPER_FIG_DIR.mkdir(parents=True, exist_ok=True)
    for ext in ("pdf", "png"):
        meta = {"CreationDate": None} if ext == "pdf" else None
        fig.savefig(PAPER_FIG_DIR / f"{name}.{ext}", dpi=220, bbox_inches="tight", metadata=meta)
    if also_intro:
        INTRO_FIG_DIR.mkdir(parents=True, exist_ok=True)
        for ext in ("pdf", "png"):
            meta = {"CreationDate": None} if ext == "pdf" else None
            fig.savefig(INTRO_FIG_DIR / f"{name}.{ext}", dpi=220, bbox_inches="tight", metadata=meta)
    plt.close(fig)


def phi_np(s, a):
    return np.sign(s) * (np.abs(s) ** a)


def half_shoot_mp(m, p, lam, t=mp.mpf(0), side=-1):
    a = p - 1
    inv_a = mp.mpf(1) / a
    u = [mp.mpf(0)] * (m + 1)
    u[0] = mp.mpf(1)
    F = mp.mpf(0)
    for idx in range(m):
        j = side * m - side * idx
        V_j = t * j
        F = F + (lam - V_j) * mp.sign(u[idx]) * (mp.fabs(u[idx]) ** a)
        u[idx + 1] = u[idx] - mp.sign(F) * (mp.fabs(F) ** inv_a)
    return u[-1], F, u[:-1]


def bisect_mp(fn, a, b, tol=mp.mpf("1e-26")):
    lo, hi = mp.mpf(a), mp.mpf(b)
    flo = fn(lo)
    for _ in range(120):
        mid = (lo + hi) / 2
        if abs(hi - lo) <= tol:
            return mid
        fmid = fn(mid)
        if flo * fmid < 0:
            hi = mid
        else:
            lo = mid
            flo = fmid
    return (lo + hi) / 2


def compute_L_C(m, p_float):
    p = mp.mpf(str(p_float))
    a = p - 1
    scan = [mp.mpf(k) / 100 for k in range(1, 205)]
    ys = [half_shoot_mp(m, p, lv)[0] for lv in scan]
    L = None
    for i in range(len(scan) - 1):
        if ys[i] * ys[i + 1] <= 0:
            L = bisect_mp(lambda lv: half_shoot_mp(m, p, lv)[0], scan[i], scan[i + 1])
            break
    _, F, w = half_shoot_mp(m, p, L)
    A = sum(w[idx] ** p for idx in range(m)) / (a * F)
    B = sum((m - idx) * (w[idx] ** p) for idx in range(m)) / (a * F)
    C_pred = L * (B ** p) / (2 * a * F * A)
    return L, C_pred


def solve_gap(m, p_float, t_float):
    p = mp.mpf(str(p_float))
    a = p - 1
    t = mp.mpf(str(t_float))
    L, C_pred = compute_L_C(m, p_float)

    def R_full(lam):
        yL, FL, _ = half_shoot_mp(m, p, lam, t, side=-1)
        yR, FR, _ = half_shoot_mp(m, p, lam, t, side=1)
        if yL >= 0 or yR <= 0:
            return mp.nan
        r = -yL / yR
        return -FL + (r ** a) * FR - lam * mp.sign(yL) * (mp.fabs(yL) ** a)

    c_grid = [C_pred * mp.mpf(k) / 40 for k in range(1, 100)]
    lams = [L - c * (t ** p) for c in c_grid]
    vals = [R_full(lv) for lv in lams]
    lam2 = None
    for i in range(len(lams) - 1):
        if not mp.isnan(vals[i]) and not mp.isnan(vals[i + 1]) and vals[i] * vals[i + 1] <= 0:
            lam2 = bisect_mp(R_full, lams[i + 1], lams[i])
            break
    if lam2 is None:
        wide_lams = [L * (mp.mpf("0.85") + mp.mpf("0.20") * mp.mpf(k) / 400) for k in range(401)]
        wide_vals = [R_full(lv) for lv in wide_lams]
        for i in range(len(wide_lams) - 1):
            if not mp.isnan(wide_vals[i]) and not mp.isnan(wide_vals[i + 1]) and wide_vals[i] * wide_vals[i + 1] <= 0:
                lam2 = bisect_mp(R_full, wide_lams[i], wide_lams[i + 1])
                break
    assert lam2 is not None, f"Failed to bracket lam2 for m={m}, p={p_float}, t={t_float}"

    def ground_F(lam):
        u = [mp.mpf(0)] * (2 * m + 1)
        u[0] = mp.mpf(1)
        F_cur = mp.mpf(0)
        for idx in range(2 * m):
            j = -m + idx
            F_cur = F_cur + (lam - t * j) * mp.sign(u[idx]) * (mp.fabs(u[idx]) ** a)
            u[idx + 1] = u[idx] - mp.sign(F_cur) * (mp.fabs(F_cur) ** (mp.mpf(1) / a))
        return F_cur + (lam - t * m) * mp.sign(u[-1]) * (mp.fabs(u[-1]) ** a)

    lam1 = bisect_mp(ground_F, -mp.mpf(2 * m) * t, mp.mpf("1e-14"))
    return float(L), float(C_pred), float(lam2 - lam1)


def fig1_p3_witness():
    """Left: center residual R(lambda) crossing 0 inside [1-2e, 1-e]. Right: free vs tilted mode on P3."""
    t = 1e-4
    e = 1e-6
    lams = np.linspace(1 - 2 * e, 1 - e, 400)
    b = lams + t
    d = lams - t
    U = b ** 2 - 1
    V = 1 - d ** 2
    R = -b + d * np.sqrt(U / V) + lams * np.sqrt(U)
    lam_star = 0.9999986009592298

    fig, (ax, bx) = plt.subplots(1, 2, figsize=(6.9, 2.85))
    ax.axhline(0.0, color=GREY, lw=0.9, ls=":")
    ax.fill_between([1 - 2 * e, 1 - e], -0.007, 0.005, color=BLUE, alpha=0.07, lw=0)
    ax.plot((lams - 1.0) * 1e6, R * 1e3, color=BLUE, lw=1.6, label=r"$R(\lambda)\times 10^3$")
    ax.plot([(1 - 2 * e - 1) * 1e6, (1 - e - 1) * 1e6], [-5.0, 3.0], "s", color=ORANGE, ms=4.5,
            label="certified bounds")
    ax.plot((lam_star - 1) * 1e6, 0.0, "o", color=GREEN, ms=5.0, label=r"root $\lambda_2^*$")
    ax.annotate(r"$\lambda_2^* \approx 1 - 1.399\times 10^{-6}$", ((lam_star - 1) * 1e6, 0.0),
                (-1.88, 2.4), fontsize=8.5,
                arrowprops={"arrowstyle": "-", "color": GREY, "lw": 0.8})
    ax.set_xlim(-2.08, -0.92)
    ax.set_ylim(-6.8, 4.8)
    ax.set_xlabel(r"$(\lambda - 1) \times 10^6$")
    ax.set_ylabel(r"center residual $R(\lambda) \times 10^3$")
    ax.legend(loc="lower right", fontsize=8.5)
    # Remove unused shaded bounds outside xlim
    for coll in ax.collections:
        coll.remove()
    ax.axvspan(-2.0, -1.0, color=BLUE, alpha=0.07, lw=0)

    # Right panel: mode shape for t = 0 vs tilted t = 0.08 (exaggerated for visual clarity) vs t = 1e-4 inset note
    j = np.array([-1, 0, 1])
    w_free = np.array([1.0, 0.0, -1.0])
    # Exact mode at t = 0.05 for visual nodal shift
    t_vis = 0.05
    lam_vis = bisect_mp(
        lambda l: -(l + t_vis) + (l - t_vis) * mp.sqrt(((l + t_vis) ** 2 - 1) / (1 - (l - t_vis) ** 2)) + l * mp.sqrt((l + t_vis) ** 2 - 1),
        mp.mpf("0.9505"), mp.mpf("0.999")
    )
    lv = float(lam_vis)
    Uv = (lv + t_vis) ** 2 - 1
    Vv = 1 - (lv - t_vis) ** 2
    u_vis = np.array([1.0, -Uv, -Uv / Vv])

    bx.axhline(0.0, color=GREY, lw=0.9, ls=":")
    bx.plot(j, w_free, "o--", color=GREY, lw=1.2, ms=5, label=r"free $t=0$ ($u_0=0$)")
    bx.plot(j, u_vis, "s-", color=ORANGE, lw=1.6, ms=5.5, label=r"tilted $t=0.05$ ($u_0 < 0$)")
    bx.annotate(r"nodal shift $u_0 = -U < 0$", (0.0, u_vis[1]), (-0.42, -0.62), fontsize=8.5,
                ha="center",
                arrowprops={"arrowstyle": "-", "color": GREY, "lw": 0.8})
    bx.set_xticks([-1, 0, 1])
    bx.set_xticklabels([r"$-1$", r"$0$", r"$+1$"])
    bx.set_xlim(-1.25, 1.25)
    bx.set_ylim(-1.35, 1.25)
    bx.set_xlabel(r"vertex index $j$")
    bx.set_ylabel(r"eigenfunction amplitude $u_j$")
    bx.legend(loc="upper right", fontsize=8.5)

    fig.tight_layout(w_pad=2.2)
    save_both(fig, "fig1_p3_witness", also_intro=True)


def fig2_gap_scaling():
    """Subquadratic O(t^p) gap loss across P3, P5, P7 and p in {1.25, 1.50, 1.75}."""
    fig, (ax, bx) = plt.subplots(1, 2, figsize=(6.9, 2.9))
    ts = np.logspace(-6.0, -3.2, 10)
    styles = [
        (1, 1.25, BLUE, "-", r"$P_3,\ p=1.25$"),
        (1, 1.50, ORANGE, "-", r"$P_3,\ p=1.50$"),
        (2, 1.50, GREEN, "--", r"$P_5,\ p=1.50$"),
        (3, 1.75, GREY, "-.", r"$P_7,\ p=1.75$"),
    ]
    for m, p_val, col, ls, lbl in styles:
        losses = []
        L, C_pred = compute_L_C(m, p_val)
        for t in ts:
            _, _, g = solve_gap(m, p_val, float(t))
            losses.append(float(L) - g)
        ax.loglog(ts, losses, "o", color=col, ms=3.2)
        ax.loglog(ts, float(C_pred) * (ts ** p_val), ls, color=col, lw=1.2, label=lbl)

    ax.set_xlabel(r"tilt slope $t$")
    ax.set_ylabel(r"gap loss $L - \mathrm{gap}(t)$")
    ax.legend(loc="lower right", fontsize=8)

    # Right panel: C_num(t) / C_pred -> 1 as t -> 0+
    t_conv = np.logspace(-6, -2.8, 9)
    for m, p_val, col, ls, lbl in [
        (1, 1.50, ORANGE, "-", r"$P_3,\ p=1.50$"),
        (2, 1.50, GREEN, "--", r"$P_5,\ p=1.50$"),
        (3, 1.50, BLUE, ":", r"$P_7,\ p=1.50$"),
    ]:
        ratios = []
        L, C_pred = compute_L_C(m, p_val)
        for t in t_conv:
            _, _, g = solve_gap(m, p_val, float(t))
            C_num = (float(L) - g) / (float(t) ** p_val)
            ratios.append(C_num / float(C_pred))
        bx.semilogx(t_conv, ratios, "o" + ls, color=col, lw=1.3, ms=3.2, label=lbl)

    bx.axhline(1.0, color="black", lw=0.9, ls=":")
    bx.set_xlabel(r"tilt slope $t$")
    bx.set_ylabel(r"normalized coefficient $C_{\mathrm{num}}(t)/C$")
    bx.set_ylim(0.71, 1.04)
    bx.legend(loc="lower left", fontsize=8)

    fig.tight_layout(w_pad=2.2)
    save_both(fig, "fig2_gap_scaling", also_intro=True)


if __name__ == "__main__":
    fig1_p3_witness()
    fig2_gap_scaling()
    print("wrote figures cleanly")
