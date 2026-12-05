"""
Generate publication-grade vector figures for Cycle 12 (ARR-2026-0DH9B5MBAB8R5AY7 v1).
Executed on OVH Limburgo (/srv/work/lenovo-dell/hilo1-cycle12/repo).
Uses TrueType font embedding (pdf.fonttype = 42), Unicode typography, zero label overlap.
"""
import pathlib
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

plt.rcParams.update({
    "pdf.fonttype": 42,
    "ps.fonttype": 42,
    "font.family": "DejaVu Sans",
    "font.size": 9.3,
    "axes.titlesize": 10.3,
    "axes.labelsize": 9.3,
    "legend.fontsize": 7.6,
    "xtick.labelsize": 8.4,
    "ytick.labelsize": 8.4,
})

OUT = pathlib.Path(__file__).resolve().parent


def quad_kappa_jh(a, b):
    if abs(a) < 1e-4 or abs(b) < 1e-4 or abs(a + b - 1.0) < 1e-4:
        return 0.0
    H1 = np.array([[2.0 * b, -(a - 1.0)], [-(a - 1.0), 0.0]])
    H2 = np.array([[0.0, -(b - 1.0)], [-(b - 1.0), 2.0 * a]])
    Hgram = np.array([
        [np.sum(H1 * H1), np.sum(H1 * H2)],
        [np.sum(H2 * H1), np.sum(H2 * H2)],
    ])
    Hinv = np.linalg.inv(Hgram)
    pts = [(0.0, 0.0), (1.0, 0.0), (0.0, 1.0), (a, b)]
    kmin = np.inf
    for x, y in pts:
        J = np.array([
            [2.0 * b * x - (a - 1.0) * y - b, -(a - 1.0) * x],
            [-(b - 1.0) * y, 2.0 * a * y - (b - 1.0) * x - a],
        ])
        M = 4.0 * (J.T @ Hinv @ J)
        kmin = min(kmin, float(np.linalg.eigvalsh(0.5 * (M + M.T))[0]))
    return max(0.0, kmin)


def make_fig1():
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.4, 4.45), dpi=300)

    # --- Panel (a): Quadrilateral Curvature Landscape & 3 Isolated Parallelogram SOS Points ---
    xs = np.linspace(-1.55, 2.35, 240)
    ys = np.linspace(-2.25, 2.35, 260)
    X, Y = np.meshgrid(xs, ys)
    Z = np.zeros_like(X)
    for r_i in range(X.shape[0]):
        for c_i in range(X.shape[1]):
            Z[r_i, c_i] = quad_kappa_jh(X[r_i, c_i], Y[r_i, c_i])

    cs = ax1.contourf(X, Y, Z, levels=np.linspace(0.0, 1.05, 22), cmap="YlGnBu", alpha=0.88)
    cbar = fig.colorbar(cs, ax=ax1, fraction=0.046, pad=0.03)
    cbar.set_label(r"Exact $\kappa_{\mathrm{BE}}^{\mathrm{cb}}(a, b)$", fontsize=8.6)

    # Collinear zero-curvature walls: a=0, b=0, a+b=1
    ax1.axvline(0.0, color="#7b241c", ls="--", lw=1.2, alpha=0.85)
    ax1.axhline(0.0, color="#7b241c", ls="--", lw=1.2, alpha=0.85)
    t_line = np.linspace(-1.55, 2.35, 100)
    ax1.plot(t_line, 1.0 - t_line, color="#7b241c", ls="--", lw=1.2, alpha=0.85,
             label=r"Collinear $\kappa=0$ walls ($a=0, b=0, a+b=1$)")

    # The ONLY 3 parallelogram points where 2-sided linear SOS is feasible!
    ax1.scatter([1.0, -1.0, 1.0], [1.0, 1.0, -1.0], color="#1e8449", edgecolors="white",
                marker="*", s=180, zorder=8, label=r"2-sided linear SOS feasible (parallelograms only)")

    # Certified obstructed non-parallelogram landmarks
    ax1.scatter([2.0, 1.5, -1.0], [1.0, 1.5, -1.0], color="#c0392b", edgecolors="white",
                marker="X", s=80, zorder=7, label=r"Certified $\kappa_{\mathrm{BE}}>0$, 2-sided SOS obstructed")

    ax1.annotate(r"Square $(1,1)$", xy=(1.0, 1.0), xytext=(0.15, 1.48), fontsize=7.6, color="#145a32",
                 fontweight="bold", arrowprops=dict(arrowstyle="->", color="#145a32", lw=0.8))
    ax1.annotate(r"Trapezoid $(2,1)$", xy=(2.0, 1.0), xytext=(1.32, 0.35), fontsize=7.6, color="#922b21",
                 arrowprops=dict(arrowstyle="->", color="#922b21", lw=0.8))
    ax1.annotate(r"Kite $(\frac{3}{2},\frac{3}{2})$", xy=(1.5, 1.5), xytext=(1.22, 1.98), fontsize=7.6, color="#922b21",
                 arrowprops=dict(arrowstyle="->", color="#922b21", lw=0.8))
    ax1.annotate(r"Dart $(-1,-1)$", xy=(-1.0, -1.0), xytext=(-1.42, -0.45), fontsize=7.6, color="#922b21",
                 arrowprops=dict(arrowstyle="->", color="#922b21", lw=0.8))

    ax1.set_xlim(-1.55, 2.35)
    ax1.set_ylim(-2.25, 2.35)
    ax1.set_xlabel(r"Fourth vertex coordinate $a$")
    ax1.set_ylabel(r"Fourth vertex coordinate $b$")
    ax1.set_title(r"(a) Quadrilateral $\kappa_{\mathrm{BE}}^{\mathrm{cb}}$ & Parallelogram SOS Rigidity")
    ax1.legend(loc="lower center", framealpha=0.94, fontsize=6.6)

    # --- Panel (b): Cayley-Bacharach Moduli Dimension vs PGL_{r+1} and Aff(r) ---
    rs = np.arange(1, 7)
    dim_gr = rs * ((rs + 2) * (rs + 1) // 2 - rs)
    dim_pgl = (rs + 1) ** 2 - 1
    dim_aff = rs * (rs + 1)
    moduli_pgl = np.maximum(0, dim_gr - dim_pgl)

    ax2.fill_between(rs[2:], dim_pgl[2:], dim_gr[2:], color="#fcf3cf", alpha=0.85,
                     label=r"Non-hypercube CB moduli beyond $\mathrm{PGL}_{r+1}$")
    ax2.plot(rs, dim_gr, "s-", color="#1f618d", lw=2.3, ms=6.2,
             label=r"$\dim\mathrm{Gr}(r, \binom{r+2}{2})$ (all $2^r$-pt CB quadric systems)")
    ax2.plot(rs, dim_pgl, "o--", color="#d35400", lw=2.0, ms=5.8,
             label=r"$\dim\mathrm{PGL}_{r+1} = (r+1)^2 - 1$ (projective hypercubes)")
    ax2.plot(rs, dim_aff, "^:", color="#1e8449", lw=1.9, ms=5.8,
             label=r"$\dim\mathrm{Aff}(r) = r(r+1)$ (affine parallelepipeds)")

    for r_i, g_i, m_i in [(3, 21, 6), (4, 44, 20), (5, 80, 45), (6, 132, 84)]:
        if r_i == 3:
            ax2.annotate(f"$r=3$: $+{m_i}$ moduli\n($V_{{\\mathrm{{CB}}}} \\subset \\mathbb{{Q}}^3$)",
                         xy=(3, 21), xytext=(1.15, 42), fontsize=7.6, color="#7d6608",
                         arrowprops=dict(arrowstyle="->", color="#7d6608", lw=0.8))
        elif r_i == 4:
            ax2.annotate(f"$r=4$: $+{m_i}$ moduli", xy=(4, 44), xytext=(2.25, 68), fontsize=7.6, color="#7d6608",
                         arrowprops=dict(arrowstyle="->", color="#7d6608", lw=0.8))
        elif r_i == 5:
            ax2.annotate(f"$r=5$: $+{m_i}$", xy=(5, 80), xytext=(3.65, 96), fontsize=7.6, color="#7d6608",
                         arrowprops=dict(arrowstyle="->", color="#7d6608", lw=0.8))
        elif r_i == 6:
            ax2.annotate(f"$r=6$: $+{m_i}$", xy=(6, 132), xytext=(4.65, 136), fontsize=7.6, color="#7d6608",
                         arrowprops=dict(arrowstyle="->", color="#7d6608", lw=0.8))

    ax2.set_xlim(0.8, 6.25)
    ax2.set_ylim(-4, 152)
    ax2.set_xticks(rs)
    ax2.set_xlabel("Affine embedding dimension $r$")
    ax2.set_ylabel("Algebraic moduli dimension")
    ax2.set_title(r"(b) Cayley–Bacharach Moduli Explosion Beyond $\mathrm{PGL}_{r+1}$")
    ax2.grid(True, ls=":", alpha=0.45)
    ax2.legend(loc="upper left", framealpha=0.93, fontsize=7.1)

    fig.tight_layout(pad=1.3)
    fig.savefig(OUT / "fig1_projective_cb_moduli.pdf")
    plt.close(fig)


def isosceles_bounds(c):
    # Triangle (0,0), (c,0), (c/2, h) with legs 1, 1 and base c -> h = sqrt(1 - c^2/4)
    h = np.sqrt(max(1e-12, 1.0 - 0.25 * c * c))
    pts = np.array([[0.0, 0.0], [c, 0.0], [0.5 * c, h]])
    # 1. Exact k_BE
    cos_ap = 1.0 - 0.5 * c * c
    k_ap = min(1.0 + cos_ap, (1.0 + cos_ap ** 2) / (1.0 + cos_ap))
    cb = 0.5 * c
    s2 = 1.0 - cb ** 2
    B = 1.0 + c ** 2 - 2.0 * c * (cb ** 3)
    C = (c ** 2) * (1.0 - cb ** 4)
    k_base = (B - np.sqrt(max(0.0, B ** 2 - 4.0 * s2 * C))) / (2.0 * s2)
    k_be = min(k_ap, k_base)

    # 2. Hereditary corner-parallelogram bound max_{i=0,1,2} k_BE(P_i)
    k_para = 0.0
    for i in range(3):
        others = [j for j in range(3) if j != i]
        M = np.column_stack([pts[others[0]] - pts[i], pts[others[1]] - pts[i]])
        B_inv = np.linalg.inv(M)
        G_B = B_inv @ B_inv.T
        G_B2 = G_B * G_B
        k_i = np.inf
        for s1 in [-1.0, 1.0]:
            for s2_ in [-1.0, 1.0]:
                Ms = M @ np.diag([s1, s2_])
                H = Ms @ G_B2 @ Ms.T
                k_i = min(k_i, 1.0 / float(np.linalg.eigvalsh(0.5 * (H + H.T))[-1]))
        k_para = max(k_para, k_i)

    # 3. Unified Aff(2,R)-transported K_3 edge-symmetric SOS bound!
    L_k3 = {
        (0, 1): np.array([[1.0, 0.2], [0.0, 0.6]]),
        (0, 2): np.array([[0.6, 0.0], [0.2, 1.0]]),
        (1, 2): np.array([[0.8, -0.2], [-0.2, 0.8]]),
    }
    M_tri = np.column_stack([pts[1] - pts[0], pts[2] - pts[0]])
    Minv = np.linalg.inv(M_tri)
    k_simp = np.inf
    for i in range(3):
        js = [j for j in range(3) if j != i]
        U = np.array([pts[j] - pts[i] for j in js])
        G_inv = np.linalg.inv(U @ U.T)
        Ls = []
        for j in js:
            key = (i, j) if i < j else (j, i)
            Ls.append(M_tri @ L_k3[key] @ Minv)
        Row = np.hstack(Ls)
        M_sos = Row @ np.kron(G_inv, np.eye(2)) @ Row.T
        k_simp = min(k_simp, 1.0 / float(np.linalg.eigvalsh(0.5 * (M_sos + M_sos.T))[-1]))
    return k_be, k_para, k_simp


def make_fig2():
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.4, 4.45), dpi=300)

    # --- Panel (a): Unified K_d Edge-Symmetric Operator SOS Eigenvalue Spectrum ---
    ds = np.arange(2, 13)
    lam_rad = ds / (ds + 2.0)
    lam_perp = np.array([(d**3 - d**2 + 4*d - 1) / (d * (d + 2.0)**2) for d in ds])

    ax1.fill_between(ds[1:], lam_perp[1:], lam_rad[1:], color="#d6eaf8", alpha=0.80,
                     label=r"Strict spectral margin $\frac{(3d-1)(d-1)}{d(d+2)^2} > 0$")
    ax1.plot(ds, lam_rad, "o-", color="#1f618d", lw=2.3, ms=6,
             label=r"Radial max $\lambda_{\mathrm{rad}}(d) = \frac{d}{d+2} = \kappa_{\mathrm{BE}}(K_d)^{-1}$")
    ax1.plot(ds[1:], lam_perp[1:], "s--", color="#d35400", lw=2.0, ms=5.8,
             label=r"Orthogonal $\lambda_\perp(d) = \frac{d^3 - d^2 + 4d - 1}{d(d+2)^2}$ (mult. $d-2$)")

    ax1.annotate(r"$K_3$: $\frac{3}{5}$ vs $\frac{29}{75}$", xy=(3, 29/75), xytext=(4.2, 0.36),
                 fontsize=7.8, color="#a04000", arrowprops=dict(arrowstyle="->", color="#a04000", lw=0.8))
    ax1.annotate(r"$K_4$: $\frac{2}{3}$ vs $\frac{7}{16}$", xy=(4, 7/16), xytext=(5.5, 0.45),
                 fontsize=7.8, color="#a04000", arrowprops=dict(arrowstyle="->", color="#a04000", lw=0.8))
    ax1.annotate(r"$K_6$: $\frac{3}{4}$ vs $\frac{203}{384}$", xy=(6, 203/384), xytext=(7.2, 0.50),
                 fontsize=7.8, color="#a04000", arrowprops=dict(arrowstyle="->", color="#a04000", lw=0.8))

    ax1.set_xlim(1.7, 12.3)
    ax1.set_ylim(0.28, 1.06)
    ax1.set_xticks(ds)
    ax1.set_xlabel(r"Simplex order $d$ ($K_d$ with $L^2 = 2$)")
    ax1.set_ylabel(r"Operator SOS eigenvalue on $W = \mathbf{1}^\perp$")
    ax1.set_title(r"(a) Unified $K_d$ Edge-Symmetric SOS Spectrum ($L_{ij} = \frac{2}{d+2}P_{ij} + \frac{d}{d+2}P_W$)")
    ax1.grid(True, ls=":", alpha=0.45)
    ax1.legend(loc="lower right", framealpha=0.93, fontsize=7.3)

    # --- Panel (b): Universal Kubo-Ando Bounds on Isosceles Triangles (1, 1, c) ---
    cs = np.linspace(0.08, 1.98, 280)
    k_bes, k_paras, k_simps = [], [], []
    for c in cs:
        kb, kp, ks = isosceles_bounds(c)
        k_bes.append(kb)
        k_paras.append(kp)
        k_simps.append(ks)
    k_bes = np.array(k_bes)
    k_paras = np.array(k_paras)
    k_simps = np.array(k_simps)
    k_env = np.maximum(k_paras, k_simps)

    ax2.plot(cs, k_bes, "-", color="#1b2631", lw=2.3, label=r"Exact Bakry–Émery $\kappa_{\mathrm{BE}}^{\mathrm{cb}}(1,1,c)$")
    ax2.plot(cs, k_simps, "--", color="#2874a6", lw=1.9, label=r"$\mathrm{Aff}(2)$-transported $K_3$ SOS $\kappa_{\mathrm{simp}}$")
    ax2.plot(cs, k_paras, ":", color="#1e8449", lw=2.0, label=r"Corner-parallelogram subset bound $\kappa_{\mathrm{para}}$")
    ax2.fill_between(cs, 0.0, k_env, color="#d5f5e3", alpha=0.55,
                     label=r"Certified $\mathrm{GE}_\Lambda^{\mathrm{cb}}$ & $\mathrm{CMLSI} \geq 2\max(\kappa_{\mathrm{simp}},\kappa_{\mathrm{para}})$")

    # Exact sharp touchpoints: equilateral c=1 (5/6) and right angle c=sqrt(2) (1)
    ax2.scatter([1.0, np.sqrt(2.0)], [5.0 / 6.0, 1.0], color="#c0392b", s=55, zorder=7)
    ax2.annotate(r"Equilateral $K_3$ ($c=1$, exact $\frac{5}{6}$)", xy=(1.0, 5.0/6.0), xytext=(0.12, 0.86),
                 fontsize=7.8, color="#922b21", arrowprops=dict(arrowstyle="->", color="#922b21", lw=0.8))
    ax2.annotate(r"Right angle ($c=\sqrt{2}$, exact $1$)", xy=(np.sqrt(2.0), 1.0), xytext=(1.22, 1.07),
                 fontsize=7.8, color="#922b21", arrowprops=dict(arrowstyle="->", color="#922b21", lw=0.8))

    ax2.set_xlim(0.04, 2.02)
    ax2.set_ylim(-0.02, 1.24)
    ax2.set_xlabel(r"Base length $c$ of isosceles triangle $(1, 1, c)$")
    ax2.set_ylabel(r"Certified Kubo–Ando curvature lower bound")
    ax2.set_title(r"(b) Universal Strictly Positive Kubo–Ando Bounds on All Triangles")
    ax2.grid(True, ls=":", alpha=0.45)
    ax2.legend(loc="upper left", framealpha=0.92, fontsize=7.0)

    fig.tight_layout(pad=1.3)
    fig.savefig(OUT / "fig2_unified_simplex_sos.pdf")
    plt.close(fig)


if __name__ == "__main__":
    make_fig1()
    make_fig2()
    print("C12_FIGURES_OK: fig1_projective_cb_moduli.pdf, fig2_unified_simplex_sos.pdf")
