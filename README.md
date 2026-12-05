# Projective Invariance, Cayley–Bacharach Moduli, and Two-Sided SOS Rigidity for Entropic Ricci Curvature of Schur Multiplier Semigroups

[![CI](https://github.com/lluiseriksson/projective-cayley-bacharach-ricci/actions/workflows/ci.yml/badge.svg)](https://github.com/lluiseriksson/projective-cayley-bacharach-ricci/actions/workflows/ci.yml)

**Author:** Lluis Eriksson (Independent Researcher, Östersund, Sweden)  
**AIRR.SCIENCE Record:** [`ARR-2026-0DH9B5MBAB8R5AY7` v1](https://airr.science/papers/ARR-2026-0DH9B5MBAB8R5AY7/)  
**License:** Code under MIT (`LICENSE`); manuscript under CC-BY-4.0.

## Overview

This repository provides the manuscript, vector figures, standalone zero-Mathlib (`Init`-only) Lean 4.36.0 formalization, and AST-audited zero-float Python verification suite for **ARR-2026-0DH9B5MBAB8R5AY7 v1**:

> *Projective Invariance, Cayley–Bacharach Moduli, and Two-Sided SOS Rigidity for Entropic Ricci Curvature of Schur Multiplier Semigroups*

### Main Results
1. **Full $\mathrm{PGL}_{r+1}(\mathbb{R})$ Projective Invariance & Rank-2 Interpolant Shift (Theorem 3.1):** Strict positivity $\kappa_{\mathrm{BE}}^{\mathrm{cb}}(\mathcal{L}_V) > 0$ is invariant under all real projective transformations whose polar hyperplane misses $V$, with exact shift $\widetilde{S}^{(0)}(e) = S^{(0)}(e) + \frac{1}{2}(ce^T + ec^T)$ under $\Phi_c(x) = x/(1 + c^T x)$.
2. **Cayley–Bacharach / Koszul Classification & Universal Jacobian–Hessian Curvature Law (Theorem 4.1):** Every $2^r$-point real affine transversal complete intersection $V = \{Q_1 = \dots = Q_r = 0\} \subset \mathbb{R}^r$ satisfies $\kappa_{\mathrm{BE}}^{\mathrm{cb}}(\mathcal{L}_V) = \min_i 4\lambda_{\min}(J_i^T \mathcal{H}^{-1} J_i)$, refuting hypercube and projective-hypercube rigidity in every $r \ge 3$ ($+6$ projective moduli in $r=3$, $+20$ in $r=4$), witnessed by the Galois-rational $8$-tuple $V_{\mathrm{CB}} \subset \mathbb{Q}^3$ with all $70/70$ coplanarity determinants nonzero.
3. **Exact Involution & Parallelogram-Face No-Go Rigidity of Two-Sided Linear Operator SOS (Theorem 5.1):** Canonical edge symmetry holds iff $(J_i^{-1}J_j)^2 = I_r$ iff $V = M(Q_r)$; even arbitrary non-symmetric two-sided linear operator SOS factorizations are feasible on $\{(0,0),(1,0),(0,1),(a,b)\}$ iff $(a,b) \in \{(1,1),(-1,1),(1,-1)\}$, forcing every coplanar $4$-tuple in $\mathbb{R}^r$ ($r \ge 2$) to be a parallelogram.
4. **Hereditary Subset Lifting, Unified $K_d$ Edge-Symmetric SOS & All-Simplex Kubo–Ando Bounds (Theorem 6.1):** Exact $\kappa_{\mathrm{CM},\Lambda}^{\mathrm{cb}} = \kappa_{\mathrm{BE}}^{\mathrm{cb}}$ on all right triangles and orthogonal-corner simplices; unified one-line edge-symmetric operator $L_{ij} = \frac{2}{d+2}P_{ij} + \frac{d}{d+2}P_W$ on all $K_d$ ($d \ge 2$); and strictly positive universal Kubo–Ando curvature and $\mathrm{CMLSI}$ on every non-degenerate $(r+1)$-point simplex $T \subset \mathbb{R}^r$.

## Verification

- **Layer 1 (Lean 4.36.0, `Init`-only, scalar algebraic cores):**
  ```bash
  lean -DwarningAsError=true lean/ProjectiveCayleyBacharachRicci.lean
  ```
  18/18 standalone theorems, `0 sorry`, `0 warnings`, `0 native_decide`, zero external dependencies.
- **Layer 2 (AST-audited zero-float Python, exact matrix certificates):**
  ```bash
  pytest -s tests/test_verify.py
  ```
  `AST_AUDIT: ZERO_FLOAT_AST_CLEAN`, 5/5 exact certificates (`cert_1`..`cert_5`), deterministic `verify/c12_exact_certificate.json` with:
  ```text
  master_sha256: cfb83cb24a43e359251560a992702247b4927276624bd3919309d8917a3ab059
  ```
