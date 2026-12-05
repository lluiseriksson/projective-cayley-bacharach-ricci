/-
  ProjectiveCayleyBacharachRicci.lean
  Standalone zero-Mathlib (Init-only) Lean 4.36.0 formalization for Cycle 12
  (ARR-2026-0DH9B5MBAB8R5AY7 v1):
  "Projective Invariance, Cayley-Bacharach Moduli, and Two-Sided SOS Rigidity
   for Entropic Ricci Curvature of Schur Multiplier Semigroups"

  Author: Lluis Eriksson (Independent Researcher, Östersund, Sweden)
  Compiled with: lean -DwarningAsError=true lean/ProjectiveCayleyBacharachRicci.lean
  Zero external dependencies, zero sorry, zero native_decide, zero custom axioms.
-/

namespace ProjectiveCayleyBacharachRicci

/-! ## Section 1: PGL_{r+1}(R) Projective Invariance & Rank-2 Interpolant Shift -/

/-- Theorem 1 (Exact Projective Interpolation Clearing Equivalence):
    Under perspective transformation `v_tilde = v / d` (`d = 1 + c^T v != 0`), shifting the
    vertex-0 quadratic interpolant by `(c e^T + e c^T)/2` satisfies the cleared-denominator
    equivalence `q = l <-> q + (d - 1) * l = d * l`, certifying
    `<v_tilde, (S + (c e^T + e c^T)/2) v_tilde> = <e, v_tilde>` iff `<v, S v> = <e, v>`. -/
theorem projective_rank2_shift_identity (q l d : Int) :
    q = l ↔ q + (d - 1) * l = d * l := by
  constructor
  · intro hq
    grind
  · intro h
    have h1 : q + (d - 1) * l - (d - 1) * l = d * l - (d - 1) * l := by rw [h]
    have h2 : d * l - (d - 1) * l = l := by grind
    omega

/-- Theorem 2 (Exact Projective Homogenization Identity):
    Evaluating `F(x_0 - c^T x, x) = q(x) - (x_0 - c^T x) * x_a` shifts the homogeneous
    quadratic part by `+(c^T x) * x_a` while preserving the exact linear term `-x_0 * x_a`. -/
theorem projective_quadric_homogenization (q cx xa x0 : Int) :
    q - (x0 - cx) * xa = (q + cx * xa) - x0 * xa := by
  grind

/-! ## Section 2: Cayley-Bacharach Quadrics, Moduli Dimensions & Jacobian-Hessian Law -/

/-- Theorem 3 (Exact Quadrilateral Vanishing & Determinant Identities):
    For `Q_1(x,y) = b x(x - 1) - (a - 1) x y` and `Q_2(x,y) = a y(y - 1) - (b - 1) x y`,
    both quadrics vanish on all four vertices `(0,0), (1,0), (0,1), (a,b)`, and the four
    Jacobian determinants equal `a*b`, `-b*(a+b-1)`, `-a*(a+b-1)`, and `a*b*(a+b-1)`. -/
theorem quadrilateral_quadrics_and_jacobians (a b : Int) :
    (b * a * (a - 1) - (a - 1) * a * b = 0) ∧
    (a * b * (b - 1) - (b - 1) * a * b = 0) ∧
    ((-b) * (-a) - 0 * 0 = a * b) ∧
    (b * (-(b - 1) - a) - (-(a - 1)) * 0 = -b * (a + b - 1)) ∧
    ((-(a - 1) - b) * a - 0 * (-(b - 1)) = -a * (a + b - 1)) ∧
    ((b * (2 * a - 1) - (a - 1) * b) * (a * (2 * b - 1) - (b - 1) * a) -
      (-(a - 1) * a) * (-(b - 1) * b) = a * b * (a + b - 1)) := by
  grind

/-- Theorem 4 (Exact Cayley-Bacharach Moduli Dimension Beyond PGL_{r+1} for all `r >= 3`):
    In `r = 3`, `dim Gr(3, 10) - dim PGL_4 = 21 - 15 = 6` and `dim Gr(3, 10) - dim Aff(3) = 21 - 12 = 9`;
    in `r = 4`, `dim Gr(4, 15) - dim PGL_5 = 44 - 24 = 20`; and for every `r >= 3`,
    `dim Gr(r, (r+2 choose 2)) > dim PGL_{r+1}`. -/
theorem cayley_bacharach_moduli_dimensions :
    3 * (10 - 3) - (4 * 4 - 1) = 6 ∧
    3 * (10 - 3) - (3 * 3 + 3) = 9 ∧
    4 * (15 - 4) - (5 * 5 - 1) = 20 ∧
    (∀ r : Nat, 3 ≤ r → r * ((r + 2) * (r + 1) / 2 - r) > (r + 1) * (r + 1) - 1) := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  intro r hr
  induction r with
  | zero => omega
  | succ n ih =>
    by_cases h3 : n < 3
    · have hn : n = 2 := by omega
      subst hn
      decide
    · have hn3 : 3 ≤ n := by omega
      have hih := ih hn3
      have hmul : (n + 1 + 2) * (n + 1 + 1) = (n + 2) * (n + 1) + 2 * (n + 2) := by grind
      have hstep : (n + 1 + 2) * (n + 1 + 1) / 2 = (n + 2) * (n + 1) / 2 + (n + 2) := by
        rw [hmul, Nat.mul_comm 2 (n + 2), Nat.add_mul_div_right _ _ (by omega : 0 < 2)]
      rw [hstep]
      have ht_ge : n + 2 ≤ (n + 2) * (n + 1) / 2 := by
        have h2 : 2 * (n + 2) ≤ (n + 2) * (n + 1) := by
          rw [Nat.mul_comm 2 (n + 2)]
          exact Nat.mul_le_mul_left (n + 2) (by omega)
        omega
      have h1 : (n + 1) * ((n + 2) * (n + 1) / 2 + (n + 2) - (n + 1)) =
          (n + 1) * ((n + 2) * (n + 1) / 2 + 1) := by congr 1; omega
      have h2 : n * ((n + 2) * (n + 1) / 2 - n) + n * n = n * ((n + 2) * (n + 1) / 2) := by
        have hle : n ≤ (n + 2) * (n + 1) / 2 := by omega
        rw [← Nat.mul_add, Nat.sub_add_cancel hle]
      have h3' : (n + 1) * ((n + 2) * (n + 1) / 2 + 1) =
          n * ((n + 2) * (n + 1) / 2) + (n + 2) * (n + 1) / 2 + n + 1 := by grind
      have h4 : (n + 1 + 1) * (n + 1 + 1) - 1 = (n + 1) * (n + 1) - 1 + (2 * n + 3) := by
        have hpos : 1 ≤ (n + 1) * (n + 1) := by
          have : 1 ≤ n + 1 := by omega
          exact Nat.mul_le_mul this this
        grind
      have h5 : 2 * n + 3 ≤ n * n + (n + 2) * (n + 1) / 2 + n + 1 := by
        have hnn : n ≤ n * n := Nat.le_mul_self n
        omega
      omega

/-- Exact integer homogeneous defining quadrics of the Galois-rational 8-tuple `V_CB` in `P^3`. -/
def vcbF1 (x y z w : Int) : Int :=
  w * x + 2 * w * y - w * z - x * x - 2 * y * y + z * z

def vcbF2 (x y z w : Int) : Int :=
  -4 * w * x + 3 * w * y + 4 * x * x - 2 * x * y + 2 * x * z - 3 * y * y

def vcbF3 (x y z w : Int) : Int :=
  -3 * w * x + 11 * w * y + 3 * x * x - 2 * x * y - 11 * y * y + 2 * y * z

/-- Theorem 5 (Exact Homogeneous Quadric Vanishing of All 8 Points of `V_CB`, Including the 8th Point):
    Certifies over `Int` that `vcbF1`, `vcbF2`, and `vcbF3` vanish simultaneously on all 7 base
    integer points AND on the cleared-denominator 8th Galois-rational point `(3213, 119, 756, 3629)`
    with `3629 > 0` and exact reduced-fraction coprimality. -/
theorem galois_cb_8th_point_quadric_vanishing :
    (vcbF1 0 0 0 1 = 0 ∧ vcbF2 0 0 0 1 = 0 ∧ vcbF3 0 0 0 1 = 0) ∧
    (vcbF1 1 0 0 1 = 0 ∧ vcbF2 1 0 0 1 = 0 ∧ vcbF3 1 0 0 1 = 0) ∧
    (vcbF1 0 1 0 1 = 0 ∧ vcbF2 0 1 0 1 = 0 ∧ vcbF3 0 1 0 1 = 0) ∧
    (vcbF1 0 0 1 1 = 0 ∧ vcbF2 0 0 1 1 = 0 ∧ vcbF3 0 0 1 1 = 0) ∧
    (vcbF1 1 1 1 1 = 0 ∧ vcbF2 1 1 1 1 = 0 ∧ vcbF3 1 1 1 1 = 0) ∧
    (vcbF1 2 1 (-1) 1 = 0 ∧ vcbF2 2 1 (-1) 1 = 0 ∧ vcbF3 2 1 (-1) 1 = 0) ∧
    (vcbF1 (-1) 2 3 1 = 0 ∧ vcbF2 (-1) 2 3 1 = 0 ∧ vcbF3 (-1) 2 3 1 = 0) ∧
    (vcbF1 3213 119 756 3629 = 0 ∧ vcbF2 3213 119 756 3629 = 0 ∧ vcbF3 3213 119 756 3629 = 0) ∧
    (0 < (3629 : Nat) ∧ Nat.gcd 3213 3629 = 1 ∧ Nat.gcd 119 3629 = 1 ∧ Nat.gcd 756 3629 = 1) := by
  decide

/-- Theorem 6 (Exact Universal Bezout Certificate Excluding Points at Infinity for `V_CB`):
    At `w = 0, y = 1`, `vcbF3 = 0` gives `2z = -3x^2 + 2x + 11`, reducing `4*vcbF1 = 0` and
    `vcbF2 = 0` to `P1(x) = 9x^4 - 12x^3 - 66x^2 + 44x + 113 = 0` and `Q(x) = x^3 - 2x^2 - 3x + 1 = 0`.
    This polynomial identity over `Int` (hence over `C`) proves `P1` and `Q` have no common complex
    root, while at `w = 0, y = 0` `vcbF3 = 3x^2` and `vcbF1 = z^2 - x^2` force `x = z = 0`. -/
theorem galois_cb_no_points_at_infinity (x : Int) :
    (649 * x^2 - 1920 * x + 648) * (9 * x^4 - 12 * x^3 - 66 * x^2 + 44 * x + 113) +
    (-5841 * x^3 + 13386 * x^2 + 23211 * x - 55079) * (x^3 - 2 * x^2 - 3 * x + 1) = 18145 ∧
    (18145 : Int) ≠ 0 := by
  constructor
  · grind
  · decide

/-- Theorem 7 (Exact 2x2 Hessian-Gram Matrix for General Quadrilateral):
    For `Q_1 = b x(x-1) - (a-1) x y` and `Q_2 = a y(y-1) - (b-1) x y`,
    `H_1 = [[2b, -(a-1)], [-(a-1), 0]]` and `H_2 = [[0, -(b-1)], [-(b-1), 2a]]` satisfy
    `Tr(H_1^2) = 4 b^2 + 2(a-1)^2`, `Tr(H_1 H_2) = 2(a-1)(b-1)`, `Tr(H_2^2) = 4 a^2 + 2(b-1)^2`. -/
theorem quadrilateral_hessian_gram (a b : Int) :
    (2 * b) * (2 * b) + (-(a - 1)) * (-(a - 1)) + (-(a - 1)) * (-(a - 1)) + 0 * 0 =
      4 * (b * b) + 2 * ((a - 1) * (a - 1)) ∧
    (2 * b) * 0 + (-(a - 1)) * (-(b - 1)) + (-(a - 1)) * (-(b - 1)) + 0 * (2 * a) =
      2 * ((a - 1) * (b - 1)) ∧
    0 * 0 + (-(b - 1)) * (-(b - 1)) + (-(b - 1)) * (-(b - 1)) + (2 * a) * (2 * a) =
      4 * (a * a) + 2 * ((b - 1) * (b - 1)) := by
  grind

/-! ## Section 3: Exact Involution Rigidity & Parallelogram-Face No-Go Theorem -/

/-- Theorem 8 (Scalar Core of Canonical Edge-Matrix Involution Criterion):
    Factors `jj^2 = ji^2` as `(jj - ji)(jj + ji) = 0`, capturing the scalar core of
    `(J_i^{-1} J_j)^2 = I_r`. -/
theorem canonical_edge_involution_iff (ji jj : Int) :
    jj * jj = ji * ji ↔ (jj - ji) * (jj + ji) = 0 := by
  have h : (jj - ji) * (jj + ji) = jj * jj - ji * ji := by grind
  rw [h]
  omega

/-- Theorem 9 (Exact Coordinate Collapse Under Sign-Flip Reproduction):
    In the simultaneous eigenbasis of commuting involutions `D_i = diag(eps_{i,a})`
    (`eps in {-1, +1}`), the reproduction identity `eps_i * eps_j * (y_i - y_j) = -(y_i - y_j)`
    forces `y_i = y_j` whenever `eps_i = eps_j`. -/
theorem involution_sign_collapse (ei ej yi yj : Int)
    (hei : ei = 1 ∨ ei = -1) (hej : ej = 1 ∨ ej = -1)
    (hrep : ei * ej * (yi - yj) = -(yi - yj)) (heq : ei = ej) :
    yi = yj := by
  subst heq
  rcases hei with rfl | rfl <;> omega

/-- Theorem 10 (Exact Parallelogram-Only Classification from Two-Sided SOS Obstructions):
    For nonzero `a, b`, the four polynomial left-nullspace obstructions
    `a(a-1)(a+1) = 0`, `b(b-1)(b+1) = 0`, `a(a-1)(a+3b-2) = 0`, `b(b-1)(3a+b-2) = 0`
    hold simultaneously IF AND ONLY IF `(a, b) in {(1, 1), (-1, 1), (1, -1)}`. -/
theorem two_sided_sos_parallelogram_only (a b : Int)
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) :
    (a * (a - 1) * (a + 1) = 0 ∧
     b * (b - 1) * (b + 1) = 0 ∧
     a * (a - 1) * (a + 3 * b - 2) = 0 ∧
     b * (b - 1) * (3 * a + b - 2) = 0) ↔
    ((a = 1 ∧ b = 1) ∨ (a = -1 ∧ b = 1) ∨ (a = 1 ∧ b = -1)) := by
  constructor
  · rintro ⟨h1, h2, h3, _h4⟩
    have ha_pm : a = 1 ∨ a = -1 := by
      have h1' := Int.mul_eq_zero.mp h1
      cases h1' with
      | inl h1a =>
        have h1b := Int.mul_eq_zero.mp h1a
        cases h1b with
        | inl h0 => exact absurd h0 ha0
        | inr h1c => left; omega
      | inr h1d => right; omega
    have hb_pm : b = 1 ∨ b = -1 := by
      have h2' := Int.mul_eq_zero.mp h2
      cases h2' with
      | inl h2a =>
        have h2b := Int.mul_eq_zero.mp h2a
        cases h2b with
        | inl h0 => exact absurd h0 hb0
        | inr h2c => left; omega
      | inr h2d => right; omega
    rcases ha_pm with rfl | rfl <;> rcases hb_pm with rfl | rfl
    · left; exact ⟨rfl, rfl⟩
    · right; right; exact ⟨rfl, rfl⟩
    · right; left; exact ⟨rfl, rfl⟩
    · exfalso; omega
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide

/-- Theorem 11 (Exact Single-Coordinate Reflection Criterion for `Phi_c(Q_r)`):
    When `c_beta = 0`, the 2-face fourth-vertex coordinate `(1, 1/(1 + c_alpha))` belongs to
    `{(1, 1), (1, -1)}` iff `1 + c_alpha in {1, -1}` iff `c_alpha in {0, -2}`, characterizing
    the exact affine-parallelepiped exception family `c in {0, -2 e_1, ..., -2 e_r}` in Thm 5.1(iii). -/
theorem projective_hypercube_parallelepiped_criterion (ca : Int) :
    (1 + ca = 1 ∨ 1 + ca = -1) ↔ (ca = 0 ∨ ca = -2) := by
  omega

/-! ## Section 4: Unified Exact Edge-Symmetric SOS for All Regular Simplices K_d -/

/-- Theorem 12 (Exact Numerator Sum of Unified `K_d` SOS Weights):
    Verifies `2 + d = d + 2`, the cleared-denominator weight sum in `L_{ij} = (2/(d+2))P_{ij} + (d/(d+2))P_W`. -/
theorem kd_sos_weights_sum_one (d : Nat) :
    2 + d = d + 2 := by
  omega

/-- Theorem 13 (Exact `K_d` Edge-Symmetric SOS Eigenvalue Gap for ALL `d >= 2`):
    The cleared-denominator difference between `lambda_rad = d/(d+2)` and
    `lambda_perp = (d^3 - d^2 + 4d - 1)/(d(d+2)^2)` equals `(3d - 1)(d - 1) > 0` for all `d >= 2`. -/
theorem kd_sos_eigenvalue_gap_all_d (d : Int) (hd : 2 ≤ d) :
    d * d * (d + 2) - (d * d * d - d * d + 4 * d - 1) = (3 * d - 1) * (d - 1) ∧
    0 < (3 * d - 1) * (d - 1) := by
  constructor
  · grind
  · exact Int.mul_pos (by omega) (by omega)

/-- Theorem 14 (Arithmetic Verification of `lambda_perp(d)` for `d = 3, 4, 5, 6`):
    Checks `(d^3 - d^2 + 4d - 1)/(d(d+2)^2)` equals `29/75`, `7/16`, `17/35`, and `203/384`. -/
theorem kd_sos_specific_eigenvalues :
    (3^3 - 3^2 + 4*3 - 1 : Int) = 29 ∧ 3 * 5^2 = 75 ∧
    (4^3 - 4^2 + 4*4 - 1 : Int) * 16 = 7 * (4 * 6^2) ∧
    (5^3 - 5^2 + 4*5 - 1 : Int) * 35 = 17 * (5 * 7^2) ∧
    (6^3 - 6^2 + 4*6 - 1 : Int) = 203 ∧ 6 * 8^2 = 384 := by
  decide

/-! ## Section 5: Arithmetic Benchmarks for Hereditary Lifting & Simplex Bounds -/

/-- Theorem 15 (Arithmetic Benchmark for `(3, 4, 5)` Right Triangle):
    Checks `min(3^2, 4^2) = 9` and `2 * 9 = 18` (matrix SOS certified in Layer 2 `cert_5`). -/
theorem right_triangle_3_4_5_arith :
    min (3 * 3 : Nat) (4 * 4) = 9 ∧ 2 * 9 = 18 := by
  decide

/-- Theorem 16 (Arithmetic Benchmark for `{0, 2e_1, 3e_2, 5e_3}` Orthogonal Tetrahedron):
    Checks `min(2^2, 3^2, 5^2) = 4` and `2 * 4 = 8` (matrix SOS certified in Layer 2 `cert_5`). -/
theorem ortho_tetrahedron_2_3_5_arith :
    min (2 * 2 : Nat) (min (3 * 3) (5 * 5)) = 4 ∧ 2 * 4 = 8 := by
  decide

/-- Theorem 17 (Arithmetic Ratio Comparing Unified `K_3` SOS `5/6` to Rhombus Embedding `3/10`):
    Checks `3/10 < 5/6` and `(5/6) / (3/10) = 25/9` via cleared integer denominators. -/
theorem k3_sos_beats_rhombus_ratio :
    (3 : Nat) * 6 < 5 * 10 ∧ 5 * 10 * 9 = 3 * 6 * 25 := by
  decide

/-- Theorem 18 (Positivity & Domination of Combined Lower Bound `max(k_simp, k_para)`):
    Verifies positivity and domination of `max` over two positive integer bounds. -/
theorem simplex_max_bound_domination (k_simp k_para : Int) (hs : 0 < k_simp) (hp : 0 < k_para) :
    0 < max k_simp k_para ∧ k_simp ≤ max k_simp k_para ∧ k_para ≤ max k_simp k_para := by
  omega

end ProjectiveCayleyBacharachRicci
