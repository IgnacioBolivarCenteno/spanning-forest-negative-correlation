import ThreeVertices.GluingStatements
import Mathlib.Analysis.Matrix.PosDef

/-! # Algebra for the path lemma: real 3x3 matrices only, no tables -/

open Finset Matrix Filter

namespace Three.PathAux

/-! ## Minors -/

theorem sym_of_pd {M : M3} (h : M.PosSemidef) : ∀ i j, M i j = M j i := by
  intro i j
  have := congrFun (congrFun h.isHermitian j) i
  simpa [Matrix.conjTranspose_apply] using this

theorem quad3 (M : M3) (hs : ∀ i j, M i j = M j i) (x : Fin 3 → ℝ) :
    star x ⬝ᵥ (M *ᵥ x) = M 0 0 * x 0 ^ 2 + M 1 1 * x 1 ^ 2 + M 2 2 * x 2 ^ 2 + 2 * M 0 1 * x 0 * x 1
      + 2 * M 0 2 * x 0 * x 2 + 2 * M 1 2 * x 1 * x 2 := by
  simp only [dotProduct, mulVec, Fin.sum_univ_three, Pi.star_apply, star_trivial]
  rw [hs 1 0, hs 2 0, hs 2 1]; ring

theorem psd_quad {M : M3} (h : M.PosSemidef) (x y z : ℝ) :
    0 ≤ M 0 0 * x ^ 2 + M 1 1 * y ^ 2 + M 2 2 * z ^ 2 + 2 * M 0 1 * x * y + 2 * M 0 2 * x * z + 2 * M 1 2 * y * z := by
  have := h.dotProduct_mulVec_nonneg ![x, y, z]
  rw [quad3 M (sym_of_pd h)] at this
  simpa using this

theorem det_sym (M : M3) (hs : ∀ i j, M i j = M j i) : M.det = M 0 0 * M 1 1 * M 2 2 + 2 * M 0 1 * M 0 2 * M 1 2
    - M 0 0 * M 1 2 ^ 2 - M 1 1 * M 0 2 ^ 2 - M 2 2 * M 0 1 ^ 2 := by
  rw [Matrix.det_fin_three, hs 1 0, hs 2 0, hs 2 1]; ring

theorem pd_of_minors {M : M3} (hs : ∀ i j, M i j = M j i) (h0 : 0 < M 0 0) (h1 : 0 < M 0 0 * M 1 1 - M 0 1 ^ 2)
    (h2 : 0 < M.det) : M.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_
  · ext i j; simp [Matrix.conjTranspose_apply, hs i j]
  · intro x hx
    rw [quad3 M hs]
    rw [det_sym M hs] at h2
    set p := M 0 0; set m := p * M 1 1 - M 0 1 ^ 2 with hm
    have key : p * m * (p * x 0 ^ 2 + M 1 1 * x 1 ^ 2 + M 2 2 * x 2 ^ 2 + 2 * M 0 1 * x 0 * x 1
        + 2 * M 0 2 * x 0 * x 2 + 2 * M 1 2 * x 1 * x 2) =
        m * (p * x 0 + M 0 1 * x 1 + M 0 2 * x 2) ^ 2 + (m * x 1 + (p * M 1 2 - M 0 1 * M 0 2) * x 2) ^ 2
          + p * (p * M 1 1 * M 2 2 + 2 * M 0 1 * M 0 2 * M 1 2
    - p * M 1 2 ^ 2 - M 1 1 * M 0 2 ^ 2 - M 2 2 * M 0 1 ^ 2) * x 2 ^ 2 := by rw [hm]; ring
    refine pos_of_mul_pos_right (a := p * m) ?_ (by positivity)
    rw [key]
    generalize p * M 1 1 * M 2 2 + 2 * M 0 1 * M 0 2 * M 1 2 - p * M 1 2 ^ 2 - M 1 1 * M 0 2 ^ 2 - M 2 2 * M 0 1 ^ 2 = D at h2
    generalize p * M 1 2 - M 0 1 * M 0 2 = n
    by_cases e2 : x 2 = 0
    · by_cases e1 : x 1 = 0
      · have e0 : x 0 ≠ 0 := by
          intro e0; apply hx; funext i; fin_cases i <;> simp [e0, e1, e2]
        rw [e1, e2]; simp only [mul_zero, add_zero]
        have : 0 < (p * x 0) ^ 2 := by positivity
        have := mul_pos h1 this
        simpa using this
      · rw [e2]; simp only [mul_zero, add_zero]
        have : 0 < (m * x 1) ^ 2 := by positivity
        have h3 := mul_nonneg h1.le (sq_nonneg (p * x 0 + M 0 1 * x 1))
        have : 0 < m * (p * x 0 + M 0 1 * x 1) ^ 2 + (m * x 1) ^ 2 := by linarith
        simpa using this
    · have : 0 < p * D * x 2 ^ 2 := by positivity
      have h3 := mul_nonneg h1.le (sq_nonneg (p * x 0 + M 0 1 * x 1 + M 0 2 * x 2))
      have h4 := sq_nonneg (m * x 1 + n * x 2)
      linarith

theorem pd_minor {M : M3} (h : M.PosDef) : 0 < M 0 0 * M 1 1 - M 0 1 ^ 2 := by
  have hq := h.dotProduct_mulVec_pos (x := ![-M 0 1, M 0 0, 0]) (by
    intro e; have := congrFun e 1; simp at this; exact (h.diag_pos (i := 0)).ne' this)
  rw [quad3 M (sym_of_pd h.posSemidef)] at hq
  simp only [Matrix.cons_val] at hq
  refine pos_of_mul_pos_right (a := M 0 0) ?_ (h.diag_pos (i := 0)).le
  linarith

/-- Hadamard. -/
theorem det_le_diag {M : M3} (h : M.PosDef) : M.det ≤ M 0 0 * M 1 1 * M 2 2 := by
  have h0 := h.diag_pos (i := 0)
  have h2 := h.diag_pos (i := 2)
  have h1 := pd_minor h
  rw [det_sym M (sym_of_pd h.posSemidef)]
  have : 0 ≤ M 0 0 * (M 0 0 * M 1 2 ^ 2 + M 1 1 * M 0 2 ^ 2 + M 2 2 * M 0 1 ^ 2 - 2 * M 0 1 * M 0 2 * M 1 2) := by
    have e : M 0 0 * (M 0 0 * M 1 2 ^ 2 + M 1 1 * M 0 2 ^ 2 + M 2 2 * M 0 1 ^ 2 - 2 * M 0 1 * M 0 2 * M 1 2) =
      (M 0 0 * M 1 2 - M 0 1 * M 0 2) ^ 2 + (M 0 0 * M 1 1 - M 0 1 ^ 2) * M 0 2 ^ 2 + M 0 0 * M 2 2 * M 0 1 ^ 2 := by ring
    rw [e]; positivity
  have := nonneg_of_mul_nonneg_right this h0
  linarith

/-! ## The key inequality -/

/-- `N = [[a, b], [b, d]]`, `U = [[N, N l], [.., f]]`, `M` positive semidefinite with `M 2 2 ≤ det N`. -/
theorem scalar_key (a b d l1 l2 m00 m01 m02 m11 m12 m22 t : ℝ) (ha : 0 < a) (hc : 0 < a * d - b ^ 2)
    (hM : ∀ x y z : ℝ, 0 ≤ m00 * x ^ 2 + m11 * y ^ 2 + m22 * z ^ 2 + 2 * m01 * x * y + 2 * m02 * x * z + 2 * m12 * y * z)
    (ht : t ^ 2 = m00 * m11 * m22 + 2 * m01 * m02 * m12 - m00 * m12 ^ 2 - m11 * m02 ^ 2 - m22 * m01 ^ 2)
    (hm : m22 ≤ a * d - b ^ 2) :
    2 * t ≤ a * (m00 + 2 * l1 * m02 + l1 ^ 2 * m22) + 2 * b * (m01 + l1 * m12 + l2 * m02 + l1 * l2 * m22)
      + d * (m11 + 2 * l2 * m12 + l2 ^ 2 * m22) := by
  have q0 := hM a b (a * l1 + b * l2)
  have q1 := hM 0 1 l2
  have q2 := hM (m12 + l2 * m22) (-(m02 + l1 * m22)) (l1 * (m12 + l2 * m22) - l2 * (m02 + l1 * m22))
  have h22 := hM 0 0 1
  set p := m00 + 2 * l1 * m02 + l1 ^ 2 * m22 with hp
  set q := m01 + l1 * m12 + l2 * m02 + l1 * l2 * m22 with hq
  set r := m11 + 2 * l2 * m12 + l2 ^ 2 * m22 with hr
  have q0' : 0 ≤ a ^ 2 * p + 2 * a * b * q + b ^ 2 * r := q0.trans_eq (by rw [hp, hq, hr]; ring)
  have q1' : 0 ≤ r := q1.trans_eq (by rw [hr]; ring)
  have h22' : 0 ≤ m22 := h22.trans_eq (by ring)
  have q2' : 0 ≤ m22 * (p * r - q ^ 2) - t ^ 2 := q2.trans_eq (by rw [ht, hp, hq, hr]; ring)
  have q2' := sub_nonneg.1 q2'
  clear q0 q1 q2 h22 ht hM
  clear_value p q r
  set c := a * d - b ^ 2 with hcd
  have hT : 0 ≤ a * p + 2 * b * q + d * r := by
    refine nonneg_of_mul_nonneg_right (a := a) ?_ ha
    have : a * (a * p + 2 * b * q + d * r) = a ^ 2 * p + 2 * a * b * q + b ^ 2 * r + c * r := by rw [hcd]; ring
    rw [this]; positivity
  have hsq : 4 * c * (p * r - q ^ 2) ≤ (a * p + 2 * b * q + d * r) ^ 2 := by
    have e : a ^ 2 * ((a * p + 2 * b * q + d * r) ^ 2 - 4 * c * (p * r - q ^ 2)) =
      (a ^ 2 * p + 2 * a * b * q + b ^ 2 * r - c * r) ^ 2 + 4 * c * (a * q + b * r) ^ 2 := by rw [hcd]; ring
    have : 0 ≤ a ^ 2 * ((a * p + 2 * b * q + d * r) ^ 2 - 4 * c * (p * r - q ^ 2)) := by rw [e]; positivity
    exact sub_nonneg.1 (nonneg_of_mul_nonneg_right this (by positivity : 0 < a ^ 2))
  clear q0' q1'
  generalize a * p + 2 * b * q + d * r = T at hT hsq ⊢
  have h4 : (2 * t) ^ 2 ≤ T ^ 2 := by
    rcases h22'.eq_or_lt with h | h
    · rw [← h] at q2'; nlinarith [sq_nonneg T]
    · have : 0 ≤ p * r - q ^ 2 := by
        refine nonneg_of_mul_nonneg_right (a := m22) ?_ h
        nlinarith [sq_nonneg t]
      nlinarith [mul_le_mul_of_nonneg_right hm this]
  exact le_trans (le_abs_self _) (abs_le_of_sq_le_sq h4 hT)

theorem cof22 (U : M3) : cof U 2 2 = U 0 0 * U 1 1 - U 0 1 * U 1 0 := by
  simp only [cof, Matrix.transpose_apply, Matrix.adjugate_fin_three]; simp

theorem psi_key {U S r : M3} {h ka : ℝ} (hU : U.PosDef) (hS : S.PosDef) (hd : S.det = ka ^ 2)
    (hc : (r * S * r.transpose) 2 2 ≤ cof U 2 2) :
    0 < cof U 2 2 ∧ cof U 2 2 * PsiF U S r h ka ≤ U.det * (cof U 2 2 - (r * S * r.transpose) 2 2) := by
  have hM : (r * S * r.transpose).PosSemidef := by
    have := hS.posSemidef.mul_mul_conjTranspose_same r
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at this
  have hdM : (r * S * r.transpose).det = (ka * r.det) ^ 2 := by
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hd]; ring
  unfold PsiF
  rw [mul_assoc 2 ka r.det]
  generalize r * S * r.transpose = M at *
  have hsU := sym_of_pd hU.posSemidef
  have hsM := sym_of_pd hM
  have c0 := pd_minor hU
  have ha := hU.diag_pos (i := 0)
  have ec : cof U 2 2 = U 0 0 * U 1 1 - U 0 1 ^ 2 := by rw [cof22, hsU 1 0]; ring
  rw [ec] at hc ⊢
  refine ⟨c0, ?_⟩
  rw [det_sym M hsM] at hdM
  have e1 : ip U M = U 0 0 * M 0 0 + U 1 1 * M 1 1 + U 2 2 * M 2 2 + 2 * U 0 1 * M 0 1 + 2 * U 0 2 * M 0 2 + 2 * U 1 2 * M 1 2 := by
    simp only [ip, Matrix.trace_fin_three, Matrix.mul_apply, Fin.sum_univ_three, Matrix.transpose_apply]
    rw [hsU 1 0, hsU 2 0, hsU 2 1, hsM 1 0, hsM 2 0, hsM 2 1]; ring
  rw [e1, det_sym U hsU]
  have hq := psd_quad hM
  have := scalar_key (U 0 0) (U 0 1) (U 1 1) ((U 1 1 * U 0 2 - U 0 1 * U 1 2) / (U 0 0 * U 1 1 - U 0 1 ^ 2))
    ((U 0 0 * U 1 2 - U 0 1 * U 0 2) / (U 0 0 * U 1 1 - U 0 1 ^ 2)) (M 0 0) (M 0 1) (M 0 2) (M 1 1) (M 1 2) (M 2 2)
    (ka * r.det) ha c0 hq hdM.symm hc
  generalize ka * r.det = t at *
  generalize U 0 0 = a at *
  generalize U 0 1 = b at *
  generalize U 1 1 = d at *
  generalize U 0 2 = u at *
  generalize U 1 2 = v at *
  generalize U 2 2 = f at *
  have h2 := mul_le_mul_of_nonneg_left this c0.le
  have e2 : (a * d - b ^ 2) * (a * (M 0 0 + 2 * ((d * u - b * v) / (a * d - b ^ 2)) * M 0 2 + ((d * u - b * v) / (a * d - b ^ 2)) ^ 2 * M 2 2) + 2 * b * (M 0 1 + ((d * u - b * v) / (a * d - b ^ 2)) * M 1 2 + ((a * v - b * u) / (a * d - b ^ 2)) * M 0 2 + ((d * u - b * v) / (a * d - b ^ 2)) * ((a * v - b * u) / (a * d - b ^ 2)) * M 2 2)
      + d * (M 1 1 + 2 * ((a * v - b * u) / (a * d - b ^ 2)) * M 1 2 + ((a * v - b * u) / (a * d - b ^ 2)) ^ 2 * M 2 2)) =
      (a * d - b ^ 2) * (a * M 0 0 + d * M 1 1 + f * M 2 2 + 2 * b * M 0 1 + 2 * u * M 0 2 + 2 * v * M 1 2)
       - (a * d * f + 2 * b * u * v - a * v ^ 2 - d * u ^ 2 - f * b ^ 2) * M 2 2 := by
    have := c0.ne'
    field_simp
    ring
  rw [e2] at h2
  nlinarith [mul_nonneg c0.le (sq_nonneg h)]

theorem psi_le_det {U S r : M3} {h ka : ℝ} (hU : U.PosDef) (hS : S.PosDef) (hd : S.det = ka ^ 2)
    (hc : (r * S * r.transpose) 2 2 ≤ cof U 2 2) : PsiF U S r h ka ≤ U.det := by
  have hM : (r * S * r.transpose).PosSemidef := by
    have := hS.posSemidef.mul_mul_conjTranspose_same r
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at this
  have h0 := hM.diag_nonneg (i := 2)
  obtain ⟨h1, h2⟩ := psi_key (h := h) hU hS hd hc
  have h3 := mul_nonneg hU.det_pos.le h0
  refine le_of_mul_le_mul_left (a := cof U 2 2) ?_ h1
  linarith

/-! ## Large shifts -/

theorem cubic_ev (a b c : ℝ) : ∀ᶠ z : ℝ in atTop, 0 < z ^ 3 + a * z ^ 2 + b * z + c := by
  filter_upwards [eventually_ge_atTop (1 + |a| + |b| + |c|)] with z hz
  have ha := neg_abs_le a; have hb := neg_abs_le b; have hc := neg_abs_le c
  have ha' := abs_nonneg a; have hb' := abs_nonneg b; have hc' := abs_nonneg c
  have h1 : 1 ≤ z := by linarith
  have h2 : 1 ≤ z ^ 2 := by nlinarith
  have h3 : z ≤ z ^ 2 := by nlinarith
  have e1 : z ^ 2 * (1 + |a| + |b| + |c|) ≤ z ^ 2 * z := mul_le_mul_of_nonneg_left hz (by positivity)
  have e2 : -|a| * z ^ 2 ≤ a * z ^ 2 := mul_le_mul_of_nonneg_right ha (by positivity)
  have e3 : -|b| * z ≤ b * z := mul_le_mul_of_nonneg_right hb (by positivity)
  have e4 : |b| * z ≤ |b| * z ^ 2 := mul_le_mul_of_nonneg_left h3 hb'
  have e5 : |c| * 1 ≤ |c| * z ^ 2 := mul_le_mul_of_nonneg_left h2 hc'
  nlinarith

theorem quad_ev (a b : ℝ) : ∀ᶠ z : ℝ in atTop, 0 < z ^ 2 + a * z + b := by
  filter_upwards [cubic_ev a b 0, eventually_gt_atTop 0] with z hz h0
  refine pos_of_mul_pos_right (a := z) ?_ h0.le
  linarith

theorem lin_ev (a : ℝ) : ∀ᶠ z : ℝ in atTop, 0 < z + a := by
  filter_upwards [eventually_gt_atTop (-a)] with z hz; linarith

theorem sh_apply (U : M3) (z : ℝ) (i j : Fin 3) : (U + z • (1 : M3)) i j = U i j + z * (if i = j then 1 else 0) := by
  simp [Matrix.one_apply]

theorem pd_ev (U : M3) (hs : ∀ i j, U i j = U j i) (m : ℝ) :
    ∀ᶠ z : ℝ in atTop, (U + z • (1 : M3)).PosDef ∧ m < cof (U + z • (1 : M3)) 2 2 := by
  filter_upwards [lin_ev (U 0 0), quad_ev (U 0 0 + U 1 1) (U 0 0 * U 1 1 - U 0 1 ^ 2),
    quad_ev (U 0 0 + U 1 1) (U 0 0 * U 1 1 - U 0 1 ^ 2 - m),
    cubic_ev (U 0 0 + U 1 1 + U 2 2) (U 0 0 * U 1 1 + U 0 0 * U 2 2 + U 1 1 * U 2 2 - U 0 1 ^ 2 - U 0 2 ^ 2 - U 1 2 ^ 2)
      U.det] with z h1 h2 h3 h4
  have hs' : ∀ i j, (U + z • (1 : M3)) i j = (U + z • (1 : M3)) j i := by
    intro i j; rw [sh_apply, sh_apply, hs i j]; simp only [eq_comm]
  refine ⟨pd_of_minors hs' ?_ ?_ ?_, ?_⟩
  · rw [sh_apply]; simp; linarith
  · simp only [sh_apply]; simp; nlinarith
  · rw [det_sym _ hs']; rw [det_sym U hs] at h4; simp only [sh_apply]; simp; nlinarith
  · rw [cof22]; simp only [sh_apply]; simp; rw [hs 1 0]; nlinarith

theorem psi_ev (U S r : M3) (h ka : ℝ) : ∀ᶠ z : ℝ in atTop, 0 < PsiF (U + z • (1 : M3)) S r h ka := by
  filter_upwards [cubic_ev (U 0 0 + U 1 1 + U 2 2) (U 0 0 * U 1 1 + U 0 0 * U 2 2 + U 1 1 * U 2 2 - U 0 1 * U 1 0 - U 0 2 * U 2 0
     - U 1 2 * U 2 1 - (r * S * r.transpose).trace) (PsiF U S r h ka)] with z hz
  convert hz using 1
  unfold PsiF
  generalize r * S * r.transpose = M
  have : ip (U + z • (1 : M3)) M = ip U M + z * M.trace := by
    simp only [ip, Matrix.transpose_add, Matrix.add_mul, Matrix.trace_add]
    simp
  rw [this, Matrix.det_fin_three, Matrix.det_fin_three U]
  simp only [sh_apply]; simp; ring

/-- One diagonal entry of `U` is shifted. -/
theorem psi_shift (U S r : M3) (h ka s : ℝ) :
    PsiF (U + Matrix.diagonal ![0, 0, s]) S r h ka = PsiF U S r h ka + s * (cof U 2 2 - (r * S * r.transpose) 2 2) := by
  unfold PsiF
  generalize r * S * r.transpose = M
  have : ip (U + Matrix.diagonal ![0, 0, s]) M = ip U M + s * M 2 2 := by
    simp only [ip, Matrix.transpose_add, Matrix.add_mul, Matrix.trace_add]
    simp [Matrix.trace_fin_three]
  rw [this, Matrix.det_fin_three, Matrix.det_fin_three U, cof22]
  simp [Matrix.diagonal]; ring

/-! ## Principal minors from shifts -/

theorem pd_of_shifts {B : M3} (hs : ∀ i j, B i j = B j i)
    (h : ∀ x : Fin 3 → ℝ, (∀ i, 0 ≤ x i) → 0 ≤ (B + Matrix.diagonal x).det) {v : Fin 3 → ℝ} (hv : ∀ i, 0 < v i) :
    (B + Matrix.diagonal v).PosDef := by
  have hs' : ∀ i j, (B + Matrix.diagonal v) i j = (B + Matrix.diagonal v) j i := by
    intro i j; simp only [Matrix.add_apply, hs i j]
    by_cases e : i = j
    · rw [e]
    · simp [e, Ne.symm e]
  have f : ∀ x y z : ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ z → 0 ≤ (B 0 0 + x) * (B 1 1 + y) * (B 2 2 + z) + 2 * B 0 1 * B 0 2 * B 1 2
    - (B 0 0 + x) * B 1 2 ^ 2 - (B 1 1 + y) * B 0 2 ^ 2 - (B 2 2 + z) * B 0 1 ^ 2 := by
    intro x y z hx hy hz
    have := h ![x, y, z] (by intro i; fin_cases i <;> simpa)
    rw [Matrix.det_fin_three] at this
    simp [Matrix.diagonal] at this
    rw [hs 1 0, hs 2 0, hs 2 1] at this
    linarith
  have f2 : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ (B 0 0 + x) * (B 1 1 + y) - B 0 1 ^ 2 := fun x y hx hy =>
    (KGW.PS.aff_nonneg (a := (B 0 0 + x) * (B 1 1 + y) * B 2 2 + 2 * B 0 1 * B 0 2 * B 1 2
    - (B 0 0 + x) * B 1 2 ^ 2 - (B 1 1 + y) * B 0 2 ^ 2 - B 2 2 * B 0 1 ^ 2) fun t ht => by linarith [f x y t hx hy ht]).2
  have f1 : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ (B 0 0 + x) * (B 2 2 + y) - B 0 2 ^ 2 := fun x y hx hy =>
    (KGW.PS.aff_nonneg (a := (B 0 0 + x) * B 1 1 * (B 2 2 + y) + 2 * B 0 1 * B 0 2 * B 1 2
    - (B 0 0 + x) * B 1 2 ^ 2 - B 1 1 * B 0 2 ^ 2 - (B 2 2 + y) * B 0 1 ^ 2) fun t ht => by linarith [f x t y hx ht hy]).2
  have f0 : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ (B 1 1 + x) * (B 2 2 + y) - B 1 2 ^ 2 := fun x y hx hy =>
    (KGW.PS.aff_nonneg (a := B 0 0 * (B 1 1 + x) * (B 2 2 + y) + 2 * B 0 1 * B 0 2 * B 1 2
    - B 0 0 * B 1 2 ^ 2 - (B 1 1 + x) * B 0 2 ^ 2 - (B 2 2 + y) * B 0 1 ^ 2) fun t ht => by linarith [f t x y ht hx hy]).2
  have b0 : 0 ≤ B 0 0 := (KGW.PS.aff_nonneg (a := B 0 0 * B 1 1 - B 0 1 ^ 2) fun t ht => by linarith [f2 0 t le_rfl ht]).2
  have b1 : 0 ≤ B 1 1 := (KGW.PS.aff_nonneg (a := B 0 0 * B 1 1 - B 0 1 ^ 2) fun t ht => by linarith [f2 t 0 ht le_rfl]).2
  have b2 : 0 ≤ B 2 2 := (KGW.PS.aff_nonneg (a := B 0 0 * B 2 2 - B 0 2 ^ 2) fun t ht => by linarith [f1 t 0 ht le_rfl]).2
  have m0 := f0 0 0 le_rfl le_rfl
  have m1 := f1 0 0 le_rfl le_rfl
  have m2 := f2 0 0 le_rfl le_rfl
  have m3 := f 0 0 0 le_rfl le_rfl le_rfl
  have v0 := hv 0; have v1 := hv 1; have v2 := hv 2
  simp only [add_zero] at m0 m1 m2 m3
  refine pd_of_minors hs' ?_ ?_ ?_
  · simp [Matrix.diagonal]; linarith
  · simp [Matrix.diagonal]
    have : (B 0 0 + v 0) * (B 1 1 + v 1) - B 0 1 ^ 2 = (B 0 0 * B 1 1 - B 0 1 ^ 2) + v 0 * B 1 1 + v 1 * B 0 0 + v 0 * v 1 := by ring
    have h3 : 0 < (B 0 0 + v 0) * (B 1 1 + v 1) - B 0 1 ^ 2 := by rw [this]; positivity
    linarith
  · rw [det_sym _ hs']
    simp [Matrix.diagonal]
    have : (B 0 0 + v 0) * (B 1 1 + v 1) * (B 2 2 + v 2) + 2 * B 0 1 * B 0 2 * B 1 2 - (B 0 0 + v 0) * B 1 2 ^ 2
        - (B 1 1 + v 1) * B 0 2 ^ 2 - (B 2 2 + v 2) * B 0 1 ^ 2 =
      (B 0 0 * B 1 1 * B 2 2 + 2 * B 0 1 * B 0 2 * B 1 2 - B 0 0 * B 1 2 ^ 2 - B 1 1 * B 0 2 ^ 2 - B 2 2 * B 0 1 ^ 2)
      + v 0 * (B 1 1 * B 2 2 - B 1 2 ^ 2) + v 1 * (B 0 0 * B 2 2 - B 0 2 ^ 2) + v 2 * (B 0 0 * B 1 1 - B 0 1 ^ 2)
      + v 0 * v 1 * B 2 2 + v 0 * v 2 * B 1 1 + v 1 * v 2 * B 0 0 + v 0 * v 1 * v 2 := by ring
    have h3 : 0 < v 0 * v 1 * v 2 := by positivity
    have h4 := mul_nonneg v0.le m0
    have h5 := mul_nonneg v1.le m1
    have h6 := mul_nonneg v2.le m2
    have h7 := mul_nonneg (mul_pos v0 v1).le b2
    have h8 := mul_nonneg (mul_pos v0 v2).le b1
    have h9 := mul_nonneg (mul_pos v1 v2).le b0
    linarith

end Three.PathAux
