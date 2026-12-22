import Criterion.Determinant

/-!
# The determinant and the principal minors of `D(T)` for a table

* `det_DT`: if `Z ≠ 0`, `p_i > 0` and `q^2 < m`, then `det D(T) = g Phi(T) / (4 Z^5)`.
* `minor_DT_23`, `minor_DT_13`, `minor_DT_12`: the `2 x 2` principal minors of `D(T)`, as rational functions of the table.
* `coeff64_zero`: the coefficient of the empty monomial is `Phi`.
* `allSigns_det_nonneg`, `posSemidef_phi_nonneg`: the two easy consequences for the determinant.

The equivalence between the 64 signs and positivity is proved in `Criterion.MatrixCriterion`, for the matrix after division
by the pair marginals.
-/

namespace KGW

open Complex
open scoped ComplexOrder

/-- `sqrt (a * b / c) = sqrt a * sqrt b / sqrt c` for `a, b ≥ 0`. -/
lemma sqrt_mul_div (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a * b / c) = Real.sqrt a * Real.sqrt b / Real.sqrt c := by
  rw [Real.sqrt_div (mul_nonneg ha hb), Real.sqrt_mul ha]

/-- If `q^2 < m`, then `g^2 + h^2 = 1`. -/
lemma gT_sq_add (T : Table ℝ) (hp1 : 0 < np1 T) (hp2 : 0 < np2 T) (hp3 : 0 < np3 T)
    (hq : nq T ^ 2 < nm T) : gT T ^ 2 + hT T ^ 2 = 1 := by
  have hm : 0 < nm T := by unfold nm; positivity
  have hh : hT T ^ 2 < 1 := by
    rw [hT, div_pow, Real.sq_sqrt hm.le, div_lt_one hm]; exact hq
  rw [gT, Real.sq_sqrt (by linarith)]; ring

lemma gT_pos (T : Table ℝ) (hp1 : 0 < np1 T) (hp2 : 0 < np2 T) (hp3 : 0 < np3 T)
    (hq : nq T ^ 2 < nm T) : 0 < gT T := by
  have hm : 0 < nm T := by unfold nm; positivity
  have hh : hT T ^ 2 < 1 := by
    rw [hT, div_pow, Real.sq_sqrt hm.le, div_lt_one hm]; exact hq
  exact Real.sqrt_pos.mpr (by linarith)

/-- **det D = g Omega / 4** for a real table: `det D(T) = g Phi(T) / (4 Z^5)`. -/
theorem det_DT (T : Table ℝ) (hZ : Zt T ≠ 0) (hp1 : 0 < np1 T) (hp2 : 0 < np2 T)
    (hp3 : 0 < np3 T) (hq : nq T ^ 2 < nm T) :
    (DT T).det = ((gT T * phi T / (4 * Zt T ^ 5) : ℝ) : ℂ) := by
  rw [DT, det_Dmat _ _ _ _ _ (gT_sq_add T hp1 hp2 hp3 hq)]
  congr 1
  rw [phi_eq_omegaRat T hZ]
  have hB : BT T = ![nH1 T * (Real.sqrt (np2 T) * Real.sqrt (np3 T) / Real.sqrt (np1 T)),
      nH2 T * (Real.sqrt (np3 T) * Real.sqrt (np1 T) / Real.sqrt (np2 T)),
      nH3 T * (Real.sqrt (np1 T) * Real.sqrt (np2 T) / Real.sqrt (np3 T))] := by
    simp only [BT, sqrt_mul_div _ _ _ hp1.le hp2.le, sqrt_mul_div _ _ _ hp2.le hp3.le,
      sqrt_mul_div _ _ _ hp3.le hp1.le]
  have hh : hT T = nq T / (Real.sqrt (np1 T) * Real.sqrt (np2 T) * Real.sqrt (np3 T)) := by
    rw [hT, nm, Real.sqrt_mul (by positivity), Real.sqrt_mul hp1.le]
  have hu : uT T = ![np1 T * nx1 T, np2 T * nx2 T, np3 T * nx3 T] := rfl
  have hC : CT T = ![nC1 T, nC2 T, nC3 T] := rfl
  have key := omegaForm_eq_omegaRat (Real.sqrt (np1 T)) (Real.sqrt (np2 T)) (Real.sqrt (np3 T))
    (nq T) (nx1 T) (nx2 T) (nx3 T) (nH1 T) (nH2 T) (nH3 T) (nC1 T) (nC2 T) (nC3 T)
    (Real.sqrt_pos.mpr hp1).ne' (Real.sqrt_pos.mpr hp2).ne' (Real.sqrt_pos.mpr hp3).ne'
  rw [Real.sq_sqrt hp1.le, Real.sq_sqrt hp2.le, Real.sq_sqrt hp3.le] at key
  rw [hu, hB, hh, hC]
  have hZ5 : Zt T ^ 5 ≠ 0 := pow_ne_zero _ hZ
  rw [← key]
  field_simp

/-- The minor on labels `2, 3` is `(1 - q^2/m) u_2 u_3 - (C_1^2 + 2 q C_1 v_1 + m v_1^2)`. -/
theorem minor_DT_23 (T : Table ℝ) (hp1 : 0 < np1 T) (hp2 : 0 < np2 T)
    (hp3 : 0 < np3 T) (hq : nq T ^ 2 < nm T) :
    DT T 1 1 * DT T 2 2 - DT T 1 2 * DT T 2 1
      = ((minorRat (nm T) (nq T) (nu2 T) (nu3 T) (nC1 T) (nH1 T / np1 T) : ℝ) : ℂ) := by
  rw [DT, minor_Dmat_12 _ _ _ _ _ (gT_sq_add T hp1 hp2 hp3 hq)]
  congr 1
  have hm : 0 < nm T := by unfold nm; positivity
  have e1 : hT T ^ 2 = nq T ^ 2 / nm T := by rw [hT, div_pow, Real.sq_sqrt hm.le]
  have e2 : hT T * BT T 0 = nq T * (nH1 T / np1 T) := by
    simp only [hT, BT, Matrix.cons_val_zero]
    rw [sqrt_mul_div _ _ _ hp2.le hp3.le, nm, Real.sqrt_mul (by positivity),
      Real.sqrt_mul hp1.le]
    have := (Real.sqrt_pos.mpr hp1).ne'
    have := (Real.sqrt_pos.mpr hp2).ne'
    have := (Real.sqrt_pos.mpr hp3).ne'
    field_simp
    rw [Real.sq_sqrt hp1.le]
    ring
  have e3 : BT T 0 ^ 2 = nm T * (nH1 T / np1 T) ^ 2 := by
    simp only [BT, Matrix.cons_val_zero]
    rw [mul_pow, Real.sq_sqrt (by positivity), nm]
    field_simp
  simp only [minorRat, uT, CT, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_zero,
    Matrix.head_cons, Matrix.tail_cons]
  rw [e1]
  linear_combination (-2 * nC1 T) * e2 - e3

/-- The minor on labels `1, 3` is the rational test with index 2. -/
theorem minor_DT_13 (T : Table ℝ) (hp1 : 0 < np1 T) (hp2 : 0 < np2 T)
    (hp3 : 0 < np3 T) (hq : nq T ^ 2 < nm T) :
    DT T 0 0 * DT T 2 2 - DT T 0 2 * DT T 2 0
      = ((minorRat (nm T) (nq T) (nu1 T) (nu3 T) (nC2 T) (nH2 T / np2 T) : ℝ) : ℂ) := by
  rw [DT, minor_Dmat_02 _ _ _ _ _ (gT_sq_add T hp1 hp2 hp3 hq)]
  congr 1
  have hm : 0 < nm T := by unfold nm; positivity
  have e1 : hT T ^ 2 = nq T ^ 2 / nm T := by rw [hT, div_pow, Real.sq_sqrt hm.le]
  have e2 : hT T * BT T 1 = nq T * (nH2 T / np2 T) := by
    simp only [hT, BT, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    rw [sqrt_mul_div _ _ _ hp3.le hp1.le, nm, Real.sqrt_mul (by positivity),
      Real.sqrt_mul hp1.le]
    have := (Real.sqrt_pos.mpr hp1).ne'
    have := (Real.sqrt_pos.mpr hp2).ne'
    have := (Real.sqrt_pos.mpr hp3).ne'
    field_simp
    rw [Real.sq_sqrt hp2.le]
    ring
  have e3 : BT T 1 ^ 2 = nm T * (nH2 T / np2 T) ^ 2 := by
    simp only [BT, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    rw [mul_pow, Real.sq_sqrt (by positivity), nm]
    field_simp
  simp only [minorRat, uT, CT, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_zero,
    Matrix.head_cons, Matrix.tail_cons]
  rw [e1]
  linear_combination (-2 * nC2 T) * e2 - e3

/-- The minor on labels `1, 2` is the rational test with index 3. -/
theorem minor_DT_12 (T : Table ℝ) (hp1 : 0 < np1 T) (hp2 : 0 < np2 T)
    (hp3 : 0 < np3 T) (hq : nq T ^ 2 < nm T) :
    DT T 0 0 * DT T 1 1 - DT T 0 1 * DT T 1 0
      = ((minorRat (nm T) (nq T) (nu1 T) (nu2 T) (nC3 T) (nH3 T / np3 T) : ℝ) : ℂ) := by
  rw [DT, minor_Dmat_01 _ _ _ _ _ (gT_sq_add T hp1 hp2 hp3 hq)]
  congr 1
  have hm : 0 < nm T := by unfold nm; positivity
  have e1 : hT T ^ 2 = nq T ^ 2 / nm T := by rw [hT, div_pow, Real.sq_sqrt hm.le]
  have e2 : hT T * BT T 2 = nq T * (nH3 T / np3 T) := by
    simp only [hT, BT, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    rw [sqrt_mul_div _ _ _ hp1.le hp2.le, nm, Real.sqrt_mul (by positivity),
      Real.sqrt_mul hp1.le]
    have := (Real.sqrt_pos.mpr hp1).ne'
    have := (Real.sqrt_pos.mpr hp2).ne'
    have := (Real.sqrt_pos.mpr hp3).ne'
    field_simp
    rw [Real.sq_sqrt hp3.le]
    ring
  have e3 : BT T 2 ^ 2 = nm T * (nH3 T / np3 T) ^ 2 := by
    simp only [BT, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    rw [mul_pow, Real.sq_sqrt (by positivity), nm]
    field_simp
  simp only [minorRat, uT, CT, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_zero,
    Matrix.head_cons, Matrix.tail_cons]
  rw [e1]
  linear_combination (-2 * nC3 T) * e2 - e3

/-- Coefficient 0 of the 64 (empty edge mask) is `Phi(T)`. -/
theorem addw_maskW_zero {K : Type*} [Field K] [DecidableEq K] (T : Table K) :
    addw T (maskW 0) = T := by
  funext k
  simp [addw, addwV, maskW, List.range_succ]

theorem coeff64_zero {K : Type*} [Field K] [DecidableEq K] (T : Table K) :
    coeff64 T 0 = phi T := by
  unfold coeff64
  rw [Finset.sum_eq_single 0]
  · simp [pop6, addw_maskW_zero]
  · intro s _ hs
    simp [Nat.and_zero, Ne.symm hs]
  · simp

/-- All 64 signs give `Phi ≥ 0`. -/
theorem allSigns_phi_nonneg {K : Type*} [Field K] [DecidableEq K] [LinearOrder K] (T : Table K)
    (h : AllSigns T) : 0 ≤ phi T := by
  rw [← coeff64_zero]; exact h 0 (by norm_num)

/-- If all 64 coefficients are nonnegative, then `det D(T)` is real and nonnegative. -/
theorem allSigns_det_nonneg (T : Table ℝ) (hZ : 0 < Zt T) (hp1 : 0 < np1 T) (hp2 : 0 < np2 T)
    (hp3 : 0 < np3 T) (hq : nq T ^ 2 < nm T) (h : AllSigns T) :
    ∃ r : ℝ, 0 ≤ r ∧ (DT T).det = (r : ℂ) := by
  refine ⟨_, ?_, det_DT T hZ.ne' hp1 hp2 hp3 hq⟩
  have := allSigns_phi_nonneg T h
  have := gT_pos T hp1 hp2 hp3 hq
  positivity

/-- If `D(T)` is positive semidefinite, then `Phi(T) ≥ 0`, i.e. the
first of the 64 coefficients is nonnegative. -/
theorem posSemidef_phi_nonneg (T : Table ℝ) (hZ : 0 < Zt T) (hp1 : 0 < np1 T) (hp2 : 0 < np2 T)
    (hp3 : 0 < np3 T) (hq : nq T ^ 2 < nm T) (hD : (DT T).PosSemidef) : 0 ≤ phi T := by
  have h0 := hD.det_nonneg
  rw [det_DT T hZ.ne' hp1 hp2 hp3 hq] at h0
  have h1 : 0 ≤ gT T * phi T / (4 * Zt T ^ 5) := by exact_mod_cast h0
  have hg := gT_pos T hp1 hp2 hp3 hq
  have h4 : 0 < 4 * Zt T ^ 5 := by positivity
  have h2 : 0 ≤ gT T * phi T := by
    have := mul_nonneg h1 h4.le
    rwa [div_mul_cancel₀ _ h4.ne'] at this
  exact nonneg_of_mul_nonneg_right (by linarith) hg

/-- The matrix criterion in terms of `D(T)`, as a proposition: for a nonnegative table with positive discrete entry,
`p_i > 0` and `q^2 < m`, all 64 coefficients are `≥ 0` iff `D(T)` is positive semidefinite.
It is neither proved nor used in this form; `criterion_lt` in `Criterion.MatrixCriterion` is the version that is used. -/
def OpenCriterion : Prop :=
  ∀ T : Table ℝ, (∀ i, 0 ≤ T i) → 0 < T 14 → 0 < np1 T → 0 < np2 T → 0 < np3 T →
    nq T ^ 2 < nm T → (AllSigns T ↔ (DT T).PosSemidef)

end KGW
