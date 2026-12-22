import ThreeVertices.CubeStatements
import ThreeVertices.GluingStatements
import ThreeVertices.TableProduct

/-!
# Facts on the bilinear forms, Cholesky factors, Gram determinants, and the frame

This file proves `gram_st` (step 10 of `README.md`) and `gframe_st` (step 7).
-/

open KGW KGW.PS ForestCorrelations Finset Matrix
open scoped Classical

namespace Three
namespace TwoVectorAux

theorem sym_of {M : M3} (h : M.PosDef) : M.transpose = M := by
  have := h.isHermitian
  rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at this

theorem sym_ij {M : M3} (h : M.transpose = M) : M 1 0 = M 0 1 ∧ M 2 0 = M 0 2 ∧ M 2 1 = M 1 2 :=
  ⟨congrFun (congrFun h 0) 1, congrFun (congrFun h 0) 2, congrFun (congrFun h 1) 2⟩

theorem quad (M : M3) (x y : V3) : x ⬝ᵥ (M *ᵥ y) =
    x 0 * (M 0 0 * y 0 + M 0 1 * y 1 + M 0 2 * y 2) + x 1 * (M 1 0 * y 0 + M 1 1 * y 1 + M 1 2 * y 2)
      + x 2 * (M 2 0 * y 0 + M 2 1 * y 1 + M 2 2 * y 2) := by
  simp [dotProduct, mulVec, Fin.sum_univ_three]

theorem pd_nonneg {M : M3} (h : M.PosDef) (x : V3) : 0 ≤ x ⬝ᵥ (M *ᵥ x) := by
  have := h.posSemidef.dotProduct_mulVec_nonneg x
  simpa using this

theorem pd_pos {M : M3} (h : M.PosDef) {x : V3} (hx : x ≠ 0) : 0 < x ⬝ᵥ (M *ᵥ x) := by
  have := h.dotProduct_mulVec_pos hx
  simpa using this

/-! ## Cholesky factors -/

theorem chol0 (U : M3) (hs : U.transpose = U) (h0 : 0 < U 0 0) (h1 : 0 < U 0 0 * U 1 1 - U 0 1 ^ 2) :
    ∃ a b c d e δ : ℝ, 0 < a ∧ 0 < d ∧ U = !![a^2, a*b, a*c; a*b, b^2+d^2, b*c+d*e; a*c, b*c+d*e, c^2+e^2+δ] := by
  obtain ⟨s1, s2, s3⟩ := sym_ij hs
  have ha : 0 < √(U 0 0) := Real.sqrt_pos.2 h0
  have ha2 : √(U 0 0) ^ 2 = U 0 0 := Real.sq_sqrt h0.le
  generalize √(U 0 0) = a at ha ha2
  have hb : a * (U 0 1 / a) = U 0 1 := mul_div_cancel₀ _ ha.ne'
  generalize U 0 1 / a = b at hb
  have hc : a * (U 0 2 / a) = U 0 2 := mul_div_cancel₀ _ ha.ne'
  generalize U 0 2 / a = c at hc
  have hd0 : 0 < U 1 1 - b ^ 2 := by
    have : 0 < a ^ 2 * (U 1 1 - b ^ 2) := by
      have e : a ^ 2 * (U 1 1 - b ^ 2) = U 0 0 * U 1 1 - U 0 1 ^ 2 := by rw [← hb, ← ha2]; ring
      rw [e]; exact h1
    exact pos_of_mul_pos_right this (by positivity)
  have hd : 0 < √(U 1 1 - b ^ 2) := Real.sqrt_pos.2 hd0
  have hd2 : √(U 1 1 - b ^ 2) ^ 2 = U 1 1 - b ^ 2 := Real.sq_sqrt hd0.le
  generalize √(U 1 1 - b ^ 2) = d at hd hd2
  have he : d * ((U 1 2 - b * c) / d) = U 1 2 - b * c := mul_div_cancel₀ _ hd.ne'
  generalize (U 1 2 - b * c) / d = e at he
  refine ⟨a, b, c, d, e, U 2 2 - c ^ 2 - e ^ 2, ha, hd, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [s1, s2, s3] <;> linarith

theorem pd_minors {U : M3} (h : U.PosDef) : 0 < U 0 0 ∧ 0 < U 0 0 * U 1 1 - U 0 1 ^ 2 := by
  have h0 : 0 < U 0 0 := h.diag_pos
  obtain ⟨s1, s2, s3⟩ := sym_ij (sym_of h)
  refine ⟨h0, ?_⟩
  have hx : (![-U 0 1, U 0 0, 0] : V3) ≠ 0 := by
    intro e; have := congrFun e 1; simp at this; exact h0.ne' this
  have := pd_pos h hx
  rw [quad] at this
  simp only [Matrix.cons_val, s1] at this
  have e : 0 < U 0 0 * (U 0 0 * U 1 1 - U 0 1 ^ 2) := by linarith
  exact pos_of_mul_pos_right e h0.le

theorem cholL {U : M3} (h : U.PosDef) : ∃ L : M3, 0 < L 0 0 ∧ 0 < L 1 1 ∧ 0 < L 2 2 ∧ L 0 1 = 0 ∧ L 0 2 = 0 ∧
    L 1 2 = 0 ∧ U = L * L.transpose := by
  obtain ⟨h0, h1⟩ := pd_minors h
  obtain ⟨a, b, c, d, e, δ, ha, hd, hU⟩ := chol0 U (sym_of h) h0 h1
  have hdet := h.det_pos
  have hδ : 0 < δ := by
    have e : U.det = (a * d) ^ 2 * δ := by
      rw [hU, Matrix.det_fin_three]; simp only [Matrix.of_apply, Matrix.cons_val]; ring
    rw [e] at hdet
    exact pos_of_mul_pos_right hdet (by positivity)
  refine ⟨!![a, 0, 0; b, d, 0; c, e, √δ], by simpa using ha, by simpa using hd, by simpa using hδ, by simp, by simp,
    by simp, ?_⟩
  have hs : √δ * √δ = δ := Real.mul_self_sqrt hδ.le
  rw [hU]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three, hs] <;> ring

theorem posDef_of_minors {U : M3} (hs : U.transpose = U) (h0 : 0 < U 0 0) (h1 : 0 < U 0 0 * U 1 1 - U 0 1 ^ 2)
    (h2 : 0 < U.det) : U.PosDef := by
  obtain ⟨a, b, c, d, e, δ, ha, hd, hU⟩ := chol0 U hs h0 h1
  have hδ : 0 < δ := by
    have e : U.det = (a * d) ^ 2 * δ := by
      rw [hU, Matrix.det_fin_three]; simp only [Matrix.of_apply, Matrix.cons_val]; ring
    rw [e] at h2
    exact pos_of_mul_pos_right h2 (by positivity)
  have hq := Real.sqrt_pos.2 hδ
  have hs : √δ * √δ = δ := Real.mul_self_sqrt hδ.le
  have e1 : U = !![a, 0, 0; b, d, 0; c, e, √δ] * (!![a, 0, 0; b, d, 0; c, e, √δ] : M3).conjTranspose := by
    rw [hU, Matrix.conjTranspose_eq_transpose_of_trivial]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three, hs] <;> ring
  rw [e1]
  refine Matrix.PosDef.mul_conjTranspose_self _ ?_
  refine Matrix.vecMul_injective_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det _).2 ?_)
  refine (ne_of_gt ?_).isUnit
  rw [Matrix.det_fin_three]; simp only [Matrix.of_apply, Matrix.cons_val]
  have := mul_pos (mul_pos ha hd) hq
  linarith

/-! ## Algebra of the forms -/

section Forms
variable {U S r : M3} {h ka : ℝ}

theorem qf_add_l (a b c : W6) : qf U S (a + b) c = qf U S a c + qf U S b c := by
  simp only [qf, Prod.fst_add, Prod.snd_add, add_dotProduct]; ring
theorem qf_smul_l (t : ℝ) (a c : W6) : qf U S (t • a) c = t * qf U S a c := by
  simp only [qf, Prod.smul_fst, Prod.smul_snd, smul_dotProduct, smul_eq_mul]; ring
theorem qf_add_r (a b c : W6) : qf U S c (a + b) = qf U S c a + qf U S c b := by
  simp only [qf, Prod.fst_add, Prod.snd_add, dotProduct_add, mulVec_add]; ring
theorem qf_smul_r (t : ℝ) (a c : W6) : qf U S c (t • a) = t * qf U S c a := by
  simp only [qf, Prod.smul_fst, Prod.smul_snd, dotProduct_smul, mulVec_smul, smul_eq_mul]; ring
theorem qf_comm (hU : U.transpose = U) (hS : S.transpose = S) (a b : W6) : qf U S a b = qf U S b a := by
  have key : ∀ M : M3, M.transpose = M → ∀ x y : V3, x ⬝ᵥ (M *ᵥ y) = y ⬝ᵥ (M *ᵥ x) := by
    intro M hM x y
    obtain ⟨s1, s2, s3⟩ := sym_ij hM
    rw [quad, quad, s1, s2, s3]; ring
  simp only [qf]; rw [key U hU, key S hS]

theorem det3_cyc (a b c : V3) : det3 a b c = det3 b c a := by
  simp [det3, cross_apply, dotProduct, Fin.sum_univ_three]; ring
theorem det3_swap (a b c : V3) : det3 b a c = - det3 a b c := by
  simp [det3, cross_apply, dotProduct, Fin.sum_univ_three]; ring

theorem phf_cyc (a b c : W6) : phf S r h ka a b c = phf S r h ka b c a := by
  simp only [phf]; rw [det3_cyc a.2, det3_cyc a.1]; ring
theorem phf_swap (a b c : W6) : phf S r h ka b a c = - phf S r h ka a b c := by
  simp only [phf]; rw [det3_swap a.2, det3_swap a.1, ← cross_anticomm a.1 b.1, ← cross_anticomm c.1 a.1,
    ← cross_anticomm b.1 c.1]
  simp only [neg_dotProduct]; ring
theorem phf_self (a c : W6) : phf S r h ka a a c = 0 := by
  have := phf_swap (S := S) (r := r) (h := h) (ka := ka) a a c; linarith
theorem phf_self' (a c : W6) : phf S r h ka a c a = 0 := by rw [← phf_cyc, phf_self]
theorem phf_self'' (a c : W6) : phf S r h ka c a a = 0 := by rw [phf_cyc, phf_self]
theorem phf_add3 (a b c d : W6) : phf S r h ka a b (c + d) = phf S r h ka a b c + phf S r h ka a b d := by
  simp only [phf, det3, Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply, mulVec_add, dotProduct_add,
    add_dotProduct]; ring
theorem phf_smul3 (t : ℝ) (a b c : W6) : phf S r h ka a b (t • c) = t * phf S r h ka a b c := by
  simp only [phf, det3, Prod.smul_fst, Prod.smul_snd, map_smul, LinearMap.smul_apply, mulVec_smul, dotProduct_smul,
    smul_dotProduct, smul_eq_mul]; ring
theorem phf_add1 (a b c d : W6) : phf S r h ka (c + d) a b = phf S r h ka c a b + phf S r h ka d a b := by
  rw [phf_cyc, phf_add3, phf_cyc c a b, phf_cyc d a b]
theorem phf_smul1 (t : ℝ) (a b c : W6) : phf S r h ka (t • c) a b = t * phf S r h ka c a b := by
  rw [phf_cyc, phf_smul3, ← phf_cyc]
theorem phf_add2 (a b c d : W6) : phf S r h ka a (c + d) b = phf S r h ka a c b + phf S r h ka a d b := by
  rw [← phf_cyc, phf_add3, phf_cyc b a c, phf_cyc b a d]
theorem phf_smul2 (t : ℝ) (a b c : W6) : phf S r h ka a (t • c) b = t * phf S r h ka a c b := by
  rw [← phf_cyc, phf_smul3, phf_cyc]

theorem gram3_eq (a b c : W6) : gram3 U S a b c = qf U S a a * qf U S b b * qf U S c c
    + 2 * qf U S a b * qf U S a c * qf U S b c - qf U S a a * qf U S b c ^ 2 - qf U S b b * qf U S a c ^ 2
    - qf U S c c * qf U S a b ^ 2 := by
  simp only [gram3, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val]; ring

theorem qf_nonneg (hU : U.PosDef) (hS : S.PosDef) (a : W6) : 0 ≤ qf U S a a :=
  add_nonneg (pd_nonneg hU _) (pd_nonneg hS _)

theorem wdg_nonneg (hU : U.PosDef) (hS : S.PosDef) (a b : W6) : 0 ≤ wdg U S a b := by
  have := discrim_le_zero (a := qf U S b b) (b := 2 * qf U S a b) (c := qf U S a a) (fun t => by
    have := qf_nonneg hU hS (a + t • b)
    simp only [qf_add_l, qf_add_r, qf_smul_l, qf_smul_r] at this
    rw [qf_comm (sym_of hU) (sym_of hS) b a] at this
    linarith)
  simp only [discrim] at this
  simp only [wdg]; nlinarith

theorem gram3_nonneg (hU : U.PosDef) (hS : S.PosDef) (a b c : W6) : 0 ≤ gram3 U S a b c := by
  refine Matrix.PosSemidef.det_nonneg ?_
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  · have := qf_nonneg hU hS (x 0 • a + x 1 • b + x 2 • c)
    simp only [qf_add_l, qf_add_r, qf_smul_l, qf_smul_r] at this
    rw [qf_comm (sym_of hU) (sym_of hS) b a, qf_comm (sym_of hU) (sym_of hS) c a,
      qf_comm (sym_of hU) (sym_of hS) c b] at this
    rw [star_trivial, quad]
    simp only [Matrix.of_apply, Matrix.cons_val]
    linarith

/-- `wedge(g₁,g₂) q(g₃,g₃) - det Gram(g₁,g₂,g₃) ≥ 0`. -/
theorem gram3_le (hU : U.PosDef) (hS : S.PosDef) (a b c : W6) :
    gram3 U S a b c ≤ wdg U S a b * qf U S c c := by
  have := qf_nonneg hU hS (qf U S b c • a + (-qf U S a c) • b)
  simp only [qf_add_l, qf_add_r, qf_smul_l, qf_smul_r] at this
  rw [qf_comm (sym_of hU) (sym_of hS) b a] at this
  rw [gram3_eq]; simp only [wdg]; linarith

/-- From the inequality with the wedge, for one pair, to the Gram determinant. -/
theorem gram_core (hU : U.PosDef) (hS : S.PosDef) {a b : W6}
    (H : ∀ c, phf S r h ka a b c ^ 2 ≤ wdg U S a b * qf U S c c) (c : W6) :
    phf S r h ka a b c ^ 2 ≤ gram3 U S a b c := by
  have hG := gram3_nonneg hU hS a b c
  rcases (wdg_nonneg hU hS a b).lt_or_eq with hW | hW
  · have h1 := H (wdg U S a b • c + (-(qf U S a c * qf U S b b - qf U S b c * qf U S a b)) • a
      + (-(qf U S b c * qf U S a a - qf U S a c * qf U S a b)) • b)
    have e1 : phf S r h ka a b (wdg U S a b • c + (-(qf U S a c * qf U S b b - qf U S b c * qf U S a b)) • a
        + (-(qf U S b c * qf U S a a - qf U S a c * qf U S a b)) • b) = wdg U S a b * phf S r h ka a b c := by
      simp only [phf_add3, phf_smul3, phf_self', phf_self'']; ring
    rw [e1] at h1
    simp only [qf_add_l, qf_add_r, qf_smul_l, qf_smul_r] at h1
    rw [qf_comm (sym_of hU) (sym_of hS) b a, qf_comm (sym_of hU) (sym_of hS) c a,
      qf_comm (sym_of hU) (sym_of hS) c b] at h1
    have h2 : wdg U S a b ^ 2 * phf S r h ka a b c ^ 2 ≤ wdg U S a b ^ 2 * gram3 U S a b c := by
      refine le_trans (le_of_eq (by ring)) (h1.trans (le_of_eq ?_))
      rw [gram3_eq]; simp only [wdg]; ring
    exact le_of_mul_le_mul_left h2 (by positivity)
  · have h1 := H c
    rw [← hW, zero_mul] at h1
    linarith

theorem gram3_swap12 (hU : U.PosDef) (hS : S.PosDef) (a b c : W6) : gram3 U S b a c = gram3 U S a b c := by
  rw [gram3_eq, gram3_eq, qf_comm (sym_of hU) (sym_of hS) b a]; ring
theorem gram3_cyc (hU : U.PosDef) (hS : S.PosDef) (a b c : W6) : gram3 U S a b c = gram3 U S b c a := by
  rw [gram3_eq, gram3_eq, qf_comm (sym_of hU) (sym_of hS) b a, qf_comm (sym_of hU) (sym_of hS) c a]; ring

theorem gram3_shift (hU : U.PosDef) (hS : S.PosDef) (s t : ℝ) (a b c : W6) :
    gram3 U S (a + s • c) (b + t • c) c = gram3 U S a b c := by
  rw [gram3_eq, gram3_eq]
  simp only [qf_add_l, qf_add_r, qf_smul_l, qf_smul_r]
  rw [qf_comm (sym_of hU) (sym_of hS) c a, qf_comm (sym_of hU) (sym_of hS) c b]; ring
theorem phf_shift (s t : ℝ) (a b c : W6) : phf S r h ka (a + s • c) (b + t • c) c = phf S r h ka a b c := by
  simp only [phf_add1, phf_add2, phf_smul1, phf_smul2, phf_self', phf_self'']; ring

end Forms

theorem gram_main : gram_st := by
  intro U S r X h ka j hU hS H
  let l (g : W6) : ℝ := (g.2 - X.transpose *ᵥ g.1) ⬝ᵥ j
  have lad : ∀ a b : W6, ∀ s : ℝ, l (a + s • b) = l a + s * l b := by
    intro a b s
    simp only [l, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, mulVec_add, mulVec_smul, sub_dotProduct,
      add_dotProduct, smul_dotProduct, smul_eq_mul]; ring
  have base : ∀ a b c : W6, l a = 0 → l b = 0 → phf S r h ka a b c ^ 2 ≤ gram3 U S a b c := by
    intro a b c ha hb
    refine gram_core hU hS (fun c => ?_) c
    have := H a.1 b.1 c.1 _ _ (c.2 - X.transpose *ᵥ c.1) ha hb
    simpa only [add_sub_cancel] using this
  have step : ∀ a b c : W6, l c ≠ 0 → phf S r h ka a b c ^ 2 ≤ gram3 U S a b c := by
    intro a b c hc
    have := base (a + (-(l a / l c)) • c) (b + (-(l b / l c)) • c) c (by rw [lad]; field_simp; ring)
      (by rw [lad]; field_simp; ring)
    rwa [phf_shift, gram3_shift hU hS] at this
  intro a b c
  by_cases hc : l c = 0
  · by_cases ha : l a = 0
    · by_cases hb : l b = 0
      · exact base a b c ha hb
      · have := step c a b hb
        rwa [phf_cyc, gram3_cyc hU hS] at this
    · have := step b c a ha
      rwa [← phf_cyc, ← gram3_cyc hU hS] at this
  · exact step a b c hc

theorem gframe_main : gframe_st := by
  intro M hM
  let P₀ : M3 := !![1, 0, 1; 1, 1, 0; 1, 0, 0]
  let R : M3 := !![0, 0, 1; 0, 1, 0; 1, 0, 0]
  have d0 : P₀.det = -1 := by simp [P₀, Matrix.det_fin_three]
  have dR : R.det = -1 := by simp [R, Matrix.det_fin_three]
  have hM' : (P₀.transpose * M * P₀).PosDef := by
    have := hM.conjTranspose_mul_mul_same (B := P₀) (Matrix.mulVec_injective_iff_isUnit.2
      ((Matrix.isUnit_iff_isUnit_det P₀).2 (by rw [d0]; norm_num)))
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at this
  obtain ⟨L, l0, l1, l2, z1, z2, z3, hL⟩ := cholL hM'
  have dL : L.det = L 0 0 * L 1 1 * L 2 2 := by rw [Matrix.det_fin_three, z1, z2, z3]; ring
  have dLp : 0 < L.det := by rw [dL]; positivity
  have uL : IsUnit L.det := dLp.ne'.isUnit
  have uLt : IsUnit L.transpose.det := by rw [Matrix.det_transpose]; exact uL
  have dP : (P₀ * L.transpose⁻¹ * R).det = L.det⁻¹ := by
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_nonsing_inv, Matrix.det_transpose, d0, dR,
      Ring.inverse_eq_inv']; ring
  have dPp : 0 < (P₀ * L.transpose⁻¹ * R).det := by rw [dP]; positivity
  refine ⟨P₀ * L.transpose⁻¹ * R, L 0 0, dPp, l0, ?_, ?_⟩
  · have e1 : R *ᵥ ![0, 0, L 0 0] = L.transpose *ᵥ ![1, 0, 0] := by
      funext i; fin_cases i <;> simp [R, mulVec, dotProduct, Fin.sum_univ_three, z1, z2]
    have e2 : P₀ *ᵥ ![1, 0, 0] = 1 := by
      funext i; fin_cases i <;> simp [P₀, mulVec, dotProduct, Fin.sum_univ_three]
    have e3 : (P₀ * L.transpose⁻¹ * R) *ᵥ ![0, 0, L 0 0] = 1 := by
      rw [← Matrix.mulVec_mulVec, e1, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ uLt,
        Matrix.mul_one, e2]
    rw [← e3, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ dPp.ne'.isUnit, Matrix.one_mulVec]
  · have e1 : R.transpose * R = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [R, Matrix.mul_apply, Fin.sum_univ_three]
    have e2 : (P₀ * L.transpose⁻¹ * R).transpose * M * (P₀ * L.transpose⁻¹ * R)
        = R.transpose * (L⁻¹ * (P₀.transpose * M * P₀) * L.transpose⁻¹) * R := by
      simp only [Matrix.transpose_mul, Matrix.transpose_nonsing_inv, Matrix.transpose_transpose, Matrix.mul_assoc]
    rw [e2, hL, ← Matrix.mul_assoc L⁻¹, Matrix.nonsing_inv_mul _ uL, Matrix.one_mul, Matrix.mul_nonsing_inv _ uLt,
      Matrix.mul_one, e1]

end TwoVectorAux
end Three
