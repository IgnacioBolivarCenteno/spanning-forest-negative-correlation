import ThreeVertices.TwoVector.Inequality

/-!
# A good table with six positive terminal edges added has retained data (step 5 of `README.md`)

Strict coefficients are obtained from the sign of `Ph` on the larger region `w_i > -v_i`: an affine function that is
nonnegative on `t > -v` with positive slope is positive at `0` (`aff_const`).
-/

open KGW KGW.PS ForestCorrelations Finset Matrix
open scoped Classical

namespace Three
namespace TwoVectorAux

theorem aff_slope {v a b : ℝ} (h : ∀ t, -v < t → 0 ≤ a + t * b) : 0 ≤ b := by
  by_contra hb
  push Not at hb
  have hp : 0 < (|a| + 1) / (-b) := div_pos (by positivity) (by linarith)
  have h1 := h (|v| + (|a| + 1) / (-b)) (by have := neg_abs_le v; have := abs_nonneg v; linarith [neg_le_abs v])
  have h2 : (|a| + 1) / (-b) * b = -(|a| + 1) := by rw [div_neg, neg_mul, div_mul_cancel₀ _ hb.ne]
  have h3 : |v| * b ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (abs_nonneg v) hb.le
  have h4 := le_abs_self a
  rw [add_mul, h2] at h1
  linarith

theorem aff_const {v a b : ℝ} (hv : 0 < v) (h : ∀ t, -v < t → 0 ≤ a + t * b) (hb : 0 < b) : 0 < a := by
  have h1 := h (-(v / 2)) (by linarith)
  have h2 := mul_pos hv hb
  linarith

theorem addD (U : M3) (x y z : ℝ) : U + Matrix.diagonal ![x, y, z] =
    !![U 0 0 + x, U 0 1, U 0 2; U 1 0, U 1 1 + y, U 1 2; U 2 0, U 2 1, U 2 2 + z] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

theorem det_z (U : M3) (x y z : ℝ) : (U + Matrix.diagonal ![x, y, z]).det =
    (U + Matrix.diagonal ![x, y, 0]).det + z * ((U 0 0 + x) * (U 1 1 + y) - U 0 1 * U 1 0) := by
  rw [addD, addD, Matrix.det_fin_three, Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val]; ring

theorem PsiF_z (U S r : M3) (h ka x y z : ℝ) : PsiF (U + Matrix.diagonal ![x, y, z]) S r h ka =
    PsiF (U + Matrix.diagonal ![x, y, 0]) S r h ka
      + z * (((U 0 0 + x) * (U 1 1 + y) - U 0 1 * U 1 0) - (r * S * r.transpose) 2 2) := by
  simp only [PsiF]
  generalize r * S * r.transpose = N
  have e : ip (U + Matrix.diagonal ![x, y, z]) N = ip (U + Matrix.diagonal ![x, y, 0]) N + z * N 2 2 := by
    rw [addD, addD]
    simp only [ip, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
      Matrix.of_apply, Matrix.cons_val]; ring
  rw [e, det_z]; ring

/-! ## The determinant of `U` is positive -/

theorem cs3 (x y : V3) : (x ⬝ᵥ y) ^ 2 ≤ (x ⬝ᵥ x) * (y ⬝ᵥ y) := by
  have := add_nonneg (add_nonneg (sq_nonneg (x 0 * y 1 - x 1 * y 0)) (sq_nonneg (x 0 * y 2 - x 2 * y 0)))
    (sq_nonneg (x 1 * y 2 - x 2 * y 1))
  simp only [dot3]; linarith

theorem hadamard (W : M3) : W.det ^ 2 ≤ (W 0 ⬝ᵥ W 0) * (W 1 ⬝ᵥ W 1) * (W 2 ⬝ᵥ W 2) := by
  have e : W.det = crossProduct (W 0) (W 1) ⬝ᵥ W 2 := by
    rw [Matrix.det_fin_three]; simp only [dot3, cross_apply, Matrix.cons_val]; ring
  have h1 := cs3 (crossProduct (W 0) (W 1)) (W 2)
  have h2 : crossProduct (W 0) (W 1) ⬝ᵥ crossProduct (W 0) (W 1) ≤ (W 0 ⬝ᵥ W 0) * (W 1 ⬝ᵥ W 1) := by
    rw [cross_dot_cross, dotProduct_comm (W 1) (W 0)]
    have := mul_self_nonneg (W 0 ⬝ᵥ W 1); linarith
  rw [e]
  exact h1.trans (mul_le_mul_of_nonneg_right h2 (dot_nn _))

theorem psi_nonpos (U r Q : M3) (h : ℝ) (hs : U.transpose = U) (h0 : 0 < U 0 0) (h1 : 0 < U 0 0 * U 1 1 - U 0 1 ^ 2)
    (hd : U.det = 0) (hN : (r * (Q * Q.transpose) * r.transpose) 2 2 ≤ U 0 0 * U 1 1 - U 0 1 ^ 2) :
    PsiF U (Q * Q.transpose) r h Q.det ≤ 0 := by
  obtain ⟨a, b, c, d, e, δ, ha, hd', hU⟩ := chol0 U hs h0 h1
  have hδ : δ = 0 := by
    have e : U.det = (a * d) ^ 2 * δ := by
      rw [hU, Matrix.det_fin_three]; simp only [Matrix.of_apply, Matrix.cons_val]; ring
    rw [e] at hd
    exact (mul_eq_zero.1 hd).resolve_left (by positivity)
  subst hδ
  have hm : U 0 0 * U 1 1 - U 0 1 ^ 2 = (a * d) ^ 2 := by
    rw [hU]; simp only [Matrix.of_apply, Matrix.cons_val]; ring
  let L : M3 := !![a, 0, 0; b, d, 0; c, e, 1]
  have eN : r * (Q * Q.transpose) * r.transpose = (r * Q) * (r * Q).transpose := by
    simp only [Matrix.transpose_mul, Matrix.mul_assoc]
  have hH := hadamard (L.transpose * (r * Q))
  have dW : (L.transpose * (r * Q)).det = a * d * (r.det * Q.det) := by
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_fin_three L]
    simp only [L, Matrix.of_apply, Matrix.cons_val]; ring
  rw [hm, eN] at hN
  simp only [PsiF]
  rw [eN, hd]
  generalize r * Q = M at *
  have e2 : (L.transpose * M) 2 ⬝ᵥ (L.transpose * M) 2 = (M * M.transpose) 2 2 := by
    simp [L, dot3, Matrix.mul_apply, Fin.sum_univ_three]
  have e3 : ip U (M * M.transpose) = (L.transpose * M) 0 ⬝ᵥ (L.transpose * M) 0
      + (L.transpose * M) 1 ⬝ᵥ (L.transpose * M) 1 := by
    rw [hU]
    simp only [ip, Matrix.trace, Matrix.diag, L, dot3, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
      Matrix.of_apply, Matrix.cons_val]; ring
  rw [e2, dW] at hH
  rw [e3]
  have hx := dot_nn ((L.transpose * M) 0)
  have hy := dot_nn ((L.transpose * M) 1)
  generalize (L.transpose * M) 0 ⬝ᵥ (L.transpose * M) 0 = x at *
  generalize (L.transpose * M) 1 ⬝ᵥ (L.transpose * M) 1 = y at *
  generalize (M * M.transpose) 2 2 = z at *
  have h2 := mul_le_mul_of_nonneg_left hN (mul_nonneg hx hy)
  have h3 : (r.det * Q.det) ^ 2 ≤ x * y := by
    have : (a * d) ^ 2 * (r.det * Q.det) ^ 2 ≤ (a * d) ^ 2 * (x * y) := by linarith
    exact le_of_mul_le_mul_left this (by positivity)
  have h4 : |2 * (r.det * Q.det)| ≤ x + y := by
    refine abs_le_of_sq_le_sq ?_ (by linarith)
    have := sq_nonneg (x - y)
    linarith
  have h5 := (le_abs_self _).trans h4
  have h6 := sq_nonneg h
  linarith

theorem detU_pos (U S r : M3) (h ka : ℝ) (hS : S.PosDef) (hk : 0 < ka) (hdS : S.det = ka ^ 2)
    (hs : U.transpose = U) (h0 : 0 < U 0 0)
    (h1 : 0 < U 0 0 * U 1 1 - U 0 1 ^ 2) (hN : (r * S * r.transpose) 2 2 < U 0 0 * U 1 1 - U 0 1 ^ 2)
    (hp : 0 < PsiF U S r h ka) : 0 < U.det := by
  by_contra hd
  push Not at hd
  obtain ⟨L, Q, -, -, -, -, -, -, -, -, rfl, rfl⟩ := factor hS hS hk hdS
  obtain ⟨m, hm⟩ : ∃ m, m = U 0 0 * U 1 1 - U 0 1 ^ 2 := ⟨_, rfl⟩
  have s1 := (sym_ij hs).1
  have hz : U + Matrix.diagonal ![0, 0, 0] = U := by rw [addD]; ext i j; fin_cases i <;> fin_cases j <;> simp
  obtain ⟨t, ht⟩ : ∃ t, t = -U.det / m := ⟨_, rfl⟩
  have ht0 : 0 ≤ t := by rw [ht]; exact div_nonneg (by linarith) (by rw [hm]; exact h1.le)
  have e1 := det_z U 0 0 t
  have e2 := PsiF_z U (Q * Q.transpose) r h Q.det 0 0 t
  rw [hz, s1, add_zero, add_zero, ← sq, ← hm] at e1 e2
  have e3 : (U + Matrix.diagonal ![0, 0, t]).det = 0 := by
    rw [e1, ht, div_mul_cancel₀ _ (by rw [hm]; exact h1.ne')]; ring
  have ent : (U + Matrix.diagonal ![0, 0, t]) 0 0 * (U + Matrix.diagonal ![0, 0, t]) 1 1
      - (U + Matrix.diagonal ![0, 0, t]) 0 1 ^ 2 = U 0 0 * U 1 1 - U 0 1 ^ 2 := by simp
  have h2 := psi_nonpos (U + Matrix.diagonal ![0, 0, t]) r Q h (by rw [Matrix.transpose_add, hs, Matrix.diagonal_transpose])
    (by simpa using h0) (by rw [ent]; exact h1) e3 (by rw [ent]; exact hN.le)
  rw [← hm] at hN
  have h3 : 0 ≤ t * (m - (r * (Q * Q.transpose) * r.transpose) 2 2) := mul_nonneg ht0 (by linarith)
  linarith

/-! ## Shifted data -/

def sh (d : Dat) (w : Fin 6 → ℝ) : Dat :=
  ⟨d.a, d.A + Matrix.diagonal ![w 5, w 4, w 3], d.B + Matrix.diagonal ![w 0, w 1, w 2], d.D, d.Y⟩
def sh0 (d : Dat) (w : Fin 6 → ℝ) : Dat := ⟨d.a, d.A, d.B + Matrix.diagonal ![w 0, w 1, w 2], d.D, d.Y⟩

theorem gPsi_sh (d : Dat) (w : Fin 6 → ℝ) : (sh d w).gPsi 1 =
    PsiF ((sh0 d w).gU 1 + Matrix.diagonal ![w 5, w 4, w 3]) ((sh0 d w).gS 1) (sh0 d w).gr ((sh0 d w).gh 1)
      ((sh0 d w).gka 1) := by
  simp only [Dat.gPsi, Dat.gU, Dat.gS, Dat.gDl, Dat.gr, Dat.gh, Dat.gka, Dat.gX, sh, sh0, add_sub_right_comm]

def shB (d : Dat) (b0 b1 b2 : ℝ) : Dat := ⟨d.a, d.A, d.B + Matrix.diagonal ![b0, b1, b2], d.D, d.Y⟩

theorem shB_B (d : Dat) (b0 b1 b2 x y z : ℝ) : (sh d ![b0, b1, b2, z, y, x]).B = d.B + Matrix.diagonal ![b0, b1, b2] := by
  simp only [sh, Matrix.cons_val]

theorem shB_Psi (d : Dat) (b0 b1 b2 x y z : ℝ) : (sh d ![b0, b1, b2, z, y, x]).gPsi 1 =
    PsiF ((shB d b0 b1 b2).gU 1 + Matrix.diagonal ![x, y, z]) ((shB d b0 b1 b2).gS 1) (shB d b0 b1 b2).gr
      ((shB d b0 b1 b2).gh 1) ((shB d b0 b1 b2).gka 1) := by
  have e : sh0 d ![b0, b1, b2, z, y, x] = shB d b0 b1 b2 := by simp only [sh0, shB, Matrix.cons_val]
  rw [gPsi_sh, e]; simp only [Matrix.cons_val]

theorem shB_zero (d : Dat) : shB d 0 0 0 = d := by
  have : d.B + Matrix.diagonal ![(0:ℝ), 0, 0] = d.B := by rw [addD]; ext i j; fin_cases i <;> fin_cases j <;> simp
  simp only [shB, this]

theorem det_step (v3 v4 v5 D : ℝ) (U S r : M3) (h ka : ℝ) (h1 : ∀ x y z : ℝ, -v5 < x → -v4 < y → -v3 < z →
    0 ≤ D * PsiF (U + Matrix.diagonal ![x, y, z]) S r h ka) : 0 ≤ D := by
  have h2 : ∀ x y : ℝ, -v5 < x → -v4 < y →
      0 ≤ D * (((U 0 0 + x) * (U 1 1 + y) - U 0 1 * U 1 0) - (r * S * r.transpose) 2 2) := by
    intro x y gx gy
    refine aff_slope (v := v3) (a := D * PsiF (U + Matrix.diagonal ![x, y, 0]) S r h ka) fun z gz => ?_
    have := h1 x y z gx gy gz
    rw [PsiF_z] at this; linarith
  have h3 : ∀ y : ℝ, -v4 < y → 0 ≤ D * (U 1 1 + y) := by
    intro y gy
    refine aff_slope (v := v5) (a := D * ((U 0 0 * (U 1 1 + y) - U 0 1 * U 1 0) - (r * S * r.transpose) 2 2))
      fun x gx => ?_
    have := h2 x y gx gy; linarith
  exact aff_slope (v := v4) (a := D * U 1 1) fun y gy => by have := h3 y gy; linarith

theorem form_step (v3 v4 v5 : ℝ) (U : M3) (hv4 : 0 < v4) (hv5 : 0 < v5) (S r : M3) (h ka : ℝ)
    (hN : 0 ≤ (r * S * r.transpose) 2 2) (t1 : U 1 0 = U 0 1)
    (h1 : ∀ x y z : ℝ, -v5 < x → -v4 < y → -v3 < z → 0 < PsiF (U + Matrix.diagonal ![x, y, z]) S r h ka) :
    0 < U 0 0 ∧ (r * S * r.transpose) 2 2 < U 0 0 * U 1 1 - U 0 1 ^ 2 := by
  have h2 : ∀ x y : ℝ, -v5 < x → -v4 < y →
      0 ≤ ((U 0 0 + x) * (U 1 1 + y) - U 0 1 * U 1 0) - (r * S * r.transpose) 2 2 := by
    intro x y gx gy
    refine aff_slope (v := v3) (a := PsiF (U + Matrix.diagonal ![x, y, 0]) S r h ka) fun z gz => ?_
    have := h1 x y z gx gy gz
    rw [PsiF_z] at this; exact this.le
  have h3 : ∀ y : ℝ, -v4 < y → 0 ≤ U 1 1 + y := by
    intro y gy
    refine aff_slope (v := v5) (a := (U 0 0 * (U 1 1 + y) - U 0 1 * U 1 0) - (r * S * r.transpose) 2 2)
      fun x gx => ?_
    have := h2 x y gx gy; linarith
  have U11 : 0 < U 1 1 := aff_const (b := 1) hv4 (fun y gy => by have := h3 y gy; linarith) one_pos
  have Um : 0 < U 0 0 * U 1 1 - U 0 1 * U 1 0 - (r * S * r.transpose) 2 2 :=
    aff_const (b := U 1 1) hv5 (fun x gx => by have := h2 x 0 gx (by linarith); linarith) U11
  rw [t1] at Um
  refine ⟨?_, by linarith⟩
  have : 0 < U 0 0 * U 1 1 := by have := sq_nonneg (U 0 1); linarith
  exact pos_of_mul_pos_left this U11.le

theorem lt6 (v : Fin 6 → ℝ) (a0 a1 a2 a3 a4 a5 : ℝ) (g0 : -v 0 < a0) (g1 : -v 1 < a1) (g2 : -v 2 < a2) (g3 : -v 3 < a3)
    (g4 : -v 4 < a4) (g5 : -v 5 < a5) : ∀ i, -v i < (![a0, a1, a2, a3, a4, a5] : Fin 6 → ℝ) i
  | 0 => g0
  | 1 => g1
  | 2 => g2
  | 3 => g3
  | 4 => g4
  | 5 => g5

section
-- elaborating a hypothesis that mentions `gPsi` unfolds it and times out otherwise
attribute [local irreducible] PsiF Dat.gU Dat.gS Dat.gr Dat.gh Dat.gka Dat.gPsi

theorem H_expl (d : Dat) (v : Fin 6 → ℝ)
    (H : ∀ w : Fin 6 → ℝ, (∀ i, -v i < w i) → (sh d w).B.det ≠ 0 → 0 < (sh d w).B.det * (sh d w).gPsi 1)
    (b0 b1 b2 x y z : ℝ) (g0 : -v 0 < b0) (g1 : -v 1 < b1) (g2 : -v 2 < b2) (g3 : -v 5 < x)
    (g4 : -v 4 < y) (g5 : -v 3 < z) (hz : (d.B + Matrix.diagonal ![b0, b1, b2]).det ≠ 0) :
    0 < (d.B + Matrix.diagonal ![b0, b1, b2]).det *
      PsiF ((shB d b0 b1 b2).gU 1 + Matrix.diagonal ![x, y, z]) ((shB d b0 b1 b2).gS 1) (shB d b0 b1 b2).gr
      ((shB d b0 b1 b2).gh 1) ((shB d b0 b1 b2).gka 1) := by
  have h1 := H ![b0, b1, b2, z, y, x] (lt6 v _ _ _ _ _ _ g0 g1 g2 g5 g4 g3)
  rw [shB_B, shB_Psi] at h1
  exact h1 hz

theorem hdet_step (d : Dat) (v : Fin 6 → ℝ)
    (H : ∀ w : Fin 6 → ℝ, (∀ i, -v i < w i) → (sh d w).B.det ≠ 0 → 0 < (sh d w).B.det * (sh d w).gPsi 1)
    (b0 b1 b2 : ℝ) (g0 : -v 0 < b0) (g1 : -v 1 < b1) (g2 : -v 2 < b2) :
    0 ≤ (d.B + Matrix.diagonal ![b0, b1, b2]).det := by
  by_cases hz : (d.B + Matrix.diagonal ![b0, b1, b2]).det = 0
  · exact hz.ge
  · exact det_step (v 3) (v 4) (v 5) _ _ _ _ _ _ fun x y z gx gy gz =>
      (H_expl d v H b0 b1 b2 x y z g0 g1 g2 gx gy gz hz).le

theorem psi_step (d : Dat) (v : Fin 6 → ℝ) (hv : ∀ i, 0 < v i)
    (H : ∀ w : Fin 6 → ℝ, (∀ i, -v i < w i) → (sh d w).B.det ≠ 0 → 0 < (sh d w).B.det * (sh d w).gPsi 1)
    (Bd : 0 < d.B.det) (x y z : ℝ) (gx : -v 5 < x) (gy : -v 4 < y) (gz : -v 3 < z) :
    0 < PsiF (d.gU 1 + Matrix.diagonal ![x, y, z]) (d.gS 1) d.gr (d.gh 1) (d.gka 1) := by
  have hz : d.B + Matrix.diagonal ![(0:ℝ), 0, 0] = d.B := by
    rw [addD]; ext i j; fin_cases i <;> fin_cases j <;> simp
  have h := H_expl d v H 0 0 0 x y z (by linarith [hv 0]) (by linarith [hv 1]) (by linarith [hv 2]) gx gy gz
    (by rw [hz]; exact Bd.ne')
  rw [shB_zero, hz] at h
  exact pos_of_mul_pos_right h Bd.le

theorem retained_abs (d : Dat) (hA : d.A.transpose = d.A) (hB : d.B.transpose = d.B) (v : Fin 6 → ℝ)
    (hv : ∀ i, 0 < v i)
    (H : ∀ w : Fin 6 → ℝ, (∀ i, -v i < w i) → (sh d w).B.det ≠ 0 → 0 < (sh d w).B.det * (sh d w).gPsi 1) :
    d.Retained 1 := by
  -- the determinant of `B` is nonnegative on the larger region
  have hdet : ∀ b0 b1 b2 : ℝ, -v 0 < b0 → -v 1 < b1 → -v 2 < b2 →
      0 ≤ (d.B + Matrix.diagonal ![b0, b1, b2]).det := hdet_step d v H
  -- `B` is positive definite
  have s1 := (sym_ij hB).1
  have v0 : ∀ i, -v i < 0 := fun i => by linarith [hv i]
  have b2 : ∀ x y : ℝ, -v 0 < x → -v 1 < y → 0 ≤ (d.B 0 0 + x) * (d.B 1 1 + y) - d.B 0 1 * d.B 1 0 := by
    intro x y gx gy
    refine aff_slope (v := v 2) (a := (d.B + Matrix.diagonal ![x, y, 0]).det) fun z gz => ?_
    have := hdet x y z gx gy gz
    rwa [det_z] at this
  have b3 : ∀ y : ℝ, -v 1 < y → 0 ≤ d.B 1 1 + y := by
    intro y gy
    refine aff_slope (v := v 0) (a := d.B 0 0 * (d.B 1 1 + y) - d.B 0 1 * d.B 1 0) fun x gx => ?_
    have := b2 x y gx gy; linarith
  have B11 : 0 < d.B 1 1 := aff_const (b := 1) (hv 1) (fun y gy => by have := b3 y gy; linarith) one_pos
  have Bm : 0 < d.B 0 0 * d.B 1 1 - d.B 0 1 * d.B 1 0 :=
    aff_const (b := d.B 1 1) (hv 0) (fun x gx => by have := b2 x 0 gx (v0 1); linarith) B11
  have hz : ∀ U : M3, U + Matrix.diagonal ![0, 0, 0] = U := by
    intro U; rw [addD]; ext i j; fin_cases i <;> fin_cases j <;> simp
  have Bd : 0 < d.B.det := by
    refine aff_const (b := d.B 0 0 * d.B 1 1 - d.B 0 1 * d.B 1 0) (hv 2) (fun z gz => ?_) Bm
    have := hdet 0 0 z (v0 0) (v0 1) gz
    rw [det_z, hz, add_zero, add_zero] at this; exact this
  have Bm' : 0 < d.B 0 0 * d.B 1 1 - d.B 0 1 ^ 2 := by rw [s1] at Bm; linarith
  have B00 : 0 < d.B 0 0 := by
    have : 0 < d.B 0 0 * d.B 1 1 := by have := sq_nonneg (d.B 0 1); linarith
    exact pos_of_mul_pos_left this B11.le
  have PB : d.B.PosDef := posDef_of_minors hB B00 Bm' Bd
  -- the form `U`
  have PD : (d.gDl 1).PosDef := by
    refine PB.add_posSemidef ?_
    have := Matrix.posSemidef_vecMulVec_self_star (d.B *ᵥ (1 : V3))
    simpa using this
  have PS : (d.gS 1).PosDef := by
    have e : cof (d.gDl 1) = (d.gDl 1).det • (d.gDl 1)⁻¹ := by
      rw [cof, Matrix.adjugate_transpose, sym_of PD, Matrix.inv_def, smul_smul, Ring.inverse_eq_inv',
        mul_inv_cancel₀ PD.det_pos.ne', one_smul]
    rw [Dat.gS, e]; exact PD.inv.smul PD.det_pos
  have Pk : 0 < d.gka 1 := by rw [Dat.gka]; exact PD.det_pos
  have dS : (d.gS 1).det = d.gka 1 ^ 2 := by
    rw [Dat.gS, Dat.gka, cof, Matrix.det_transpose, Matrix.det_adjugate]; simp
  have hU : (d.gU 1).transpose = d.gU 1 := by
    rw [Dat.gU, Matrix.transpose_sub, hA, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      sym_of PS, Matrix.mul_assoc]
  have h1 : ∀ x y z : ℝ, -v 5 < x → -v 4 < y → -v 3 < z →
      0 < PsiF (d.gU 1 + Matrix.diagonal ![x, y, z]) (d.gS 1) d.gr (d.gh 1) (d.gka 1) := by
    exact psi_step d v hv H Bd
  have hPsi : 0 < d.gPsi 1 := by
    have := h1 0 0 0 (v0 5) (v0 4) (v0 3)
    rw [hz] at this
    rw [Dat.gPsi]; exact this
  have hN : 0 ≤ (d.gr * d.gS 1 * d.gr.transpose) 2 2 := by
    have := (PS.posSemidef.mul_mul_conjTranspose_same d.gr).diag_nonneg (i := 2)
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at this
  have hc : cof (d.gU 1) 2 2 = d.gU 1 0 0 * d.gU 1 1 1 - d.gU 1 0 1 ^ 2 := by
    have := (sym_ij hU).1
    simp [cof, Matrix.adjugate_fin_three, this]; ring
  have key := detU_pos (d.gU 1) (d.gS 1) d.gr (d.gh 1) (d.gka 1) PS Pk dS hU
  rw [Dat.Retained, hc]
  have hPsi' : 0 < PsiF (d.gU 1) (d.gS 1) d.gr (d.gh 1) (d.gka 1) := by
    rw [Dat.gPsi] at hPsi; exact hPsi
  have goal : 0 < d.gU 1 0 0 ∧ (d.gr * d.gS 1 * d.gr.transpose) 2 2 < d.gU 1 0 0 * d.gU 1 1 1 - d.gU 1 0 1 ^ 2 := by
    have t1 := (sym_ij hU).1
    exact form_step (v 3) (v 4) (v 5) _ (hv 4) (hv 5) _ _ _ _ hN t1 h1
  obtain ⟨g1, g2⟩ := goal
  have g3 := lt_of_le_of_lt hN g2
  exact ⟨PB, posDef_of_minors hU g1 g3 (key g1 g3 g2 hPsi'), g2, hPsi.le⟩

end

/-! ## The data of a shifted table -/

set_option maxRecDepth 20000

theorem ad_entries (w : Fin 6 → ℝ) (T : Tab) (h : T 14 = 1) : ad w T 4 = T 4 + w 0 ∧ ad w T 7 = T 7 + w 1 ∧
    ad w T 11 = T 11 + w 2 ∧ ad w T 10 = T 10 + w 3 ∧ ad w T 12 = T 12 + w 4 ∧ ad w T 13 = T 13 + w 5 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [ad, edAll, ed0, ed1, ed2, ed3, ed4, ed5, h]

theorem red_ad (w : Fin 6 → ℝ) (T : Tab) (h : T 14 = 1) : red (ad w T) = red T := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := ad_entries w T h
  rw [red, h0, h1, h2, h3, h4, h5, ad, ← edAll_add, red]
  congr 1 <;> ring

theorem dat_ad (w : Fin 6 → ℝ) (T : Tab) (h : T 14 = 1) : dat (ad w T) = sh (dat T) w := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := ad_entries w T h
  rw [dat, dat, sh, red_ad w T h, h0, h1, h2, h3, h4, h5]
  generalize red T = R
  simp only [addD]
  congr 1
  · ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
  · ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

theorem dat_symA (T : Tab) : (dat T).A.transpose = (dat T).A := by
  rw [dat]; generalize red T = R
  ext i j; fin_cases i <;> fin_cases j <;> rfl
theorem dat_symB (T : Tab) : (dat T).B.transpose = (dat T).B := by
  rw [dat]; generalize red T = R
  ext i j; fin_cases i <;> fin_cases j <;> rfl

attribute [local irreducible] dat Ph Dat.gPsi edAll

theorem retained_main (h_nf : nf_st) : retained_st := by
  intro T v hT hG hv
  refine retained_abs _ (dat_symA _) (dat_symB _) v hv fun w hw hdet => ?_
  have h14 : ad v T 14 = 1 := by rw [ad_14, hT]
  have h14' : ad w (ad v T) 14 = 1 := by rw [ad_14, h14]
  have hp : 0 < Ph (ad w (ad v T)) := by
    rw [← ad_add]; exact hG.ph_ad_pos fun i => by have := hw i; simp only [Pi.add_apply]; linarith
  have e := h_nf (ad w (ad v T)) h14' (by rw [dat_ad w _ h14]; exact hdet)
  rw [e, dat_ad w _ h14] at hp
  generalize (sh (dat (ad v T)) w).B.det = x at hp ⊢
  generalize (sh (dat (ad v T)) w).gPsi 1 = y at hp ⊢
  linarith

end TwoVectorAux
end Three
