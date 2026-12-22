import ThreeVertices.GluingTheorem

/-! # Quadratic forms, the matrix `S₂ = (tr rho) 1 - rho`, and the mixed terms of step 9 of `README.md` -/

open KGW KGW.PS ForestCorrelations Finset Matrix
open scoped Classical

namespace Three.MergeAux

theorem qpos {M : M3} (h : M.PosDef) (x : V3) : 0 ≤ x ⬝ᵥ (M *ᵥ x) := by
  simpa using h.posSemidef.dotProduct_mulVec_nonneg x

theorem qpos' {M : M3} (h : M.PosDef) {x : V3} (hx : x ≠ 0) : 0 < x ⬝ᵥ (M *ᵥ x) := by
  simpa using h.dotProduct_mulVec_pos hx

theorem symT {M : M3} (h : M.PosDef) : M.transpose = M := by
  have := h.isHermitian; rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at this

theorem bil_comm {M : M3} (h : M.transpose = M) (x y : V3) : x ⬝ᵥ (M *ᵥ y) = y ⬝ᵥ (M *ᵥ x) := by
  have h1 : M 1 0 = M 0 1 := congrFun (congrFun h 0) 1
  have h2 : M 2 0 = M 0 2 := congrFun (congrFun h 0) 2
  have h3 : M 2 1 = M 1 2 := congrFun (congrFun h 1) 2
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, h1, h2, h3]; ring

/-- Lagrange identity for a symmetric matrix. -/
theorem lagr {M : M3} (h : M.transpose = M) (x y : V3) :
    (x ⬝ᵥ (M *ᵥ x)) * (y ⬝ᵥ (M *ᵥ y)) - (x ⬝ᵥ (M *ᵥ y))^2 = crossProduct x y ⬝ᵥ (cof M *ᵥ crossProduct x y) := by
  have h1 : M 1 0 = M 0 1 := congrFun (congrFun h 0) 1
  have h2 : M 2 0 = M 0 2 := congrFun (congrFun h 0) 2
  have h3 : M 2 1 = M 1 2 := congrFun (congrFun h 1) 2
  simp only [cross_apply, dotProduct, Matrix.mulVec, Fin.sum_univ_three, cof, Matrix.adjugate_fin_three, Matrix.transpose_apply, h1, h2, h3]
  simp
  ring

theorem cs {M : M3} (h : M.PosDef) (x y : V3) : 0 ≤ (x ⬝ᵥ (M *ᵥ x)) * (y ⬝ᵥ (M *ᵥ y)) - (x ⬝ᵥ (M *ᵥ y))^2 := by
  rw [lagr (symT h)]; exact qpos (cof_posDef h) _

/-- `cof S₂ = rho² + C + rho S₂`, on `(0,0,J)`. -/
theorem cof_S2 {rho : M3} (h : rho.transpose = rho) (J : ℝ) :
    (![0, 0, J] : V3) ⬝ᵥ (cof (S2of rho) *ᵥ ![0, 0, J]) = (rho *ᵥ ![0, 0, J]) ⬝ᵥ (rho *ᵥ ![0, 0, J])
      + ![0, 0, J] ⬝ᵥ (cof rho *ᵥ ![0, 0, J]) + ![0, 0, J] ⬝ᵥ ((rho * S2of rho) *ᵥ ![0, 0, J]) := by
  have h1 : rho 1 0 = rho 0 1 := congrFun (congrFun h 0) 1
  have h2 : rho 2 0 = rho 0 2 := congrFun (congrFun h 0) 2
  have h3 : rho 2 1 = rho 1 2 := congrFun (congrFun h 1) 2
  simp only [S2of, dotProduct, Matrix.mulVec, Fin.sum_univ_three, cof, Matrix.adjugate_fin_three, Matrix.transpose_apply, Matrix.trace_fin_three,
    Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.mul_apply, h1, h2, h3]
  simp
  ring

theorem Lam_eq {rho : M3} (h : rho.transpose = rho) (J : ℝ) :
    (![0, 0, J] : V3) ⬝ᵥ ((rho * S2of rho) *ᵥ ![0, 0, J]) = J^2 * (cof rho 0 0 + cof rho 1 1) := by
  have h1 : rho 1 0 = rho 0 1 := congrFun (congrFun h 0) 1
  have h2 : rho 2 0 = rho 0 2 := congrFun (congrFun h 0) 2
  have h3 : rho 2 1 = rho 1 2 := congrFun (congrFun h 1) 2
  simp only [S2of, dotProduct, Matrix.mulVec, Fin.sum_univ_three, cof, Matrix.adjugate_fin_three, Matrix.transpose_apply, Matrix.trace_fin_three,
    Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.mul_apply, h1, h2, h3]
  simp
  ring

theorem S2of_posDef {rho : M3} (h : rho.PosDef) : (S2of rho).PosDef := by
  have hs := symT h
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, S2of, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one, hs]
  intro x hx
  have e : star x ⬝ᵥ (S2of rho *ᵥ x) = (![0, -x 2, x 1] : V3) ⬝ᵥ (rho *ᵥ ![0, -x 2, x 1]) + (![x 2, 0, -x 0] : V3) ⬝ᵥ (rho *ᵥ ![x 2, 0, -x 0])
      + (![-x 1, x 0, 0] : V3) ⬝ᵥ (rho *ᵥ ![-x 1, x 0, 0]) := by
    simp only [star_trivial, S2of, dotProduct, Matrix.mulVec, Fin.sum_univ_three, Matrix.trace_fin_three,
      Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply]
    simp
    ring
  rw [e]
  have p1 := qpos h ![0, -x 2, x 1]
  have p2 := qpos h ![x 2, 0, -x 0]
  have p3 := qpos h ![-x 1, x 0, 0]
  by_cases h1 : (![0, -x 2, x 1] : V3) = 0
  · have a1 : x 2 = 0 := by simpa using congrFun h1 1
    have a2 : x 1 = 0 := by simpa using congrFun h1 2
    have : (![x 2, 0, -x 0] : V3) ≠ 0 := by
      intro h2
      have a3 : x 0 = 0 := by simpa using congrFun h2 2
      exact hx (by funext i; fin_cases i <;> simp [a1, a2, a3])
    have := qpos' h this
    linarith
  · have := qpos' h h1
    linarith

theorem s2_proof : s2_st := by
  intro rho J nu v₁ v₂ h _ _ hc W
  have hs := symT h
  have hS := S2of_posDef h
  have hW : W = nu^2 * ((![0, 0, J] : V3) ⬝ᵥ (cof (S2of rho) *ᵥ ![0, 0, J])) := by
    show (v₁ ⬝ᵥ (S2of rho *ᵥ v₁)) * (v₂ ⬝ᵥ (S2of rho *ᵥ v₂)) - (v₁ ⬝ᵥ (S2of rho *ᵥ v₂)) ^ 2 = _
    rw [lagr (symT hS), hc, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring
  have hC := cof_posDef h
  have hL : 0 ≤ (![0, 0, J] : V3) ⬝ᵥ ((rho * S2of rho) *ᵥ ![0, 0, J]) := by
    rw [Lam_eq hs]
    have := hC.diag_pos (i := 0)
    have := hC.diag_pos (i := 1)
    positivity
  have h1 : 0 ≤ (rho *ᵥ ![0, 0, J]) ⬝ᵥ (rho *ᵥ ![0, 0, J]) := by
    simp only [dotProduct]; exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have h2 := qpos hC ![0, 0, J]
  refine ⟨hS, ?_, ?_⟩ <;> rw [hW, cof_S2 hs] <;> refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _) <;> linarith

/-- The inequality for two symmetric 2x2 matrices used for the mixed terms. -/
theorem two2 {P11 P22 P12 S11 S22 S12 : ℝ} (hP1 : 0 ≤ P11) (hP2 : 0 ≤ P22) (hS1 : 0 ≤ S11) (hS2 : 0 ≤ S22)
    (hP : 0 ≤ P11*P22-P12^2) (hS : 0 ≤ S11*S22-S12^2) :
    0 ≤ P11*S22+P22*S11-2*P12*S12 ∧ 4*((P11*P22-P12^2)*(S11*S22-S12^2)) ≤ (P11*S22+P22*S11-2*P12*S12)^2 := by
  constructor
  · have h1 : (2*P12*S12)^2 ≤ (P11*S22+P22*S11)^2 := by
      have a : P12^2*S12^2 ≤ (P11*P22)*(S11*S22) := mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
      nlinarith [sq_nonneg (P11*S22-P22*S11)]
    have := abs_le_of_sq_le_sq h1 (by positivity)
    linarith [(abs_le.1 this).2]
  · rcases hP1.eq_or_lt with h | h
    · have : P12 = 0 := by rw [← h] at hP; nlinarith [sq_nonneg P12]
      rw [← h, this]; ring_nf; positivity
    · have e : P11^2*((P11*S22+P22*S11-2*P12*S12)^2 - 4*((P11*P22-P12^2)*(S11*S22-S12^2))) =
        (P11^2*S22 - P11*P22*S11 + 2*P12^2*S11 - 2*P11*P12*S12)^2 + 4*(P11*P22-P12^2)*(P11*S12-P12*S11)^2 := by ring
      have : 0 ≤ P11^2*((P11*S22+P22*S11-2*P12*S12)^2 - 4*((P11*P22-P12^2)*(S11*S22-S12^2))) := by rw [e]; positivity
      have := nonneg_of_mul_nonneg_right this (by positivity)
      linarith

theorem MX_nonneg {P S : M3} (hP : P.PosDef) (hS : S.PosDef) (a₁ a₂ b₁ b₂ : V3) : 0 ≤ MX P S a₁ a₂ b₁ b₂ := by
  have := (two2 (qpos hP a₁) (qpos hP a₂) (qpos hS b₁) (qpos hS b₂) (cs hP a₁ a₂) (cs hS b₁ b₂)).1
  unfold MX; linarith

theorem mix_proof : mix_st := by
  intro U r S₂ P h ka nu e₁ e₂ v₁ v₂ u hU hS hP hTV hnu
  have hT := hTV (e₁, 0) (e₂, 0) (0, u)
  have hp : phf P r h ka (e₁, 0) (e₂, 0) (0, u) = -(crossProduct e₁ e₂ ⬝ᵥ (r *ᵥ (P *ᵥ u))) := by
    simp [phf, det3]
  have hw : wdg U P (e₁, 0) (e₂, 0) = (e₁ ⬝ᵥ (U *ᵥ e₁)) * (e₂ ⬝ᵥ (U *ᵥ e₂)) - (e₁ ⬝ᵥ (U *ᵥ e₂))^2 := by
    simp [wdg, qf]
  have hq : qf U P (0, u) (0, u) = u ⬝ᵥ (P *ᵥ u) := by simp [qf]
  rw [hp, hw, hq, neg_sq] at hT
  have c1 := cs hU e₁ e₂
  obtain ⟨t1, t2⟩ := two2 (qpos hU e₁) (qpos hU e₂) (qpos hS v₁) (qpos hS v₂) c1 (cs hS v₁ v₂)
  unfold MX
  generalize crossProduct e₁ e₂ ⬝ᵥ (r *ᵥ (P *ᵥ u)) = m at *
  have h3 : (2*nu*m)^2 ≤ ((e₁ ⬝ᵥ (U *ᵥ e₁)) * (v₂ ⬝ᵥ (S₂ *ᵥ v₂)) + (e₂ ⬝ᵥ (U *ᵥ e₂)) * (v₁ ⬝ᵥ (S₂ *ᵥ v₁))
      - 2 * (e₁ ⬝ᵥ (U *ᵥ e₂)) * (v₁ ⬝ᵥ (S₂ *ᵥ v₂)))^2 := by
    refine le_trans ?_ t2
    have a1 : nu^2*m^2 ≤ nu^2*(((e₁ ⬝ᵥ (U *ᵥ e₁)) * (e₂ ⬝ᵥ (U *ᵥ e₂)) - (e₁ ⬝ᵥ (U *ᵥ e₂))^2) * (u ⬝ᵥ (P *ᵥ u))) :=
      mul_le_mul_of_nonneg_left hT (sq_nonneg _)
    have a2 := mul_le_mul_of_nonneg_left hnu c1
    nlinarith
  have := abs_le_of_sq_le_sq h3 (by linarith)
  linarith [(abs_le.1 this).1]

end Three.MergeAux
