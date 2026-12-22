import ThreeVertices.Merge.MixedTerms

/-! # The master identity (MI) of step 9 of `README.md`, in small steps -/

open KGW KGW.PS ForestCorrelations Finset Matrix
open scoped Classical

namespace Three.MergeAux

theorem phf_sub (S r : M3) (h ka : ℝ) (e₁ e₂ e₃ x₁ x₂ x₃ k : V3) :
    phf S r h ka (e₁, x₁) (e₂, x₂) (e₃, x₃ - k) = phf S r h ka (e₁, x₁) (e₂, x₂) (e₃, x₃) - ka * det3 x₁ x₂ k
      + crossProduct e₁ e₂ ⬝ᵥ (r *ᵥ (S *ᵥ k)) := by
  simp only [phf, det3, Matrix.mulVec_sub, dotProduct_sub]; ring

theorem qf_sub (U S : M3) (hS : S.transpose = S) (e x k : V3) :
    qf U S (e, x - k) (e, x - k) = qf U S (e, x) (e, x) - 2 * (x ⬝ᵥ (S *ᵥ k)) + k ⬝ᵥ (S *ᵥ k) := by
  have := bil_comm hS x k
  simp only [qf, Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct]; linarith

theorem sq_part (C : M3) (hC : C.transpose = C) (x₁ x₂ y₁ y₂ : V3) (c J : ℝ) :
    ((Matrix.vecMulVec x₁ y₂ - Matrix.vecMulVec x₂ y₁ + c • skw ![0, 0, J]) *
      (Matrix.vecMulVec x₁ (C *ᵥ y₂) - Matrix.vecMulVec x₂ (C *ᵥ y₁) + c • (skw ![0, 0, J] * C)).transpose).trace =
    MX 1 C x₁ x₂ y₁ y₂ - 2 * c * (![0, 0, J] ⬝ᵥ (crossProduct x₁ (C *ᵥ y₂) - crossProduct x₂ (C *ᵥ y₁)))
      + c^2 * (J^2 * (C 0 0 + C 1 1)) := by
  have h1 : C 1 0 = C 0 1 := congrFun (congrFun hC 0) 1
  have h2 : C 2 0 = C 0 2 := congrFun (congrFun hC 0) 2
  have h3 : C 2 1 = C 1 2 := congrFun (congrFun hC 1) 2
  simp only [MX, skw, cross_apply, dotProduct, Matrix.mulVec, Fin.sum_univ_three, Matrix.transpose_apply, Matrix.trace_fin_three,
    Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.vecMulVec_apply, h1, h2, h3]
  simp
  ring

theorem cof_mul_self {rho : M3} (h : rho.transpose = rho) : cof rho * rho = rho.det • 1 := by
  rw [cof, Matrix.adjugate_transpose, h, Matrix.adjugate_mul]

theorem cof_symm {rho : M3} (h : rho.transpose = rho) : (cof rho).transpose = cof rho := by
  rw [cof, Matrix.transpose_transpose, Matrix.adjugate_transpose, h]

theorem vmv_mul (a b : V3) (M : M3) : Matrix.vecMulVec a b * M = Matrix.vecMulVec a (M.transpose *ᵥ b) := by
  rw [Matrix.vecMulVec_mul, Matrix.mulVec_transpose]

/-- The square `tr(Z C⁻¹ Zᵀ)` written out. -/
theorem SQ_eq {rho : M3} (h : rho.transpose = rho) (hd : rho.det ≠ 0) (x₁ x₂ y₁ y₂ : V3) (c J : ℝ) :
    let C := cof rho; let j : V3 := ![0, 0, J]
    let Z := Matrix.vecMulVec x₁ (C *ᵥ y₂) - Matrix.vecMulVec x₂ (C *ᵥ y₁) + c • (skw j * C)
    (rho.det)⁻¹ * (Z * rho * Z.transpose).trace = MX 1 C x₁ x₂ y₁ y₂
      - 2 * c * (j ⬝ᵥ (crossProduct x₁ (C *ᵥ y₂) - crossProduct x₂ (C *ᵥ y₁))) + c^2 * (j ⬝ᵥ ((rho * S2of rho) *ᵥ j)) := by
  intro C j Z
  have hC : C.transpose = C := cof_symm h
  have hr : ∀ y : V3, rho *ᵥ (C *ᵥ y) = rho.det • y := by
    intro y
    have : rho * C = rho.det • 1 := by
      have := congrArg Matrix.transpose (cof_mul_self h)
      rwa [Matrix.transpose_mul, h, cof_symm h, Matrix.transpose_smul, Matrix.transpose_one] at this
    rw [Matrix.mulVec_mulVec, this, Matrix.smul_mulVec, Matrix.one_mulVec]
  have e : Z * rho = rho.det • (Matrix.vecMulVec x₁ y₂ - Matrix.vecMulVec x₂ y₁ + c • skw j) := by
    show (Matrix.vecMulVec x₁ (C *ᵥ y₂) - Matrix.vecMulVec x₂ (C *ᵥ y₁) + c • (skw j * C)) * rho = _
    rw [Matrix.add_mul, Matrix.sub_mul, vmv_mul, vmv_mul, h, hr, hr, Matrix.smul_mul, Matrix.mul_assoc, cof_mul_self h,
      Matrix.vecMulVec_smul, Matrix.vecMulVec_smul, Matrix.mul_smul, Matrix.mul_one, smul_add, smul_sub, smul_comm c]
  rw [e, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hd, one_mul, Lam_eq h]
  exact sq_part C hC x₁ x₂ y₁ y₂ c J

/-- The remaining terms, part of `I(N)`. -/
theorem I_part {rho : M3} (h : rho.transpose = rho) (x₁ x₂ v₁ v₂ w : V3) :
    key_I rho (Matrix.vecMulVec x₁ v₂ - Matrix.vecMulVec x₂ v₁ + skw w) =
      MX 1 (S2of rho) x₁ x₂ v₁ v₂ - 2 * det3 x₁ x₂ (rho *ᵥ crossProduct v₁ v₂) + w ⬝ᵥ (S2of rho *ᵥ w)
      - 2 * (w ⬝ᵥ (crossProduct (rho *ᵥ x₁) v₂ - crossProduct (rho *ᵥ x₂) v₁)) := by
  have h1 : rho 1 0 = rho 0 1 := congrFun (congrFun h 0) 1
  have h2 : rho 2 0 = rho 0 2 := congrFun (congrFun h 0) 2
  have h3 : rho 2 1 = rho 1 2 := congrFun (congrFun h 1) 2
  simp only [key_I, ip, S2of, det3, cof, Matrix.adjugate_fin_three, MX, skw, cross_apply, dotProduct, Matrix.mulVec, Fin.sum_univ_three, Matrix.transpose_apply, Matrix.trace_fin_three,
    Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.one_apply, h1, h2, h3]
  simp
  ring

theorem tr_part (x₁ x₂ v₁ v₂ w a b : V3) :
    let N := Matrix.vecMulVec x₁ v₂ - Matrix.vecMulVec x₂ v₁ + skw w
    let Y := Matrix.vecMulVec a v₂ - Matrix.vecMulVec b v₁
    N.trace * Y.trace - (N * Y).trace = crossProduct v₁ v₂ ⬝ᵥ (crossProduct x₁ b - crossProduct x₂ a)
      - w ⬝ᵥ (crossProduct a v₂ - crossProduct b v₁) := by
  intro N Y
  simp only [N, Y, skw, cross_apply, dotProduct, Fin.sum_univ_three, Matrix.trace_fin_three,
    Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.vecMulVec_apply]
  simp
  ring

theorem cof_two (a b v₁ v₂ : V3) : cof (Matrix.vecMulVec a v₂ - Matrix.vecMulVec b v₁) = Matrix.vecMulVec (crossProduct a b) (crossProduct v₁ v₂) := by
  ext i k
  fin_cases i <;> fin_cases k <;>
    simp [cof, Matrix.adjugate_fin_three, Matrix.vecMulVec_apply, cross_apply] <;> ring

theorem ip_two (C : M3) (a b : V3) : ip C (Matrix.vecMulVec a b) = a ⬝ᵥ (C *ᵥ b) := by
  simp only [ip, dotProduct, Matrix.mulVec, Fin.sum_univ_three, Matrix.trace_fin_three, Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.transpose_apply]
  ring

theorem cross_cof {rho : M3} (h : rho.transpose = rho) (a b : V3) :
    crossProduct (cof rho *ᵥ a) (cof rho *ᵥ b) = rho.det • (rho *ᵥ crossProduct a b) := by
  have h1 : rho 1 0 = rho 0 1 := congrFun (congrFun h 0) 1
  have h2 : rho 2 0 = rho 0 2 := congrFun (congrFun h 0) 2
  have h3 : rho 2 1 = rho 1 2 := congrFun (congrFun h 1) 2
  funext i
  fin_cases i <;>
    simp [cof, Matrix.adjugate_fin_three, cross_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.det_fin_three, h1, h2, h3] <;> ring

theorem tr_two (M : M3) (hM : M.transpose = M) (C : M3) (hC : C.transpose = C) (y₁ y₂ v₁ v₂ : V3) :
    ((Matrix.vecMulVec (C *ᵥ y₁) v₂ - Matrix.vecMulVec (C *ᵥ y₂) v₁).transpose *
      (Matrix.vecMulVec y₁ v₂ - Matrix.vecMulVec y₂ v₁) * M).trace = MX C M y₁ y₂ v₁ v₂ := by
  have h1 : M 1 0 = M 0 1 := congrFun (congrFun hM 0) 1
  have h2 : M 2 0 = M 0 2 := congrFun (congrFun hM 0) 2
  have h3 : M 2 1 = M 1 2 := congrFun (congrFun hM 1) 2
  have e := bil_comm hC y₂ y₁
  unfold MX
  generalize C *ᵥ y₁ = a at *
  generalize C *ᵥ y₂ = b at *
  have e' : (y₁ ⬝ᵥ b) = y₁ 0 * b 0 + y₁ 1 * b 1 + y₁ 2 * b 2 := by simp [dotProduct, Fin.sum_univ_three]
  have e'' : (y₂ ⬝ᵥ a) = y₂ 0 * a 0 + y₂ 1 * a 1 + y₂ 2 * a 2 := by simp [dotProduct, Fin.sum_univ_three]
  rw [e', e''] at e
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, Matrix.transpose_apply, Matrix.trace_fin_three,
    Matrix.sub_apply, Matrix.mul_apply, Matrix.vecMulVec_apply, h1, h2, h3]
  linear_combination (-(v₁ 0 * (M 0 0 * v₂ 0 + M 0 1 * v₂ 1 + M 0 2 * v₂ 2) + v₁ 1 * (M 0 1 * v₂ 0 + M 1 1 * v₂ 1 + M 1 2 * v₂ 2)
    + v₁ 2 * (M 0 2 * v₂ 0 + M 1 2 * v₂ 1 + M 2 2 * v₂ 2))) * e

/-- The remaining terms, part of `J(Y)`. -/
theorem J_part {rho : M3} (h : rho.transpose = rho) (hd : rho.det ≠ 0) (y₁ y₂ v₁ v₂ : V3) :
    key_J rho (Matrix.vecMulVec (cof rho *ᵥ y₁) v₂ - Matrix.vecMulVec (cof rho *ᵥ y₂) v₁) =
      MX (cof rho) (S2of rho) y₁ y₂ v₁ v₂ - 2 * (rho.det * (crossProduct y₁ y₂ ⬝ᵥ crossProduct v₁ v₂)) := by
  have hC := cof_symm h
  have hrC : rho * cof rho = rho.det • 1 := by
    have := congrArg Matrix.transpose (cof_mul_self h)
    rwa [Matrix.transpose_mul, h, hC, Matrix.transpose_smul, Matrix.transpose_one] at this
  have hr : ∀ y : V3, rho *ᵥ (cof rho *ᵥ y) = rho.det • y := by
    intro y; rw [Matrix.mulVec_mulVec, hrC, Matrix.smul_mulVec, Matrix.one_mulVec]
  have hM : (S2of rho).transpose = S2of rho := by
    rw [S2of, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one, h]
  have e1 : rho * (Matrix.vecMulVec (cof rho *ᵥ y₁) v₂ - Matrix.vecMulVec (cof rho *ᵥ y₂) v₁) =
      rho.det • (Matrix.vecMulVec y₁ v₂ - Matrix.vecMulVec y₂ v₁) := by
    rw [Matrix.mul_sub, Matrix.mul_vecMulVec, Matrix.mul_vecMulVec, hr, hr, Matrix.smul_vecMulVec, Matrix.smul_vecMulVec, smul_sub]
  have e2 : ip (cof rho) (cof (Matrix.vecMulVec (cof rho *ᵥ y₁) v₂ - Matrix.vecMulVec (cof rho *ᵥ y₂) v₁)) =
      rho.det * (rho.det * (crossProduct y₁ y₂ ⬝ᵥ crossProduct v₁ v₂)) := by
    rw [cof_two, ip_two, cross_cof h, smul_dotProduct, bil_comm hC, dotProduct_comm, smul_eq_mul]
    congr 1
    rw [Matrix.mulVec_mulVec, cof_mul_self h, Matrix.smul_mulVec, Matrix.one_mulVec, smul_dotProduct, smul_eq_mul]
  unfold key_J
  rw [Matrix.mul_assoc _ rho, e1, e2, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, tr_two _ hM _ hC, smul_eq_mul]
  field_simp

end Three.MergeAux
