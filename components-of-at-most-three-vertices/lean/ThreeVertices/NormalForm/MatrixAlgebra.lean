import ThreeVertices.NormalForm.Expressions

/-! # Matrix algebra: `det B * Psi` without denominators -/

open KGW KGW.PS Matrix

namespace Three.NF
set_option maxRecDepth 20000

/-! ### General symmetric `B`, any `A, D`, symmetric `Y` -/

def sm (b1 b2 b3 c1 c2 c3 : ℝ) : M3 := !![b1, c3, c2; c3, b2, c1; c2, c1, b3]
def jv : V3 := 1
def Al (B : M3) : ℝ := 1 + jv ⬝ᵥ (B *ᵥ jv)
def Nm (B : M3) : M3 := Al B • B - vecMulVec (B *ᵥ jv) (B *ᵥ jv)
def Lm (B D Y : M3) : M3 := cof D * (Al B • (1 : M3) - vecMulVec jv (B *ᵥ jv)) * Y
def Pm (B D Y : M3) : M3 := Lm B D Y + (Lm B D Y)ᵀ + Y * Nm B * Y
def Gm (D : M3) : M3 := vecMulVec (cof D *ᵥ jv) (cof D *ᵥ jv)
def Vm (B D : M3) : M3 := D * Nm B * Dᵀ
def Km (B D : M3) : M3 := cof D * cof B * (cof D)ᵀ

theorem cof_eq (M : M3) : cof M = !![M 1 1 * M 2 2 - M 1 2 * M 2 1, M 1 2 * M 2 0 - M 1 0 * M 2 2, M 1 0 * M 2 1 - M 1 1 * M 2 0;
    M 0 2 * M 2 1 - M 0 1 * M 2 2, M 0 0 * M 2 2 - M 0 2 * M 2 0, M 0 1 * M 2 0 - M 0 0 * M 2 1;
    M 0 1 * M 1 2 - M 0 2 * M 1 1, M 0 2 * M 1 0 - M 0 0 * M 1 2, M 0 0 * M 1 1 - M 0 1 * M 1 0] := by
  unfold cof; rw [adjugate_fin_three]
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

theorem ip_eq (X Y : M3) : ip X Y = X 0 0 * Y 0 0 + X 0 1 * Y 0 1 + X 0 2 * Y 0 2 + X 1 0 * Y 1 0 + X 1 1 * Y 1 1
    + X 1 2 * Y 1 2 + X 2 0 * Y 2 0 + X 2 1 * Y 2 1 + X 2 2 * Y 2 2 := by
  simp only [ip, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]; ring

theorem Al_sm (b1 b2 b3 c1 c2 c3 : ℝ) : Al (sm b1 b2 b3 c1 c2 c3) = 1 + b1 + b2 + b3 + 2 * (c1 + c2 + c3) := by
  simp [Al, sm, jv, mulVec, dotProduct, Fin.sum_univ_three]; ring
theorem det_sm (b1 b2 b3 c1 c2 c3 : ℝ) : (sm b1 b2 b3 c1 c2 c3).det =
    b1 * b2 * b3 + 2 * c1 * c2 * c3 - b1 * c1 ^ 2 - b2 * c2 ^ 2 - b3 * c3 ^ 2 := by
  simp [sm, det_fin_three]; ring
theorem mv_sm (b1 b2 b3 c1 c2 c3 : ℝ) : sm b1 b2 b3 c1 c2 c3 *ᵥ jv = ![b1 + c3 + c2, c3 + b2 + c1, c2 + c1 + b3] := by
  ext i; fin_cases i <;> simp [sm, jv, mulVec, dotProduct, Fin.sum_univ_three]

theorem S_eq (b1 b2 b3 c1 c2 c3 : ℝ) : let B := sm b1 b2 b3 c1 c2 c3
    cof (B + vecMulVec (B *ᵥ jv) (B *ᵥ jv)) = Al B • cof B - B.det • vecMulVec jv jv := by
  intro B; simp only [B, Al_sm, det_sm, mv_sm, cof_eq]
  ext i j; fin_cases i <;> fin_cases j <;> simp [sm, jv, Matrix.vecMulVec_apply] <;> ring

theorem ka_eq (b1 b2 b3 c1 c2 c3 : ℝ) : let B := sm b1 b2 b3 c1 c2 c3
    (B + vecMulVec (B *ᵥ jv) (B *ᵥ jv)).det = Al B * B.det := by
  intro B; simp only [B, Al_sm, det_sm, mv_sm, det_fin_three]
  simp [sm, Matrix.vecMulVec_apply]; ring

theorem BS_eq (b1 b2 b3 c1 c2 c3 : ℝ) : let B := sm b1 b2 b3 c1 c2 c3
    B * (Al B • cof B - B.det • vecMulVec jv jv) = B.det • (Al B • (1 : M3) - vecMulVec (B *ᵥ jv) jv) := by
  intro B; simp only [B, Al_sm, det_sm, mv_sm, cof_eq]
  ext i j; fin_cases i <;> fin_cases j <;> (simp only [Matrix.mul_apply, Fin.sum_univ_three]; simp [sm, jv, Matrix.vecMulVec_apply, Matrix.of_apply]; try ring)

theorem SB_eq (b1 b2 b3 c1 c2 c3 : ℝ) : let B := sm b1 b2 b3 c1 c2 c3
    (Al B • cof B - B.det • vecMulVec jv jv) * B = B.det • (Al B • (1 : M3) - vecMulVec jv (B *ᵥ jv)) := by
  intro B; simp only [B, Al_sm, det_sm, mv_sm, cof_eq]
  ext i j; fin_cases i <;> fin_cases j <;> (simp only [Matrix.mul_apply, Fin.sum_univ_three]; simp [sm, jv, Matrix.vecMulVec_apply, Matrix.of_apply]; try ring)

theorem cofN_eq (b1 b2 b3 c1 c2 c3 : ℝ) : let B := sm b1 b2 b3 c1 c2 c3
    cof (Nm B) = Al B • (cof B + B.det • vecMulVec jv jv) := by
  intro B; simp only [B, Nm, Al_sm, det_sm, mv_sm, cof_eq]
  ext i j; fin_cases i <;> fin_cases j <;> simp [sm, jv, Matrix.vecMulVec_apply] <;> ring

theorem detN_eq (b1 b2 b3 c1 c2 c3 : ℝ) : let B := sm b1 b2 b3 c1 c2 c3
    (Nm B).det = Al B ^ 2 * B.det := by
  intro B; simp only [B, Nm, Al_sm, det_sm, mv_sm, det_fin_three]
  simp [sm, Matrix.vecMulVec_apply]; ring

theorem trNC (b1 b2 b3 c1 c2 c3 : ℝ) : let B := sm b1 b2 b3 c1 c2 c3
    (Nm B * cof B).trace = B.det * (2 * Al B + 1) := by
  intro B; simp only [B, Nm, Al_sm, det_sm, mv_sm, cof_eq]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_three]; simp [sm, Matrix.vecMulVec_apply, Matrix.of_apply]; try ring

theorem sm_symm (b1 b2 b3 c1 c2 c3 : ℝ) : (sm b1 b2 b3 c1 c2 c3)ᵀ = sm b1 b2 b3 c1 c2 c3 := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

theorem cof_mulT (M : M3) : Mᵀ * cof M = M.det • (1 : M3) := by
  unfold cof; rw [← transpose_mul, adjugate_mul, transpose_smul, transpose_one]
theorem cofT_mul (M : M3) : (cof M)ᵀ * M = M.det • (1 : M3) := by
  unfold cof; rw [transpose_transpose, adjugate_mul]
theorem cof_mul' (M N : M3) : cof (M * N) = cof M * cof N := by
  unfold cof; rw [adjugate_mul_distrib, transpose_mul]
theorem cof_T (M : M3) : cof Mᵀ = (cof M)ᵀ := by
  unfold cof; rw [← adjugate_transpose]

theorem vmv_conj (C : M3) (u : V3) : C * vecMulVec u u * Cᵀ = vecMulVec (C *ᵥ u) (C *ᵥ u) := by
  rw [mul_vecMulVec, vecMulVec_mul, vecMul_transpose]

theorem Nm_symm (b1 b2 b3 c1 c2 c3 : ℝ) : (Nm (sm b1 b2 b3 c1 c2 c3))ᵀ = Nm (sm b1 b2 b3 c1 c2 c3) := by
  unfold Nm; rw [transpose_sub, transpose_smul, sm_symm, transpose_vecMulVec]

/-! ### The four products -/
section
variable {B D Y S : M3} {de : ℝ}

theorem BSB_eq (hSB : S * B = de • (Al B • (1 : M3) - vecMulVec jv (B *ᵥ jv))) : B * S * B = de • Nm B := by
  rw [mul_assoc, hSB, mul_smul_comm, mul_sub, mul_smul_comm, mul_one, mul_vecMulVec]; rfl

theorem XSX (hT : Bᵀ = B) (hBSB : B * S * B = de • Nm B) (i : ℝ) :
    (i • (D * B)) * S * (i • (D * B))ᵀ = (i ^ 2 * de) • Vm B D := by
  have : (i • (D * B)) * S * (i • (D * B))ᵀ = (i ^ 2) • (D * (B * S * B) * Dᵀ) := by
    rw [transpose_smul, transpose_mul, hT]
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc]; congr 1; ring
  rw [this, hBSB, mul_smul_comm, smul_mul_assoc, smul_smul]; rfl

set_option maxHeartbeats 2000000 in
theorem rSr (hT : Bᵀ = B) (hY : Yᵀ = Y) (hS : S = Al B • cof B - de • vecMulVec jv jv)
    (hSB : S * B = de • (Al B • (1 : M3) - vecMulVec jv (B *ᵥ jv)))
    (hBS : B * S = de • (Al B • (1 : M3) - vecMulVec (B *ᵥ jv) jv))
    (hBSB : B * S * B = de • Nm B) (i : ℝ) :
    (i • (cof D + Y * B)) * S * (i • (cof D + Y * B))ᵀ =
      (i ^ 2) • (Al B • Km B D - de • Gm D + de • Pm B D Y) := by
  have e1 : (i • (cof D + Y * B)) * S * (i • (cof D + Y * B))ᵀ = (i ^ 2) • (cof D * S * (cof D)ᵀ
      + cof D * (S * B) * Y + Y * (B * S) * (cof D)ᵀ + Y * (B * S * B) * Y) := by
    rw [transpose_smul, transpose_add, transpose_mul, hT, hY]
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, ← pow_two]
    congr 1
    simp only [add_mul, mul_add, mul_assoc]; abel
  have e2 : cof D * S * (cof D)ᵀ = Al B • Km B D - de • Gm D := by
    rw [hS, mul_sub, sub_mul, mul_smul_comm, mul_smul_comm, smul_mul_assoc, smul_mul_assoc, vmv_conj]; rfl
  have e3 : cof D * (S * B) * Y = de • Lm B D Y := by
    rw [hSB, mul_smul_comm, smul_mul_assoc]; rfl
  have e4 : Y * (B * S) * (cof D)ᵀ = de • (Lm B D Y)ᵀ := by
    rw [hBS, mul_smul_comm, smul_mul_assoc]; refine congrArg (de • ·) ?_
    unfold Lm
    rw [transpose_mul, transpose_mul, transpose_sub, transpose_smul, transpose_one, transpose_vecMulVec, hY, mul_assoc]
  have e5 : Y * (B * S * B) * Y = de • (Y * Nm B * Y) := by
    rw [hBSB, mul_smul_comm, smul_mul_assoc]
  rw [e1, e2, e3, e4, e5]; refine congrArg (i ^ 2 • ·) ?_
  unfold Pm; simp only [smul_add]; abel
end

/-! ### Linearity of `ip`, and the traces -/
theorem ip_add (X Y Z : M3) : ip X (Y + Z) = ip X Y + ip X Z := by simp only [ip_eq, Matrix.add_apply]; ring
theorem ip_sub (X Y Z : M3) : ip X (Y - Z) = ip X Y - ip X Z := by simp only [ip_eq, Matrix.sub_apply]; ring
theorem ip_smul (c : ℝ) (X Y : M3) : ip X (c • Y) = c * ip X Y := by
  simp only [ip_eq, Matrix.smul_apply, smul_eq_mul]; ring
theorem ip_sub' (X Y Z : M3) : ip (X - Y) Z = ip X Z - ip Y Z := by simp only [ip_eq, Matrix.sub_apply]; ring
theorem ip_smul' (c : ℝ) (X Y : M3) : ip (c • X) Y = c * ip X Y := by
  simp only [ip_eq, Matrix.smul_apply, smul_eq_mul]; ring

theorem ipVK (b1 b2 b3 c1 c2 c3 : ℝ) (D : M3) : let B := sm b1 b2 b3 c1 c2 c3
    ip (Vm B D) (Km B D) = D.det ^ 2 * (B.det * (2 * Al B + 1)) := by
  intro B
  have e : (Vm B D)ᵀ * Km B D = D.det • (D * (Nm B * cof B) * (cof D)ᵀ) := by
    unfold Vm Km
    rw [transpose_mul, transpose_mul, transpose_transpose, Nm_symm]
    have : D * (Nm B * Dᵀ) * (cof D * cof B * (cof D)ᵀ) = D * (Nm B * (Dᵀ * cof D) * cof B) * (cof D)ᵀ := by
      simp only [mul_assoc]
    rw [this, cof_mulT, mul_smul_comm, mul_one, smul_mul_assoc, mul_smul_comm, smul_mul_assoc]
  unfold ip
  rw [e, trace_smul, mul_assoc, trace_mul_comm, mul_assoc, cofT_mul, mul_smul_comm, mul_one, trace_smul]
  simp only [smul_eq_mul]
  rw [trNC]; ring

theorem ipXr (b1 b2 b3 c1 c2 c3 : ℝ) (D Y : M3) (i : ℝ) (S : M3) : let B := sm b1 b2 b3 c1 c2 c3
    S * B = B.det • (Al B • (1 : M3) - vecMulVec jv (B *ᵥ jv)) → Sᵀ = S → B * S * B = B.det • Nm B →
    ip ((i • (D * B)) * S) (i • (cof D + Y * B)) =
      i ^ 2 * B.det * (D.det * (2 * Al B + 1) + ip (D * Nm B) Y) := by
  intro B hSB hSs hBSB
  have e0 : ip ((i • (D * B)) * S) (i • (cof D + Y * B)) = i ^ 2 * (ip (D * B * S) (cof D) + ip (D * B * S) (Y * B)) := by
    rw [ip_smul, smul_mul_assoc, ip_smul', ip_add]; ring
  have e1 : ip (D * B * S) (cof D) = D.det * (B.det * (2 * Al B + 1)) := by
    unfold ip
    rw [transpose_mul, transpose_mul, hSs, sm_symm, mul_assoc, mul_assoc, cof_mulT, mul_smul_comm, mul_smul_comm, mul_one,
      trace_smul, hSB, trace_smul, smul_eq_mul, smul_eq_mul]
    congr 2
    simp only [B, Al_sm, mv_sm]
    simp [trace, Fin.sum_univ_three, jv, Matrix.vecMulVec_apply]; ring
  have e2 : ip (D * B * S) (Y * B) = B.det * ip (D * Nm B) Y := by
    unfold ip
    rw [transpose_mul, transpose_mul, hSs, sm_symm, transpose_mul, Nm_symm, ← mul_assoc, trace_mul_comm]
    have : B * (S * (B * Dᵀ) * Y) = B * S * B * Dᵀ * Y := by simp only [mul_assoc]
    rw [this, hBSB, smul_mul_assoc, smul_mul_assoc, trace_smul, smul_eq_mul, mul_assoc]
  rw [e0, e1, e2]; ring

/-- Expansion of `det (A - i V)`. -/
theorem det_sub_smul (A V : M3) (i : ℝ) : (A - i • V).det = A.det - i * ip (cof A) V + i ^ 2 * ip A (cof V) - i ^ 3 * V.det := by
  simp only [ip_eq, cof_eq, det_fin_three, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, cons_val', cons_val_zero, cons_val_one,
    cons_val_two, empty_val', cons_val_fin_one, tail_cons, head_cons, head_fin_const, cons_val]
  ring

/-- The part of `(det B)^2 * Psi` without the matrix `A`. -/
def F1 (a : ℝ) (B D Y : M3) : ℝ := Al B * (Al B + 1) * D.det ^ 2 - ip (Vm B D) (Gm D) + ip (Vm B D) (Pm B D Y)
  + 2 * Al B * (cof D + Y * B).det - (a * B.det + (Al B + 1) * D.det + ip (D * Nm B) Y) ^ 2

set_option maxHeartbeats 2000000 in
theorem gPsi_eq (a : ℝ) (A D Y : M3) (b1 b2 b3 c1 c2 c3 : ℝ) (hY : Yᵀ = Y) : let B := sm b1 b2 b3 c1 c2 c3
    B.det ≠ 0 → B.det * (Dat.gPsi ⟨a, A, B, D, Y⟩ 1) =
      B.det * A.det - ip (cof A) (Vm B D) + ((Al B + 1) * ip A (Gm D) - ip A (Pm B D Y)) + (B.det)⁻¹ * F1 a B D Y := by
  intro B hd
  have hT : Bᵀ = B := sm_symm _ _ _ _ _ _
  have hS : (Dat.mk a A B D Y).gS 1 = Al B • cof B - B.det • vecMulVec jv jv := S_eq b1 b2 b3 c1 c2 c3
  have hka : (Dat.mk a A B D Y).gka 1 = Al B * B.det := ka_eq b1 b2 b3 c1 c2 c3
  have hX : (Dat.mk a A B D Y).gX = (B.det)⁻¹ • (D * B) := rfl
  have hr : (Dat.mk a A B D Y).gr = (B.det)⁻¹ • (cof D + Y * B) := rfl
  generalize hSS : (Dat.mk a A B D Y).gS 1 = S at hS
  have hSB : S * B = B.det • (Al B • (1 : M3) - vecMulVec jv (B *ᵥ jv)) := by rw [hS]; exact SB_eq _ _ _ _ _ _
  have hBS : B * S = B.det • (Al B • (1 : M3) - vecMulVec (B *ᵥ jv) jv) := by rw [hS]; exact BS_eq _ _ _ _ _ _
  have hBSB := BSB_eq hSB
  have hSs : Sᵀ = S := by
    rw [hS, transpose_sub, transpose_smul, transpose_smul, transpose_vecMulVec, ← cof_T, hT]
  have hU : (Dat.mk a A B D Y).gU 1 = A - ((B.det)⁻¹) • Vm B D := by
    unfold Dat.gU; rw [hX, hSS, XSX hT hBSB]; congr 2; field_simp
  have hW := rSr (D := D) hT hY hS hSB hBS hBSB (B.det)⁻¹
  rw [← hr] at hW
  have hh : (Dat.mk a A B D Y).gh 1 = a + (B.det)⁻¹ * ((Al B + 1) * D.det + ip (D * Nm B) Y) := by
    unfold Dat.gh
    rw [hka, hSS, hr, hX, ipXr _ _ _ _ _ _ D Y _ S hSB hSs hBSB, det_smul, det_mul]
    simp only [Fintype.card_fin]; field_simp; ring
  have hdr : (Dat.mk a A B D Y).gr.det = (B.det)⁻¹ ^ 3 * (cof D + Y * B).det := by
    rw [hr, det_smul]; simp only [Fintype.card_fin]
  have hcV : cof (Vm B D) = Al B • (Km B D + B.det • Gm D) := by
    unfold Vm; rw [cof_mul', cof_mul', cof_T, cofN_eq, mul_smul_comm, smul_mul_assoc, mul_add, add_mul, mul_smul_comm,
      smul_mul_assoc, vmv_conj]; rfl
  have hdV : (Vm B D).det = D.det ^ 2 * (Al B ^ 2 * B.det) := by
    unfold Vm; rw [det_mul, det_mul, det_transpose, detN_eq]; ring
  have hVK := ipVK b1 b2 b3 c1 c2 c3 D
  unfold Dat.gPsi PsiF F1
  rw [hSS, hW, hU, hh, hdr, hka, det_sub_smul, hcV, hdV]
  simp only [ip_sub', ip_smul, ip_smul', ip_add, ip_sub]
  rw [hVK]
  generalize ip A (Km B D) = k1
  generalize ip A (Gm D) = k2
  generalize ip A (Pm B D Y) = k3
  generalize ip (Vm B D) (Gm D) = k4
  generalize ip (Vm B D) (Pm B D Y) = k5
  generalize ip (cof A) (Vm B D) = k6
  generalize ip (D * Nm B) Y = k7
  generalize (cof D + Y * B).det = k8
  generalize Al B = al
  generalize D.det = d
  generalize B.det = de at *
  field_simp
  ring

end Three.NF
