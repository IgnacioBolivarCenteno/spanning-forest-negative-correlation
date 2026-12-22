import ThreeVertices.NormalForm.MatrixAlgebra

/-! # `det B * Psi = FG` for the data of a reduced table -/

open KGW KGW.PS Matrix

namespace Three.NF
set_option maxRecDepth 20000

def mD (l1 l2 l3 y1 y2 y3 : ℝ) : M3 := !![-(l1 + y1), -y2, -y3; -y1, -(l2 + y2), -y3; -y1, -y2, -(l3 + y3)]
def mY (y1 y2 y3 : ℝ) : M3 := !![y1, 0, 0; 0, y2, 0; 0, 0, y3]
def mB (l1 l2 l3 w1 w2 w3 : ℝ) : M3 := sm (w1 + -1 * (l2 + l3)) (w2 + -1 * (l1 + l3)) (w3 + -1 * (l1 + l2)) l1 l2 l3

theorem mY_symm (y1 y2 y3 : ℝ) : (mY y1 y2 y3)ᵀ = mY y1 y2 y3 := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

theorem ip_symmT (A L : M3) (h : Aᵀ = A) : ip A Lᵀ = ip A L := by
  unfold ip; rw [h, ← trace_transpose, transpose_mul, transpose_transpose, h, trace_mul_comm]

section
variable (l1 l2 l3 y1 y2 y3 w1 w2 w3 : ℝ)

theorem Al_mB : Al (mB l1 l2 l3 w1 w2 w3) = 1 + (w1 + (w2 + w3)) := by rw [mB, Al_sm]; ring

theorem Nm_mB : Nm (mB l1 l2 l3 w1 w2 w3) =
    sm (w1 * (1 + (w2 + w3)) + -1 * ((1 + (w1 + (w2 + w3))) * (l2 + l3)))
      (w2 * (1 + (w1 + w3)) + -1 * ((1 + (w1 + (w2 + w3))) * (l1 + l3)))
      (w3 * (1 + (w1 + w2)) + -1 * ((1 + (w1 + (w2 + w3))) * (l1 + l2)))
      ((1 + (w1 + (w2 + w3))) * l1 + -1 * (w2 * w3)) ((1 + (w1 + (w2 + w3))) * l2 + -1 * (w1 * w3))
      ((1 + (w1 + (w2 + w3))) * l3 + -1 * (w1 * w2)) := by
  rw [Nm, Al_mB, mB, mv_sm]
  ext i j; fin_cases i <;> fin_cases j <;> simp [sm, Matrix.vecMulVec_apply] <;> ring

theorem cof_mD : cof (mD l1 l2 l3 y1 y2 y3) =
    !![l2 * l3 + (y2 * l3 + y3 * l2), -(y1 * l3), -(y1 * l2);
       -(y2 * l3), l1 * l3 + (y1 * l3 + y3 * l1), -(y2 * l1);
       -(y3 * l2), -(y3 * l1), l1 * l2 + (y1 * l2 + y2 * l1)] := by
  rw [cof_eq]
  ext i j; fin_cases i <;> fin_cases j <;> simp [mD] <;> ring

theorem det_mD : (mD l1 l2 l3 y1 y2 y3).det = -(l1 * (l2 * l3 + (y2 * l3 + y3 * l2)) + y1 * (l2 * l3)) := by
  simp [mD, det_fin_three]; ring

variable (N1 N2 N3 M1 M2 M3 : ℝ)
/-- `V = D N Dᵀ` for any symmetric `N`. -/
theorem V_gen : mD l1 l2 l3 y1 y2 y3 * sm N1 N2 N3 M1 M2 M3 * (mD l1 l2 l3 y1 y2 y3)ᵀ =
    (let n1 := N1 * y1 + (M3 * y2 + M2 * y3)
     let n2 := M3 * y1 + (N2 * y2 + M1 * y3)
     let n3 := M2 * y1 + (M1 * y2 + N3 * y3)
     let q := y1 * n1 + (y2 * n2 + y3 * n3)
     sm (q + (2 * (l1 * n1) + l1 * l1 * N1)) (q + (2 * (l2 * n2) + l2 * l2 * N2)) (q + (2 * (l3 * n3) + l3 * l3 * N3))
      (q + (l2 * n2 + (l3 * n3 + l2 * l3 * M1))) (q + (l1 * n1 + (l3 * n3 + l1 * l3 * M2)))
      (q + (l1 * n1 + (l2 * n2 + l1 * l2 * M3)))) := by
  ext i j; fin_cases i <;> fin_cases j <;> (simp only [Matrix.mul_apply, Fin.sum_univ_three]; simp [sm, mD, Matrix.of_apply]; try ring)

theorem DN_gen : ip (mD l1 l2 l3 y1 y2 y3 * sm N1 N2 N3 M1 M2 M3) (mY y1 y2 y3) =
    (let n1 := N1 * y1 + (M3 * y2 + M2 * y3)
     let n2 := M3 * y1 + (N2 * y2 + M1 * y3)
     let n3 := M2 * y1 + (M1 * y2 + N3 * y3)
     let s := y1 * n1 + (y2 * n2 + y3 * n3) + (y1 * (l1 * N1) + (y2 * (l2 * N2) + y3 * (l3 * N3)))
     (-1 : ℝ) * s) := by
  rw [ip_eq]; simp only [Matrix.mul_apply, Fin.sum_univ_three]; simp [sm, mD, mY, Matrix.of_apply]; try ring

theorem ipcof_gen (A1 A2 A3 x1 x2 x3 V1 V2 V3 U1 U2 U3 : ℝ) :
    ip (cof (sm A1 A2 A3 x1 x2 x3)) (sm V1 V2 V3 U1 U2 U3) =
      (A2 * A3 + -1 * (x1 * x1)) * V1 + ((A1 * A3 + -1 * (x2 * x2)) * V2 + ((A1 * A2 + -1 * (x3 * x3)) * V3
        + 2 * ((x1 * x2 + -1 * (x3 * A3)) * U3 + ((x3 * x1 + -1 * (A2 * x2)) * U2 + (x3 * x2 + -1 * (A1 * x1)) * U1)))) := by
  rw [ip_eq, cof_eq]; simp [sm]; ring

theorem ipG_gen (A1 A2 A3 x1 x2 x3 : ℝ) :
    ip (sm A1 A2 A3 x1 x2 x3) (Gm (mD l1 l2 l3 y1 y2 y3)) =
      (let g1 := l2 * l3 + (y2 * l3 + y3 * l2) + -1 * (y1 * (l2 + l3))
       let g2 := l1 * l3 + (y1 * l3 + y3 * l1) + -1 * (y2 * (l1 + l3))
       let g3 := l1 * l2 + (y1 * l2 + y2 * l1) + -1 * (y3 * (l1 + l2))
       g1 * (A1 * g1 + (x3 * g2 + x2 * g3)) + (g2 * (x3 * g1 + (A2 * g2 + x1 * g3)) + g3 * (x2 * g1 + (x1 * g2 + A3 * g3)))) := by
  rw [ip_eq, Gm, cof_mD]; simp [sm, Matrix.vecMulVec_apply, jv, mulVec, dotProduct, Fin.sum_univ_three]; ring

theorem ipL_gen (A1 A2 A3 x1 x2 x3 : ℝ) :
    ip (sm A1 A2 A3 x1 x2 x3) (Lm (mB l1 l2 l3 w1 w2 w3) (mD l1 l2 l3 y1 y2 y3) (mY y1 y2 y3)) =
      (let g1 := l2 * l3 + (y2 * l3 + y3 * l2) + -1 * (y1 * (l2 + l3))
       let g2 := l1 * l3 + (y1 * l3 + y3 * l1) + -1 * (y2 * (l1 + l3))
       let g3 := l1 * l2 + (y1 * l2 + y2 * l1) + -1 * (y3 * (l1 + l2))
       let k1 := A1 * (l2 * l3 + (y2 * l3 + y3 * l2)) + -1 * (x3 * (y2 * l3) + x2 * (y3 * l2))
       let k2 := A2 * (l1 * l3 + (y1 * l3 + y3 * l1)) + -1 * (x3 * (y1 * l3) + x1 * (y3 * l1))
       let k3 := A3 * (l1 * l2 + (y1 * l2 + y2 * l1)) + -1 * (x2 * (y1 * l2) + x1 * (y2 * l1))
       (1 + (w1 + (w2 + w3))) * (y1 * k1 + (y2 * k2 + y3 * k3)) + -1 * (w1 * (y1 * (A1 * g1 + (x3 * g2 + x2 * g3)))
         + (w2 * (y2 * (x3 * g1 + (A2 * g2 + x1 * g3))) + w3 * (y3 * (x2 * g1 + (x1 * g2 + A3 * g3)))))) := by
  rw [Lm, Al_mB, mB, mv_sm, cof_mD, ip_eq]
  generalize 1 + (w1 + (w2 + w3)) = al
  simp only [Matrix.mul_apply, Fin.sum_univ_three]; simp [sm, mY, Matrix.vecMulVec_apply, jv, Matrix.of_apply]; try ring

theorem ipY_gen (A1 A2 A3 x1 x2 x3 : ℝ) :
    ip (sm A1 A2 A3 x1 x2 x3) (mY y1 y2 y3 * sm N1 N2 N3 M1 M2 M3 * mY y1 y2 y3) =
      A1 * (y1 * y1 * N1) + (A2 * (y2 * y2 * N2) + (A3 * (y3 * y3 * N3) + 2 * (x1 * (y2 * y3 * M1)
        + (x2 * (y1 * y3 * M2) + x3 * (y1 * y2 * M3))))) := by
  rw [ip_eq]; simp only [Matrix.mul_apply, Fin.sum_univ_three]; simp [sm, mY, Matrix.of_apply]; try ring

/-- The polynomial `h`. -/
def hh : ℝ := y1 * (y2 * y3) * (1 + 2 * (l1 + (l2 + l3))) + -1 * (y1 * y1 * (y2 * l2 + y3 * l3)
  + (y2 * y2 * (y1 * l1 + y3 * l3) + (y3 * y3 * (y1 * l1 + y2 * l2) + (y1 * y2 * (l1 * l2) + (y1 * y3 * (l1 * l3)
  + y2 * y3 * (l2 * l3))))))

/-- The division by `det B`. -/
theorem det_cDYB (b1 b2 b3 : ℝ) : (cof (mD l1 l2 l3 y1 y2 y3) + mY y1 y2 y3 * sm b1 b2 b3 l1 l2 l3).det =
    (let c1 := l2 * l3 + (y2 * l3 + y3 * l2) + y1 * b1
     let c2 := l1 * l3 + (y1 * l3 + y3 * l1) + y2 * b2
     let c3 := l1 * l2 + (y1 * l2 + y2 * l1) + y3 * b3
     c1 * (c2 * c3)) := by
  have e : cof (mD l1 l2 l3 y1 y2 y3) + mY y1 y2 y3 * sm b1 b2 b3 l1 l2 l3 =
      !![l2 * l3 + (y2 * l3 + y3 * l2) + y1 * b1, 0, 0; 0, l1 * l3 + (y1 * l3 + y3 * l1) + y2 * b2, 0;
         0, 0, l1 * l2 + (y1 * l2 + y2 * l1) + y3 * b3] := by
    rw [cof_mD]
    ext i j; fin_cases i <;> fin_cases j <;> simp [sm, mY, Matrix.vecMul, dotProduct, Fin.sum_univ_three]
  rw [e, det_fin_three]; simp; ring

set_option maxHeartbeats 8000000 in
theorem div_core : let B := mB l1 l2 l3 w1 w2 w3; let D := mD l1 l2 l3 y1 y2 y3; let Y := mY y1 y2 y3
    Al B * (Al B + 1) * D.det ^ 2 - ip (Vm B D) (Gm D) + ip (Vm B D) (Pm B D Y) + 2 * Al B * (cof D + Y * B).det
      - ((Al B + 1) * D.det + ip (D * Nm B) Y) ^ 2 = B.det * (2 * (Al B * hh l1 l2 l3 y1 y2 y3)) := by
  intro B D Y
  have hVs : (Vm B D)ᵀ = Vm B D := by
    simp only [Vm, B, D, Nm_mB, V_gen]; exact sm_symm _ _ _ _ _ _
  have hP : ip (Vm B D) (Pm B D Y) = 2 * ip (Vm B D) (Lm B D Y) + ip (Vm B D) (Y * Nm B * Y) := by
    unfold Pm; rw [ip_add, ip_add, ip_symmT _ _ hVs]; ring
  have hR : (cof D + Y * B).det = _ := det_cDYB l1 l2 l3 y1 y2 y3 _ _ _
  rw [hP, hR]
  simp only [Vm, B, D, Y]
  rw [Nm_mB, V_gen, DN_gen]
  simp only []
  rw [ipG_gen, ipL_gen, ipY_gen, Al_mB, det_mD, mB, det_sm]
  simp only [hh]
  ring

theorem F1_eq (a : ℝ) : let B := mB l1 l2 l3 w1 w2 w3; let D := mD l1 l2 l3 y1 y2 y3; let Y := mY y1 y2 y3
    F1 a B D Y = B.det * (-(B.det * a ^ 2) - 2 * a * ((Al B + 1) * D.det + ip (D * Nm B) Y)
      + 2 * (Al B * hh l1 l2 l3 y1 y2 y3)) := by
  intro B D Y
  have h := div_core l1 l2 l3 y1 y2 y3 w1 w2 w3
  simp only at h
  unfold F1
  linear_combination h

theorem FR_eq (a u1 u2 u3 : ℝ) : let B := mB l1 l2 l3 w1 w2 w3; let D := mD l1 l2 l3 y1 y2 y3; let Y := mY y1 y2 y3
    let A := sm (u1 + (a + (y2 + (y3 + -1 * (l1 + y1))))) (u2 + (a + (y1 + (y3 + -1 * (l2 + y2)))))
      (u3 + (a + (y1 + (y2 + -1 * (l3 + y3))))) (a + y1) (a + y2) (a + y3)
    FR l1 l2 l3 a y1 y2 y3 w1 w2 w3 u1 u2 u3 =
      B.det * A.det - ip (cof A) (Vm B D) + ((Al B + 1) * ip A (Gm D) - ip A (Pm B D Y))
      + (-(B.det * a ^ 2) - 2 * a * ((Al B + 1) * D.det + ip (D * Nm B) Y) + 2 * (Al B * hh l1 l2 l3 y1 y2 y3)) := by
  intro B D Y A
  have hAs : Aᵀ = A := sm_symm _ _ _ _ _ _
  have hP : ip A (Pm B D Y) = 2 * ip A (Lm B D Y) + ip A (Y * Nm B * Y) := by
    unfold Pm; rw [ip_add, ip_add, ip_symmT _ _ hAs]; ring
  rw [hP]
  unfold Vm
  simp only [A, B, D, Y]
  rw [Nm_mB, V_gen, DN_gen, ipG_gen, ipL_gen, ipY_gen, Al_mB, det_mD]
  simp only []
  rw [ipcof_gen, mB, det_sm, det_sm]
  simp only [FR, FG, hh]
  generalize w1 * (1 + (w2 + w3)) + -1 * ((1 + (w1 + (w2 + w3))) * (l2 + l3)) = N1
  generalize w2 * (1 + (w1 + w3)) + -1 * ((1 + (w1 + (w2 + w3))) * (l1 + l3)) = N2
  generalize w3 * (1 + (w1 + w2)) + -1 * ((1 + (w1 + (w2 + w3))) * (l1 + l2)) = N3
  generalize (1 + (w1 + (w2 + w3))) * l1 + -1 * (w2 * w3) = M1
  generalize (1 + (w1 + (w2 + w3))) * l2 + -1 * (w1 * w3) = M2
  generalize (1 + (w1 + (w2 + w3))) * l3 + -1 * (w1 * w2) = M3
  generalize 1 + (w1 + (w2 + w3)) = al
  generalize w1 + -1 * (l2 + l3) = B1
  generalize w2 + -1 * (l1 + l3) = B2
  generalize w3 + -1 * (l1 + l2) = B3
  generalize u1 + (a + (y2 + (y3 + -1 * (l1 + y1)))) = A1
  generalize u2 + (a + (y1 + (y3 + -1 * (l2 + y2)))) = A2
  generalize u3 + (a + (y1 + (y2 + -1 * (l3 + y3)))) = A3
  generalize a + y1 = x1
  generalize a + y2 = x2
  generalize a + y3 = x3
  ring
end

/-- The identity of this file for reduced data. -/
theorem psi_FR (l1 l2 l3 a y1 y2 y3 w1 w2 w3 u1 u2 u3 : ℝ) : (mB l1 l2 l3 w1 w2 w3).det ≠ 0 →
    (mB l1 l2 l3 w1 w2 w3).det * (Dat.gPsi ⟨a, sm (u1 + (a + (y2 + (y3 + -1 * (l1 + y1))))) (u2 + (a + (y1 + (y3 + -1 * (l2 + y2)))))
      (u3 + (a + (y1 + (y2 + -1 * (l3 + y3))))) (a + y1) (a + y2) (a + y3), mB l1 l2 l3 w1 w2 w3, mD l1 l2 l3 y1 y2 y3,
      mY y1 y2 y3⟩ 1) = FR l1 l2 l3 a y1 y2 y3 w1 w2 w3 u1 u2 u3 := by
  intro hd
  have e := FR_eq l1 l2 l3 y1 y2 y3 w1 w2 w3 a u1 u2 u3
  have f := F1_eq l1 l2 l3 y1 y2 y3 w1 w2 w3 a
  simp only at e f
  refine (gPsi_eq a (sm (u1 + (a + (y2 + (y3 + -1 * (l1 + y1))))) (u2 + (a + (y1 + (y3 + -1 * (l2 + y2)))))
      (u3 + (a + (y1 + (y2 + -1 * (l3 + y3))))) (a + y1) (a + y2) (a + y3)) (mD l1 l2 l3 y1 y2 y3) (mY y1 y2 y3)
      (w1 + -1 * (l2 + l3)) (w2 + -1 * (l1 + l3)) (w3 + -1 * (l1 + l2)) l1 l2 l3 (mY_symm _ _ _) hd).trans ?_
  change (mB l1 l2 l3 w1 w2 w3).det * _ - ip _ (Vm (mB l1 l2 l3 w1 w2 w3) _)
    + ((Al (mB l1 l2 l3 w1 w2 w3) + 1) * _ - ip _ (Pm (mB l1 l2 l3 w1 w2 w3) _ _))
    + ((mB l1 l2 l3 w1 w2 w3).det)⁻¹ * F1 a (mB l1 l2 l3 w1 w2 w3) _ _ = _
  rw [e, f, inv_mul_cancel_left₀ hd]

end Three.NF
