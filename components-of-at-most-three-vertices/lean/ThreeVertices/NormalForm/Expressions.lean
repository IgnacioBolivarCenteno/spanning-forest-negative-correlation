import ThreeVertices.GluingStatements
import Criterion.TopCoefficient

/-!
# `Phi` in the coordinates of the normal form, as polynomial expressions

`FG` is `det B * Psi` (step 3 of `README.md`) written out with few multiplications, in the coordinates
`y_i = -(omega + f_i)`, `l_i = t_i + f_i`, `a = omega - t_0`, `w_i = a_0i`, `u_i = a_jk`.
-/

open KGW KGW.PS

namespace Three.NF
set_option maxRecDepth 100000

instance : Add Ex := ⟨Ex.add⟩
instance : Mul Ex := ⟨Ex.mul⟩

theorem r_add (v : ℕ → ℝ) (a b : Ex) : (a + b).r v = a.r v + b.r v := rfl
theorem r_mul (v : ℕ → ℝ) (a b : Ex) : (a * b).r v = a.r v * b.r v := rfl

def FG {α : Type} [Add α] [Mul α] (m y1 y2 y3 l1 l2 l3 a w1 w2 w3 u1 u2 u3 one two : α) : α :=
  let al := one + (w1 + (w2 + w3))
  let al1 := al + one
  let B1 := w1 + m * (l2 + l3)
  let B2 := w2 + m * (l1 + l3)
  let B3 := w3 + m * (l1 + l2)
  let de := B1 * (B2 * B3 + m * (l1 * l1)) + (m * (l3 * (l3 * B3 + m * (l1 * l2))) + l2 * (l3 * l1 + m * (B2 * l2)))
  let N1 := w1 * (one + (w2 + w3)) + m * (al * (l2 + l3))
  let N2 := w2 * (one + (w1 + w3)) + m * (al * (l1 + l3))
  let N3 := w3 * (one + (w1 + w2)) + m * (al * (l1 + l2))
  let M1 := al * l1 + m * (w2 * w3)
  let M2 := al * l2 + m * (w1 * w3)
  let M3 := al * l3 + m * (w1 * w2)
  let n1 := N1 * y1 + (M3 * y2 + M2 * y3)
  let n2 := M3 * y1 + (N2 * y2 + M1 * y3)
  let n3 := M2 * y1 + (M1 * y2 + N3 * y3)
  let q := y1 * n1 + (y2 * n2 + y3 * n3)
  let e1 := l1 * n1
  let e2 := l2 * n2
  let e3 := l3 * n3
  let V1 := q + (two * e1 + l1 * l1 * N1)
  let V2 := q + (two * e2 + l2 * l2 * N2)
  let V3 := q + (two * e3 + l3 * l3 * N3)
  let U1 := q + (e2 + (e3 + l2 * l3 * M1))
  let U2 := q + (e1 + (e3 + l1 * l3 * M2))
  let U3 := q + (e1 + (e2 + l1 * l2 * M3))
  let A1 := u1 + (a + (y2 + (y3 + m * (l1 + y1))))
  let A2 := u2 + (a + (y1 + (y3 + m * (l2 + y2))))
  let A3 := u3 + (a + (y1 + (y2 + m * (l3 + y3))))
  let x1 := a + y1
  let x2 := a + y2
  let x3 := a + y3
  let c11 := A2 * A3 + m * (x1 * x1)
  let c22 := A1 * A3 + m * (x2 * x2)
  let c33 := A1 * A2 + m * (x3 * x3)
  let c12 := x1 * x2 + m * (x3 * A3)
  let c13 := x3 * x1 + m * (A2 * x2)
  let c23 := x3 * x2 + m * (A1 * x1)
  let dA := A1 * c11 + (x3 * c12 + x2 * c13)
  let C1 := l2 * l3 + (y2 * l3 + y3 * l2)
  let C2 := l1 * l3 + (y1 * l3 + y3 * l1)
  let C3 := l1 * l2 + (y1 * l2 + y2 * l1)
  let g1 := C1 + m * (y1 * (l2 + l3))
  let g2 := C2 + m * (y2 * (l1 + l3))
  let g3 := C3 + m * (y3 * (l1 + l2))
  let dd := l1 * C1 + y1 * (l2 * l3)
  let Ag1 := A1 * g1 + (x3 * g2 + x2 * g3)
  let Ag2 := x3 * g1 + (A2 * g2 + x1 * g3)
  let Ag3 := x2 * g1 + (x1 * g2 + A3 * g3)
  let gAg := g1 * Ag1 + (g2 * Ag2 + g3 * Ag3)
  let k1 := A1 * C1 + m * (x3 * (y2 * l3) + x2 * (y3 * l2))
  let k2 := A2 * C2 + m * (x3 * (y1 * l3) + x1 * (y3 * l1))
  let k3 := A3 * C3 + m * (x2 * (y1 * l2) + x1 * (y2 * l1))
  let AL := al * (y1 * k1 + (y2 * k2 + y3 * k3)) + m * (w1 * (y1 * Ag1) + (w2 * (y2 * Ag2) + w3 * (y3 * Ag3)))
  let YNY := A1 * (y1 * y1 * N1) + (A2 * (y2 * y2 * N2) + (A3 * (y3 * y3 * N3) + two * (x1 * (y2 * y3 * M1) + (x2 * (y1 * y3 * M2) + x3 * (y1 * y2 * M3)))))
  let cV := c11 * V1 + (c22 * V2 + (c33 * V3 + two * (c12 * U3 + (c13 * U2 + c23 * U1))))
  let h := y1 * (y2 * y3) * (one + two * (l1 + (l2 + l3))) + m * (y1 * y1 * (y2 * l2 + y3 * l3) + (y2 * y2 * (y1 * l1 + y3 * l3) + (y3 * y3 * (y1 * l1 + y2 * l2) + (y1 * y2 * (l1 * l2) + (y1 * y3 * (l1 * l3) + y2 * y3 * (l2 * l3))))))
  let r := al1 * dd + (q + (y1 * (l1 * N1) + (y2 * (l2 * N2) + y3 * (l3 * N3))))
  de * (dA + m * (a * a)) + (m * cV + (al1 * gAg + (m * (two * AL) + (m * YNY + (two * (a * r) + two * (al * h))))))

theorem FG_r (v : ℕ → ℝ) (m y1 y2 y3 l1 l2 l3 a w1 w2 w3 u1 u2 u3 one two : Ex) : (FG m y1 y2 y3 l1 l2 l3 a w1 w2 w3 u1 u2 u3 one two).r v = FG (m.r v) (y1.r v) (y2.r v) (y3.r v) (l1.r v) (l2.r v) (l3.r v) (a.r v) (w1.r v) (w2.r v) (w3.r v) (u1.r v) (u2.r v) (u3.r v) (one.r v) (two.r v) := by
  rfl

def eW0 (c : Ex) (T : TE) : TE :=
  ⟨T.a0 + c * (T.a5 + (T.a6 + (T.a8 + T.a9))), T.a1 + c * (T.a7 + T.a10), T.a2 + c * (T.a11 + T.a12), T.a3 + c * T.a13, T.a4 + c * T.a14, T.a5, T.a6, T.a7, T.a8, T.a9, T.a10, T.a11, T.a12, T.a13, T.a14⟩

theorem evT_eW0 (v : ℕ → ℝ) (c : Ex) (T : TE) : evT v (eW0 c T) = ed0 (c.r v) (evT v T) := by
  simp only [evT, eW0, ed0, r_add, r_mul, Matrix.cons_val]
  repeat refine congrArg₂ Matrix.vecCons (by ring) ?_
  rfl

def eW1 (c : Ex) (T : TE) : TE :=
  ⟨T.a0 + c * (T.a2 + (T.a3 + (T.a8 + T.a9))), T.a1 + c * (T.a4 + T.a10), T.a2, T.a3, T.a4, T.a5 + c * (T.a11 + T.a13), T.a6 + c * T.a12, T.a7 + c * T.a14, T.a8, T.a9, T.a10, T.a11, T.a12, T.a13, T.a14⟩

theorem evT_eW1 (v : ℕ → ℝ) (c : Ex) (T : TE) : evT v (eW1 c T) = ed1 (c.r v) (evT v T) := by
  simp only [evT, eW1, ed1, r_add, r_mul, Matrix.cons_val]
  repeat refine congrArg₂ Matrix.vecCons (by ring) ?_
  rfl

def eW2 (c : Ex) (T : TE) : TE :=
  ⟨T.a0 + c * (T.a1 + (T.a3 + (T.a6 + T.a9))), T.a1, T.a2 + c * (T.a4 + T.a12), T.a3, T.a4, T.a5 + c * (T.a7 + T.a13), T.a6, T.a7, T.a8 + c * T.a10, T.a9, T.a10, T.a11 + c * T.a14, T.a12, T.a13, T.a14⟩

theorem evT_eW2 (v : ℕ → ℝ) (c : Ex) (T : TE) : evT v (eW2 c T) = ed2 (c.r v) (evT v T) := by
  simp only [evT, eW2, ed2, r_add, r_mul, Matrix.cons_val]
  repeat refine congrArg₂ Matrix.vecCons (by ring) ?_
  rfl

def eW3 (c : Ex) (T : TE) : TE :=
  ⟨T.a0 + c * (T.a2 + (T.a3 + (T.a5 + T.a6))), T.a1 + c * (T.a4 + T.a7), T.a2, T.a3, T.a4, T.a5, T.a6, T.a7, T.a8 + c * T.a11, T.a9 + c * (T.a12 + T.a13), T.a10 + c * T.a14, T.a11, T.a12, T.a13, T.a14⟩

theorem evT_eW3 (v : ℕ → ℝ) (c : Ex) (T : TE) : evT v (eW3 c T) = ed3 (c.r v) (evT v T) := by
  simp only [evT, eW3, ed3, r_add, r_mul, Matrix.cons_val]
  repeat refine congrArg₂ Matrix.vecCons (by ring) ?_
  rfl

def eW4 (c : Ex) (T : TE) : TE :=
  ⟨T.a0 + c * (T.a1 + (T.a3 + (T.a5 + T.a8))), T.a1, T.a2 + c * (T.a4 + T.a11), T.a3, T.a4, T.a5, T.a6 + c * T.a7, T.a7, T.a8, T.a9 + c * (T.a10 + T.a13), T.a10, T.a11, T.a12 + c * T.a14, T.a13, T.a14⟩

theorem evT_eW4 (v : ℕ → ℝ) (c : Ex) (T : TE) : evT v (eW4 c T) = ed4 (c.r v) (evT v T) := by
  simp only [evT, eW4, ed4, r_add, r_mul, Matrix.cons_val]
  repeat refine congrArg₂ Matrix.vecCons (by ring) ?_
  rfl

def eW5 (c : Ex) (T : TE) : TE :=
  ⟨T.a0 + c * (T.a1 + (T.a2 + (T.a6 + T.a8))), T.a1, T.a2, T.a3 + c * T.a4, T.a4, T.a5 + c * (T.a7 + T.a11), T.a6, T.a7, T.a8, T.a9 + c * (T.a10 + T.a12), T.a10, T.a11, T.a12, T.a13 + c * T.a14, T.a14⟩

theorem evT_eW5 (v : ℕ → ℝ) (c : Ex) (T : TE) : evT v (eW5 c T) = ed5 (c.r v) (evT v T) := by
  simp only [evT, eW5, ed5, r_add, r_mul, Matrix.cons_val]
  repeat refine congrArg₂ Matrix.vecCons (by ring) ?_
  rfl

/-- The reduced table with `omega = 0`: variables 0..6 are `l1, l2, l3, a, y1, y2, y3`. -/
def RE : TE :=
  ⟨.con (-1) * (.var 4 + (.var 5 + .var 6)), .var 2 + .var 6, .var 1 + .var 5, .con (-1) * .var 4, .con 0, .var 0 + .var 4,
    .con (-1) * .var 5, .con 0, .con (-1) * .var 6, .con (-1) * .var 3, .con 0, .con 0, .con 0, .con 0, .con 1⟩

/-- Variables 7..12 are `w1, w2, w3, u1, u2, u3`. -/
def TT : TE := eW5 (.var 10) (eW4 (.var 11) (eW3 (.var 12) (eW2 (.var 9) (eW1 (.var 8) (eW0 (.var 7) RE)))))
def FE : Ex := FG (.con (-1)) (.var 4) (.var 5) (.var 6) (.var 0) (.var 1) (.var 2) (.var 3) (.var 7) (.var 8) (.var 9)
  (.var 10) (.var 11) (.var 12) (.con 1) (.con 2)
def EE : Ex := .add (phT TT) (.mul (.con (-4)) FE)

/-- The reduced table in the reals. -/
def Rr (l1 l2 l3 a y1 y2 y3 : ℝ) : Table ℝ :=
  ![-(y1 + y2 + y3), l3 + y3, l2 + y2, -y1, 0, l1 + y1, -y2, 0, -y3, -a, 0, 0, 0, 0, 1]

def pp (l1 l2 l3 a y1 y2 y3 w1 w2 w3 u1 u2 u3 : ℝ) : ℕ → ℝ
  | 0 => l1 | 1 => l2 | 2 => l3 | 3 => a | 4 => y1 | 5 => y2 | 6 => y3
  | 7 => w1 | 8 => w2 | 9 => w3 | 10 => u1 | 11 => u2 | 12 => u3 | _ => 0

theorem evT_RE (l1 l2 l3 a y1 y2 y3 w1 w2 w3 u1 u2 u3 : ℝ) :
    evT (pp l1 l2 l3 a y1 y2 y3 w1 w2 w3 u1 u2 u3) RE = Rr l1 l2 l3 a y1 y2 y3 := by
  simp only [evT, RE, Rr, r_add, r_mul, Ex.r, pp]
  push_cast
  repeat refine congrArg₂ Matrix.vecCons (by ring) ?_
  rfl

theorem phT_r (l1 l2 l3 a y1 y2 y3 w1 w2 w3 u1 u2 u3 : ℝ) :
    (phT TT).r (pp l1 l2 l3 a y1 y2 y3 w1 w2 w3 u1 u2 u3) =
      Fw (Rr l1 l2 l3 a y1 y2 y3) w1 w2 w3 u3 u2 u1 := by
  rw [ev_phT, TT, evT_eW5, evT_eW4, evT_eW3, evT_eW2, evT_eW1, evT_eW0, evT_RE]; rfl

theorem EE_r (l1 l2 l3 a y1 y2 y3 w1 w2 w3 u1 u2 u3 : ℝ) :
    EE.r (pp l1 l2 l3 a y1 y2 y3 w1 w2 w3 u1 u2 u3) =
      Fw (Rr l1 l2 l3 a y1 y2 y3) w1 w2 w3 u3 u2 u1 +
        ((-4 : ℤ) : ℝ) * FE.r (pp l1 l2 l3 a y1 y2 y3 w1 w2 w3 u1 u2 u3) := by
  rw [← phT_r]; rfl

/-- `det B * Psi` in the reals. -/
def FR (l1 l2 l3 a y1 y2 y3 w1 w2 w3 u1 u2 u3 : ℝ) : ℝ := FG (-1) y1 y2 y3 l1 l2 l3 a w1 w2 w3 u1 u2 u3 1 2

theorem FE_r (l1 l2 l3 a y1 y2 y3 w1 w2 w3 u1 u2 u3 : ℝ) :
    FE.r (pp l1 l2 l3 a y1 y2 y3 w1 w2 w3 u1 u2 u3) = FR l1 l2 l3 a y1 y2 y3 w1 w2 w3 u1 u2 u3 := by
  rw [FE, FG_r]
  have e1 : (Ex.con (-1)).r (pp l1 l2 l3 a y1 y2 y3 w1 w2 w3 u1 u2 u3) = -1 := by simp [Ex.r]
  have e2 : (Ex.con 1).r (pp l1 l2 l3 a y1 y2 y3 w1 w2 w3 u1 u2 u3) = 1 := by simp [Ex.r]
  have e3 : (Ex.con 2).r (pp l1 l2 l3 a y1 y2 y3 w1 w2 w3 u1 u2 u3) = 2 := by simp [Ex.r]
  rw [e1, e2, e3]; rfl

/-! ### The kernel test -/

/-- Test points: `m` codes the 0/1 values of `w1, w2, w3, u1, u2, u3`. -/
def pt (b7 b8 b9 b10 b11 b12 : ℕ) : ℕ → ℕ
  | 0 => 2^40 | 1 => 2^218 | 2 => 2^1108 | 3 => 2^5560 | 4 => 2^27820 | 5 => 2^139130 | 6 => 2^695700
  | 7 => b7 | 8 => b8 | 9 => b9 | 10 => b10 | 11 => b11 | 12 => b12 | _ => 0

theorem dg : ∀ i < 13, 7 ≤ i → FE.d i ≤ 1 := by decide +kernel

end Three.NF
