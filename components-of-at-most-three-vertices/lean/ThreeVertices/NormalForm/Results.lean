import ThreeVertices.CubeStatements
import ThreeVertices.GluingStatements
import ThreeVertices.TableProduct
import ThreeVertices.NormalForm.ReducedData
import ThreeVertices.NormalForm.Quintic
import ThreeVertices.NormalForm.DataAdd

/-! # The normal form (Proposition 3.1, step 3 of `README.md`) -/

open KGW KGW.PS ForestCorrelations Finset Matrix
open scoped Classical

namespace Three
universe u v
open NF
set_option maxRecDepth 20000

/-- The data of a table in the coordinates of `Expressions.lean`. -/
theorem NF.dat_eq (T : Tab) : let R := red T; let o := (R 0 - R 3 - R 6 - R 8) / 2
    let a := o - R 9; let y1 := -(o + R 3); let y2 := -(o + R 6); let y3 := -(o + R 8)
    let l1 := R 5 + R 3; let l2 := R 2 + R 6; let l3 := R 1 + R 8
    dat T = ⟨a, sm (T 13 + (a + (y2 + (y3 + -1 * (l1 + y1))))) (T 12 + (a + (y1 + (y3 + -1 * (l2 + y2)))))
      (T 10 + (a + (y1 + (y2 + -1 * (l3 + y3))))) (a + y1) (a + y2) (a + y3), mB l1 l2 l3 (T 4) (T 7) (T 11), mD l1 l2 l3 y1 y2 y3,
      mY y1 y2 y3⟩ := by
  unfold dat
  generalize red T = R
  simp only []
  rw [Dat.mk.injEq]
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩ <;>
    (ext i j; fin_cases i <;> fin_cases j <;> simp [sm, mB, mD, mY, Matrix.diagonal] <;> ring)

theorem NF.Ph_eq (T : Tab) (h : T 14 = 1) : let R := red T; let o := (R 0 - R 3 - R 6 - R 8) / 2
    let a := o - R 9; let y1 := -(o + R 3); let y2 := -(o + R 6); let y3 := -(o + R 8)
    let l1 := R 5 + R 3; let l2 := R 2 + R 6; let l3 := R 1 + R 8
    Ph T = 4 * FR l1 l2 l3 a y1 y2 y3 (T 4) (T 7) (T 11) (T 13) (T 12) (T 10) := by
  intro R o a y1 y2 y3 l1 l2 l3
  have h1 : T = edAll (T 4) (T 7) (T 11) (T 10) (T 12) (T 13) R := by
    have z : ∀ x : ℝ, x + -x = 0 := fun x => by ring
    have e : edAll (T 4 + -T 4) (T 7 + -T 7) (T 11 + -T 11) (T 10 + -T 10) (T 12 + -T 12) (T 13 + -T 13) T = T := by
      rw [z, z, z, z, z, z]; exact edAll_zero T
    exact e.symm.trans (edAll_add _ _ _ _ _ _ _ _ _ _ _ _ T)
  have h2 : R = nu (-o) (Rr l1 l2 l3 a y1 y2 y3) := by
    have hs : R = _ := red_shape T h
    rw [hs]
    simp only [nu, Rr, Matrix.cons_val]
    repeat refine congrArg₂ Matrix.vecCons (by first | with_reducible rfl | (simp only [l1, l2, l3, a, y1, y2, y3, o, R]; ring)) ?_
    rfl
  rw [← Ph_FR]
  conv_lhs => rw [h1, h2]
  exact congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (Fw_nu (-o) (Rr l1 l2 l3 a y1 y2 y3)) _) _) _) _) _) _

theorem nf_pf : nf_st := by
  intro T h hd
  have e := NF.dat_eq T
  have p := NF.Ph_eq T h
  simp only at e p
  rw [p]
  have hB := congrArg Dat.B e
  simp only at hB
  rw [hB] at hd ⊢
  rw [e, mul_assoc, psi_FR _ _ _ _ _ _ _ _ _ _ _ _ _ hd]

theorem dat_mul_pf : dat_mul_st := NF.dat_mul'

end Three
