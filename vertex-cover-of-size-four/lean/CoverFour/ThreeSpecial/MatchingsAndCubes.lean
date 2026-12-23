import CoverFour.ThreeSpecial.Expression

/-!
# The six matchings and the 18 cubes as polynomial expressions
-/

open Finset

namespace CoverFour.ThreeSpecial
set_option maxRecDepth 1000000

section
variable (x : Fin 3 → Fin 4 → ℝ) (y : Fin 3 → ℝ)

/-! ## Matchings and cubes -/

def mtE (f g h : PE) : PE := .a (.m (.k 2) (.a (.a (sq f) (sq g)) (sq h))) (.m (.k (-1)) (sq (.a (.a f g) h)))
lemma den_mtE (u : List ℝ) (f g h : PE) : den u (mtE f g h) = mt (den u f) (den u g) (den u h) := by
  simp only [mtE, den, den_sq, mt]; push_cast; ring
def MxE : PE :=
  .a (.a (.a (.a (.a (.m (.m (.m (X 0 1) (X 1 2)) (X 2 3)) (mtE (.a (.m (.m (.m (X 0 0) (X 1 1)) (X 2 2)) (Y 2)) (.m (.m (.m (X 2 0) (X 1 3)) (X 0 2)) (Y 0))) (.a (.m (.m (.m (X 0 0) (X 2 1)) (X 1 3)) (Y 1)) (.m (.m (.m (X 1 0) (X 2 2)) (X 0 3)) (Y 0))) (.a (.m (.m (.m (X 1 0) (X 0 2)) (X 2 1)) (Y 2)) (.m (.m (.m (X 2 0) (X 0 3)) (X 1 1)) (Y 1)))))
    (.m (.m (.m (X 0 1) (X 1 3)) (X 2 2)) (mtE (.a (.m (.m (.m (X 0 0) (X 1 1)) (X 2 3)) (Y 1)) (.m (.m (.m (X 2 0) (X 1 2)) (X 0 3)) (Y 0))) (.a (.m (.m (.m (X 0 0) (X 2 1)) (X 1 2)) (Y 2)) (.m (.m (.m (X 1 0) (X 2 3)) (X 0 2)) (Y 0))) (.a (.m (.m (.m (X 1 0) (X 0 3)) (X 2 1)) (Y 1)) (.m (.m (.m (X 2 0) (X 0 2)) (X 1 1)) (Y 2))))))
    (.m (.m (.m (X 0 2) (X 1 1)) (X 2 3)) (mtE (.a (.m (.m (.m (X 0 0) (X 1 2)) (X 2 1)) (Y 2)) (.m (.m (.m (X 2 0) (X 1 3)) (X 0 1)) (Y 1))) (.a (.m (.m (.m (X 0 0) (X 2 2)) (X 1 3)) (Y 0)) (.m (.m (.m (X 1 0) (X 2 1)) (X 0 3)) (Y 1))) (.a (.m (.m (.m (X 1 0) (X 0 1)) (X 2 2)) (Y 2)) (.m (.m (.m (X 2 0) (X 0 3)) (X 1 2)) (Y 0))))))
    (.m (.m (.m (X 0 2) (X 1 3)) (X 2 1)) (mtE (.a (.m (.m (.m (X 0 0) (X 1 2)) (X 2 3)) (Y 0)) (.m (.m (.m (X 2 0) (X 1 1)) (X 0 3)) (Y 1))) (.a (.m (.m (.m (X 0 0) (X 2 2)) (X 1 1)) (Y 2)) (.m (.m (.m (X 1 0) (X 2 3)) (X 0 1)) (Y 1))) (.a (.m (.m (.m (X 1 0) (X 0 3)) (X 2 2)) (Y 0)) (.m (.m (.m (X 2 0) (X 0 1)) (X 1 2)) (Y 2))))))
    (.m (.m (.m (X 0 3) (X 1 1)) (X 2 2)) (mtE (.a (.m (.m (.m (X 0 0) (X 1 3)) (X 2 1)) (Y 1)) (.m (.m (.m (X 2 0) (X 1 2)) (X 0 1)) (Y 2))) (.a (.m (.m (.m (X 0 0) (X 2 3)) (X 1 2)) (Y 0)) (.m (.m (.m (X 1 0) (X 2 1)) (X 0 2)) (Y 2))) (.a (.m (.m (.m (X 1 0) (X 0 1)) (X 2 3)) (Y 1)) (.m (.m (.m (X 2 0) (X 0 2)) (X 1 3)) (Y 0))))))
    (.m (.m (.m (X 0 3) (X 1 2)) (X 2 1)) (mtE (.a (.m (.m (.m (X 0 0) (X 1 3)) (X 2 2)) (Y 0)) (.m (.m (.m (X 2 0) (X 1 1)) (X 0 2)) (Y 2))) (.a (.m (.m (.m (X 0 0) (X 2 3)) (X 1 1)) (Y 1)) (.m (.m (.m (X 1 0) (X 2 2)) (X 0 1)) (Y 2))) (.a (.m (.m (.m (X 1 0) (X 0 2)) (X 2 3)) (Y 0)) (.m (.m (.m (X 2 0) (X 0 1)) (X 1 3)) (Y 1)))))
lemma den_MxE : den (vals x y) MxE = Mx x y := by
  simp only [MxE, den, den_X, den_Y, den_mtE, Mx]
def CxE : PE :=
  .a (.a (.a (.a (.a (.a (.a (.a (.a (.a (.a (.a (.a (.a (.a (.a (.a (.m (.m (.m (.m (.m (.m (.m (.m (.m (.m (.m (.k 4) (X 0 0)) (X 0 1)) (X 0 2)) (X 1 0)) (X 1 1)) (X 1 3)) (X 2 1)) (X 2 2)) (X 2 3)) (Y 1)) (Y 2))
    (.m (.m (.m (.m (.m (.m (.m (.m (.m (.m (.m (.k 4) (X 0 0)) (X 0 1)) (X 0 2)) (X 1 0)) (X 1 2)) (X 1 3)) (X 2 1)) (X 2 2)) (X 2 3)) (Y 0)) (Y 2)))
    (.m (.m (.m (.m (.m (.m (.m (.m (.m (.m (.m (.k 4) (X 0 0)) (X 0 1)) (X 0 2)) (X 1 1)) (X 1 2)) (X 1 3)) (X 2 0)) (X 2 1)) (X 2 3)) (Y 1)) (Y 2)))
    (.m (.m (.m (.m (.m (.m (.m (.m (.m (.m (.m (.k 4) (X 0 0)) (X 0 1)) (X 0 2)) (X 1 1)) (X 1 2)) (X 1 3)) (X 2 0)) (X 2 2)) (X 2 3)) (Y 0)) (Y 2)))
    (.m (.m (.m (.m (.m (.m (.m (.m (.m (.m (.m (.k 4) (X 0 0)) (X 0 1)) (X 0 3)) (X 1 0)) (X 1 1)) (X 1 2)) (X 2 1)) (X 2 2)) (X 2 3)) (Y 1)) (Y 2)))
    (.m (.m (.m (.m (.m (.m (.m (.m (.m (.m (.m (.k 4) (X 0 0)) (X 0 1)) (X 0 3)) (X 1 0)) (X 1 2)) (X 1 3)) (X 2 1)) (X 2 2)) (X 2 3)) (Y 0)) (Y 1)))
    (.m (.m (.m (.m (.m (.m (.m (.m (.m (.m (.m (.k 4) (X 0 0)) (X 0 1)) (X 0 3)) (X 1 1)) (X 1 2)) (X 1 3)) (X 2 0)) (X 2 1)) (X 2 2)) (Y 1)) (Y 2)))
    (.m (.m (.m (.m (.m (.m (.m (.m (.m (.m (.m (.k 4) (X 0 0)) (X 0 1)) (X 0 3)) (X 1 1)) (X 1 2)) (X 1 3)) (X 2 0)) (X 2 2)) (X 2 3)) (Y 0)) (Y 1)))
    (.m (.m (.m (.m (.m (.m (.m (.m (.m (.m (.m (.k 4) (X 0 0)) (X 0 2)) (X 0 3)) (X 1 0)) (X 1 1)) (X 1 2)) (X 2 1)) (X 2 2)) (X 2 3)) (Y 0)) (Y 2)))
    (.m (.m (.m (.m (.m (.m (.m (.m (.m (.m (.m (.k 4) (X 0 0)) (X 0 2)) (X 0 3)) (X 1 0)) (X 1 1)) (X 1 3)) (X 2 1)) (X 2 2)) (X 2 3)) (Y 0)) (Y 1)))
    (.m (.m (.m (.m (.m (.m (.m (.m (.m (.m (.m (.k 4) (X 0 0)) (X 0 2)) (X 0 3)) (X 1 1)) (X 1 2)) (X 1 3)) (X 2 0)) (X 2 1)) (X 2 2)) (Y 0)) (Y 2)))
    (.m (.m (.m (.m (.m (.m (.m (.m (.m (.m (.m (.k 4) (X 0 0)) (X 0 2)) (X 0 3)) (X 1 1)) (X 1 2)) (X 1 3)) (X 2 0)) (X 2 1)) (X 2 3)) (Y 0)) (Y 1)))
    (.m (.m (.m (.m (.m (.m (.m (.m (.m (.m (.m (.k 4) (X 0 1)) (X 0 2)) (X 0 3)) (X 1 0)) (X 1 1)) (X 1 2)) (X 2 0)) (X 2 1)) (X 2 3)) (Y 1)) (Y 2)))
    (.m (.m (.m (.m (.m (.m (.m (.m (.m (.m (.m (.k 4) (X 0 1)) (X 0 2)) (X 0 3)) (X 1 0)) (X 1 1)) (X 1 2)) (X 2 0)) (X 2 2)) (X 2 3)) (Y 0)) (Y 2)))
    (.m (.m (.m (.m (.m (.m (.m (.m (.m (.m (.m (.k 4) (X 0 1)) (X 0 2)) (X 0 3)) (X 1 0)) (X 1 1)) (X 1 3)) (X 2 0)) (X 2 1)) (X 2 2)) (Y 1)) (Y 2)))
    (.m (.m (.m (.m (.m (.m (.m (.m (.m (.m (.m (.k 4) (X 0 1)) (X 0 2)) (X 0 3)) (X 1 0)) (X 1 1)) (X 1 3)) (X 2 0)) (X 2 2)) (X 2 3)) (Y 0)) (Y 1)))
    (.m (.m (.m (.m (.m (.m (.m (.m (.m (.m (.m (.k 4) (X 0 1)) (X 0 2)) (X 0 3)) (X 1 0)) (X 1 2)) (X 1 3)) (X 2 0)) (X 2 1)) (X 2 2)) (Y 0)) (Y 2)))
    (.m (.m (.m (.m (.m (.m (.m (.m (.m (.m (.m (.k 4) (X 0 1)) (X 0 2)) (X 0 3)) (X 1 0)) (X 1 2)) (X 1 3)) (X 2 0)) (X 2 1)) (X 2 3)) (Y 0)) (Y 1))
lemma den_CxE : den (vals x y) CxE = Cx x y := by
  simp only [CxE, den, den_X, den_Y, Cx, Int.cast_ofNat]

end
end CoverFour.ThreeSpecial
