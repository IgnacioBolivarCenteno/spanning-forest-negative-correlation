import ThreeVertices.NormalForm.Evaluation1
import ThreeVertices.NormalForm.Evaluation2
import ThreeVertices.NormalForm.Evaluation3
import ThreeVertices.NormalForm.Evaluation4

/-! # `Phi = 4 det B Psi` in reduced coordinates -/

open KGW KGW.PS

namespace Three.NF
set_option maxRecDepth 100000

theorem zz (b7 b8 b9 b10 b11 b12 : ℕ) (h7 : b7 ≤ 1) (h8 : b8 ≤ 1) (h9 : b9 ≤ 1) (h10 : b10 ≤ 1) (h11 : b11 ≤ 1)
    (h12 : b12 ≤ 1) : ∀ y2 < 6, ∀ y3 < 6, EE.z (fun i => (ps y2 y3 b7 b8 b9 b10 b11 b12 i : ℤ)) = 0 := by
  interval_cases b7 <;> interval_cases b8 <;> interval_cases b9 <;> interval_cases b10 <;> interval_cases b11 <;>
    interval_cases b12
  · exact z000000
  · exact z000001
  · exact z000010
  · exact z000011
  · exact z000100
  · exact z000101
  · exact z000110
  · exact z000111
  · exact z001000
  · exact z001001
  · exact z001010
  · exact z001011
  · exact z001100
  · exact z001101
  · exact z001110
  · exact z001111
  · exact z010000
  · exact z010001
  · exact z010010
  · exact z010011
  · exact z010100
  · exact z010101
  · exact z010110
  · exact z010111
  · exact z011000
  · exact z011001
  · exact z011010
  · exact z011011
  · exact z011100
  · exact z011101
  · exact z011110
  · exact z011111
  · exact z100000
  · exact z100001
  · exact z100010
  · exact z100011
  · exact z100100
  · exact z100101
  · exact z100110
  · exact z100111
  · exact z101000
  · exact z101001
  · exact z101010
  · exact z101011
  · exact z101100
  · exact z101101
  · exact z101110
  · exact z101111
  · exact z110000
  · exact z110001
  · exact z110010
  · exact z110011
  · exact z110100
  · exact z110101
  · exact z110110
  · exact z110111
  · exact z111000
  · exact z111001
  · exact z111010
  · exact z111011
  · exact z111100
  · exact z111101
  · exact z111110
  · exact z111111

/-- `Phi = 4 det B Psi`, in reduced coordinates. -/
theorem Ph_FR (l1 l2 l3 a y1 y2 y3 w1 w2 w3 u1 u2 u3 : ℝ) :
    Ph (edAll w1 w2 w3 u3 u2 u1 (Rr l1 l2 l3 a y1 y2 y3)) = 4 * FR l1 l2 l3 a y1 y2 y3 w1 w2 w3 u1 u2 u3 := by
  have h := MA_zero _ (MA_comb _ _ ((-4 : ℤ) : ℝ) (MA_Fw (Rr l1 l2 l3 a y1 y2 y3)) (FR_MA l1 l2 l3 a y1 y2 y3))
    (fun b0 b1 b2 b3 b4 b5 h0 h1 h2 h3 h4 h5 => by
      have := test b0 b1 b2 b5 b4 b3 h0 h1 h2 h5 h4 h3 (zz _ _ _ _ _ _ h0 h1 h2 h5 h4 h3) l1 l2 l3 a y1 y2 y3
      rw [EE_r, FE_r] at this; exact this) w1 w2 w3 u3 u2 u1
  simp only [Fw] at h
  push_cast at h
  linarith

end Three.NF
