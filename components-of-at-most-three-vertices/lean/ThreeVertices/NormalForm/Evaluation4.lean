import ThreeVertices.NormalForm.TestPoints

/-! # Normal form: kernel evaluations, part 4 of 4 -/

open KGW KGW.PS

namespace Three.NF
set_option maxRecDepth 100000

theorem z110000_0 : ∀ k < 6, EE.z (fun i => (ps 0 k 1 1 0 0 0 0 i : ℤ)) = 0 := by decide +kernel
theorem z110000_1 : ∀ k < 6, EE.z (fun i => (ps 1 k 1 1 0 0 0 0 i : ℤ)) = 0 := by decide +kernel
theorem z110000_2 : ∀ k < 6, EE.z (fun i => (ps 2 k 1 1 0 0 0 0 i : ℤ)) = 0 := by decide +kernel
theorem z110000_3 : ∀ k < 6, EE.z (fun i => (ps 3 k 1 1 0 0 0 0 i : ℤ)) = 0 := by decide +kernel
theorem z110000_4 : ∀ k < 6, EE.z (fun i => (ps 4 k 1 1 0 0 0 0 i : ℤ)) = 0 := by decide +kernel
theorem z110000_5 : ∀ k < 6, EE.z (fun i => (ps 5 k 1 1 0 0 0 0 i : ℤ)) = 0 := by decide +kernel
theorem z110000 : ∀ y2 < 6, ∀ y3 < 6, EE.z (fun i => (ps y2 y3 1 1 0 0 0 0 i : ℤ)) = 0 := by
  intro y2 h; interval_cases y2
  · exact z110000_0
  · exact z110000_1
  · exact z110000_2
  · exact z110000_3
  · exact z110000_4
  · exact z110000_5
theorem z110001_0 : ∀ k < 6, EE.z (fun i => (ps 0 k 1 1 0 0 0 1 i : ℤ)) = 0 := by decide +kernel
theorem z110001_1 : ∀ k < 6, EE.z (fun i => (ps 1 k 1 1 0 0 0 1 i : ℤ)) = 0 := by decide +kernel
theorem z110001_2 : ∀ k < 6, EE.z (fun i => (ps 2 k 1 1 0 0 0 1 i : ℤ)) = 0 := by decide +kernel
theorem z110001_3 : ∀ k < 6, EE.z (fun i => (ps 3 k 1 1 0 0 0 1 i : ℤ)) = 0 := by decide +kernel
theorem z110001_4 : ∀ k < 6, EE.z (fun i => (ps 4 k 1 1 0 0 0 1 i : ℤ)) = 0 := by decide +kernel
theorem z110001_5 : ∀ k < 6, EE.z (fun i => (ps 5 k 1 1 0 0 0 1 i : ℤ)) = 0 := by decide +kernel
theorem z110001 : ∀ y2 < 6, ∀ y3 < 6, EE.z (fun i => (ps y2 y3 1 1 0 0 0 1 i : ℤ)) = 0 := by
  intro y2 h; interval_cases y2
  · exact z110001_0
  · exact z110001_1
  · exact z110001_2
  · exact z110001_3
  · exact z110001_4
  · exact z110001_5
theorem z110010_0 : ∀ k < 6, EE.z (fun i => (ps 0 k 1 1 0 0 1 0 i : ℤ)) = 0 := by decide +kernel
theorem z110010_1 : ∀ k < 6, EE.z (fun i => (ps 1 k 1 1 0 0 1 0 i : ℤ)) = 0 := by decide +kernel
theorem z110010_2 : ∀ k < 6, EE.z (fun i => (ps 2 k 1 1 0 0 1 0 i : ℤ)) = 0 := by decide +kernel
theorem z110010_3 : ∀ k < 6, EE.z (fun i => (ps 3 k 1 1 0 0 1 0 i : ℤ)) = 0 := by decide +kernel
theorem z110010_4 : ∀ k < 6, EE.z (fun i => (ps 4 k 1 1 0 0 1 0 i : ℤ)) = 0 := by decide +kernel
theorem z110010_5 : ∀ k < 6, EE.z (fun i => (ps 5 k 1 1 0 0 1 0 i : ℤ)) = 0 := by decide +kernel
theorem z110010 : ∀ y2 < 6, ∀ y3 < 6, EE.z (fun i => (ps y2 y3 1 1 0 0 1 0 i : ℤ)) = 0 := by
  intro y2 h; interval_cases y2
  · exact z110010_0
  · exact z110010_1
  · exact z110010_2
  · exact z110010_3
  · exact z110010_4
  · exact z110010_5
theorem z110011_0 : ∀ k < 6, EE.z (fun i => (ps 0 k 1 1 0 0 1 1 i : ℤ)) = 0 := by decide +kernel
theorem z110011_1 : ∀ k < 6, EE.z (fun i => (ps 1 k 1 1 0 0 1 1 i : ℤ)) = 0 := by decide +kernel
theorem z110011_2 : ∀ k < 6, EE.z (fun i => (ps 2 k 1 1 0 0 1 1 i : ℤ)) = 0 := by decide +kernel
theorem z110011_3 : ∀ k < 6, EE.z (fun i => (ps 3 k 1 1 0 0 1 1 i : ℤ)) = 0 := by decide +kernel
theorem z110011_4 : ∀ k < 6, EE.z (fun i => (ps 4 k 1 1 0 0 1 1 i : ℤ)) = 0 := by decide +kernel
theorem z110011_5 : ∀ k < 6, EE.z (fun i => (ps 5 k 1 1 0 0 1 1 i : ℤ)) = 0 := by decide +kernel
theorem z110011 : ∀ y2 < 6, ∀ y3 < 6, EE.z (fun i => (ps y2 y3 1 1 0 0 1 1 i : ℤ)) = 0 := by
  intro y2 h; interval_cases y2
  · exact z110011_0
  · exact z110011_1
  · exact z110011_2
  · exact z110011_3
  · exact z110011_4
  · exact z110011_5
theorem z110100_0 : ∀ k < 6, EE.z (fun i => (ps 0 k 1 1 0 1 0 0 i : ℤ)) = 0 := by decide +kernel
theorem z110100_1 : ∀ k < 6, EE.z (fun i => (ps 1 k 1 1 0 1 0 0 i : ℤ)) = 0 := by decide +kernel
theorem z110100_2 : ∀ k < 6, EE.z (fun i => (ps 2 k 1 1 0 1 0 0 i : ℤ)) = 0 := by decide +kernel
theorem z110100_3 : ∀ k < 6, EE.z (fun i => (ps 3 k 1 1 0 1 0 0 i : ℤ)) = 0 := by decide +kernel
theorem z110100_4 : ∀ k < 6, EE.z (fun i => (ps 4 k 1 1 0 1 0 0 i : ℤ)) = 0 := by decide +kernel
theorem z110100_5 : ∀ k < 6, EE.z (fun i => (ps 5 k 1 1 0 1 0 0 i : ℤ)) = 0 := by decide +kernel
theorem z110100 : ∀ y2 < 6, ∀ y3 < 6, EE.z (fun i => (ps y2 y3 1 1 0 1 0 0 i : ℤ)) = 0 := by
  intro y2 h; interval_cases y2
  · exact z110100_0
  · exact z110100_1
  · exact z110100_2
  · exact z110100_3
  · exact z110100_4
  · exact z110100_5
theorem z110101_0 : ∀ k < 6, EE.z (fun i => (ps 0 k 1 1 0 1 0 1 i : ℤ)) = 0 := by decide +kernel
theorem z110101_1 : ∀ k < 6, EE.z (fun i => (ps 1 k 1 1 0 1 0 1 i : ℤ)) = 0 := by decide +kernel
theorem z110101_2 : ∀ k < 6, EE.z (fun i => (ps 2 k 1 1 0 1 0 1 i : ℤ)) = 0 := by decide +kernel
theorem z110101_3 : ∀ k < 6, EE.z (fun i => (ps 3 k 1 1 0 1 0 1 i : ℤ)) = 0 := by decide +kernel
theorem z110101_4 : ∀ k < 6, EE.z (fun i => (ps 4 k 1 1 0 1 0 1 i : ℤ)) = 0 := by decide +kernel
theorem z110101_5 : ∀ k < 6, EE.z (fun i => (ps 5 k 1 1 0 1 0 1 i : ℤ)) = 0 := by decide +kernel
theorem z110101 : ∀ y2 < 6, ∀ y3 < 6, EE.z (fun i => (ps y2 y3 1 1 0 1 0 1 i : ℤ)) = 0 := by
  intro y2 h; interval_cases y2
  · exact z110101_0
  · exact z110101_1
  · exact z110101_2
  · exact z110101_3
  · exact z110101_4
  · exact z110101_5
theorem z110110_0 : ∀ k < 6, EE.z (fun i => (ps 0 k 1 1 0 1 1 0 i : ℤ)) = 0 := by decide +kernel
theorem z110110_1 : ∀ k < 6, EE.z (fun i => (ps 1 k 1 1 0 1 1 0 i : ℤ)) = 0 := by decide +kernel
theorem z110110_2 : ∀ k < 6, EE.z (fun i => (ps 2 k 1 1 0 1 1 0 i : ℤ)) = 0 := by decide +kernel
theorem z110110_3 : ∀ k < 6, EE.z (fun i => (ps 3 k 1 1 0 1 1 0 i : ℤ)) = 0 := by decide +kernel
theorem z110110_4 : ∀ k < 6, EE.z (fun i => (ps 4 k 1 1 0 1 1 0 i : ℤ)) = 0 := by decide +kernel
theorem z110110_5 : ∀ k < 6, EE.z (fun i => (ps 5 k 1 1 0 1 1 0 i : ℤ)) = 0 := by decide +kernel
theorem z110110 : ∀ y2 < 6, ∀ y3 < 6, EE.z (fun i => (ps y2 y3 1 1 0 1 1 0 i : ℤ)) = 0 := by
  intro y2 h; interval_cases y2
  · exact z110110_0
  · exact z110110_1
  · exact z110110_2
  · exact z110110_3
  · exact z110110_4
  · exact z110110_5
theorem z110111_0 : ∀ k < 6, EE.z (fun i => (ps 0 k 1 1 0 1 1 1 i : ℤ)) = 0 := by decide +kernel
theorem z110111_1 : ∀ k < 6, EE.z (fun i => (ps 1 k 1 1 0 1 1 1 i : ℤ)) = 0 := by decide +kernel
theorem z110111_2 : ∀ k < 6, EE.z (fun i => (ps 2 k 1 1 0 1 1 1 i : ℤ)) = 0 := by decide +kernel
theorem z110111_3 : ∀ k < 6, EE.z (fun i => (ps 3 k 1 1 0 1 1 1 i : ℤ)) = 0 := by decide +kernel
theorem z110111_4 : ∀ k < 6, EE.z (fun i => (ps 4 k 1 1 0 1 1 1 i : ℤ)) = 0 := by decide +kernel
theorem z110111_5 : ∀ k < 6, EE.z (fun i => (ps 5 k 1 1 0 1 1 1 i : ℤ)) = 0 := by decide +kernel
theorem z110111 : ∀ y2 < 6, ∀ y3 < 6, EE.z (fun i => (ps y2 y3 1 1 0 1 1 1 i : ℤ)) = 0 := by
  intro y2 h; interval_cases y2
  · exact z110111_0
  · exact z110111_1
  · exact z110111_2
  · exact z110111_3
  · exact z110111_4
  · exact z110111_5
theorem z111000_0 : ∀ k < 6, EE.z (fun i => (ps 0 k 1 1 1 0 0 0 i : ℤ)) = 0 := by decide +kernel
theorem z111000_1 : ∀ k < 6, EE.z (fun i => (ps 1 k 1 1 1 0 0 0 i : ℤ)) = 0 := by decide +kernel
theorem z111000_2 : ∀ k < 6, EE.z (fun i => (ps 2 k 1 1 1 0 0 0 i : ℤ)) = 0 := by decide +kernel
theorem z111000_3 : ∀ k < 6, EE.z (fun i => (ps 3 k 1 1 1 0 0 0 i : ℤ)) = 0 := by decide +kernel
theorem z111000_4 : ∀ k < 6, EE.z (fun i => (ps 4 k 1 1 1 0 0 0 i : ℤ)) = 0 := by decide +kernel
theorem z111000_5 : ∀ k < 6, EE.z (fun i => (ps 5 k 1 1 1 0 0 0 i : ℤ)) = 0 := by decide +kernel
theorem z111000 : ∀ y2 < 6, ∀ y3 < 6, EE.z (fun i => (ps y2 y3 1 1 1 0 0 0 i : ℤ)) = 0 := by
  intro y2 h; interval_cases y2
  · exact z111000_0
  · exact z111000_1
  · exact z111000_2
  · exact z111000_3
  · exact z111000_4
  · exact z111000_5
theorem z111001_0 : ∀ k < 6, EE.z (fun i => (ps 0 k 1 1 1 0 0 1 i : ℤ)) = 0 := by decide +kernel
theorem z111001_1 : ∀ k < 6, EE.z (fun i => (ps 1 k 1 1 1 0 0 1 i : ℤ)) = 0 := by decide +kernel
theorem z111001_2 : ∀ k < 6, EE.z (fun i => (ps 2 k 1 1 1 0 0 1 i : ℤ)) = 0 := by decide +kernel
theorem z111001_3 : ∀ k < 6, EE.z (fun i => (ps 3 k 1 1 1 0 0 1 i : ℤ)) = 0 := by decide +kernel
theorem z111001_4 : ∀ k < 6, EE.z (fun i => (ps 4 k 1 1 1 0 0 1 i : ℤ)) = 0 := by decide +kernel
theorem z111001_5 : ∀ k < 6, EE.z (fun i => (ps 5 k 1 1 1 0 0 1 i : ℤ)) = 0 := by decide +kernel
theorem z111001 : ∀ y2 < 6, ∀ y3 < 6, EE.z (fun i => (ps y2 y3 1 1 1 0 0 1 i : ℤ)) = 0 := by
  intro y2 h; interval_cases y2
  · exact z111001_0
  · exact z111001_1
  · exact z111001_2
  · exact z111001_3
  · exact z111001_4
  · exact z111001_5
theorem z111010_0 : ∀ k < 6, EE.z (fun i => (ps 0 k 1 1 1 0 1 0 i : ℤ)) = 0 := by decide +kernel
theorem z111010_1 : ∀ k < 6, EE.z (fun i => (ps 1 k 1 1 1 0 1 0 i : ℤ)) = 0 := by decide +kernel
theorem z111010_2 : ∀ k < 6, EE.z (fun i => (ps 2 k 1 1 1 0 1 0 i : ℤ)) = 0 := by decide +kernel
theorem z111010_3 : ∀ k < 6, EE.z (fun i => (ps 3 k 1 1 1 0 1 0 i : ℤ)) = 0 := by decide +kernel
theorem z111010_4 : ∀ k < 6, EE.z (fun i => (ps 4 k 1 1 1 0 1 0 i : ℤ)) = 0 := by decide +kernel
theorem z111010_5 : ∀ k < 6, EE.z (fun i => (ps 5 k 1 1 1 0 1 0 i : ℤ)) = 0 := by decide +kernel
theorem z111010 : ∀ y2 < 6, ∀ y3 < 6, EE.z (fun i => (ps y2 y3 1 1 1 0 1 0 i : ℤ)) = 0 := by
  intro y2 h; interval_cases y2
  · exact z111010_0
  · exact z111010_1
  · exact z111010_2
  · exact z111010_3
  · exact z111010_4
  · exact z111010_5
theorem z111011_0 : ∀ k < 6, EE.z (fun i => (ps 0 k 1 1 1 0 1 1 i : ℤ)) = 0 := by decide +kernel
theorem z111011_1 : ∀ k < 6, EE.z (fun i => (ps 1 k 1 1 1 0 1 1 i : ℤ)) = 0 := by decide +kernel
theorem z111011_2 : ∀ k < 6, EE.z (fun i => (ps 2 k 1 1 1 0 1 1 i : ℤ)) = 0 := by decide +kernel
theorem z111011_3 : ∀ k < 6, EE.z (fun i => (ps 3 k 1 1 1 0 1 1 i : ℤ)) = 0 := by decide +kernel
theorem z111011_4 : ∀ k < 6, EE.z (fun i => (ps 4 k 1 1 1 0 1 1 i : ℤ)) = 0 := by decide +kernel
theorem z111011_5 : ∀ k < 6, EE.z (fun i => (ps 5 k 1 1 1 0 1 1 i : ℤ)) = 0 := by decide +kernel
theorem z111011 : ∀ y2 < 6, ∀ y3 < 6, EE.z (fun i => (ps y2 y3 1 1 1 0 1 1 i : ℤ)) = 0 := by
  intro y2 h; interval_cases y2
  · exact z111011_0
  · exact z111011_1
  · exact z111011_2
  · exact z111011_3
  · exact z111011_4
  · exact z111011_5
theorem z111100_0 : ∀ k < 6, EE.z (fun i => (ps 0 k 1 1 1 1 0 0 i : ℤ)) = 0 := by decide +kernel
theorem z111100_1 : ∀ k < 6, EE.z (fun i => (ps 1 k 1 1 1 1 0 0 i : ℤ)) = 0 := by decide +kernel
theorem z111100_2 : ∀ k < 6, EE.z (fun i => (ps 2 k 1 1 1 1 0 0 i : ℤ)) = 0 := by decide +kernel
theorem z111100_3 : ∀ k < 6, EE.z (fun i => (ps 3 k 1 1 1 1 0 0 i : ℤ)) = 0 := by decide +kernel
theorem z111100_4 : ∀ k < 6, EE.z (fun i => (ps 4 k 1 1 1 1 0 0 i : ℤ)) = 0 := by decide +kernel
theorem z111100_5 : ∀ k < 6, EE.z (fun i => (ps 5 k 1 1 1 1 0 0 i : ℤ)) = 0 := by decide +kernel
theorem z111100 : ∀ y2 < 6, ∀ y3 < 6, EE.z (fun i => (ps y2 y3 1 1 1 1 0 0 i : ℤ)) = 0 := by
  intro y2 h; interval_cases y2
  · exact z111100_0
  · exact z111100_1
  · exact z111100_2
  · exact z111100_3
  · exact z111100_4
  · exact z111100_5
theorem z111101_0 : ∀ k < 6, EE.z (fun i => (ps 0 k 1 1 1 1 0 1 i : ℤ)) = 0 := by decide +kernel
theorem z111101_1 : ∀ k < 6, EE.z (fun i => (ps 1 k 1 1 1 1 0 1 i : ℤ)) = 0 := by decide +kernel
theorem z111101_2 : ∀ k < 6, EE.z (fun i => (ps 2 k 1 1 1 1 0 1 i : ℤ)) = 0 := by decide +kernel
theorem z111101_3 : ∀ k < 6, EE.z (fun i => (ps 3 k 1 1 1 1 0 1 i : ℤ)) = 0 := by decide +kernel
theorem z111101_4 : ∀ k < 6, EE.z (fun i => (ps 4 k 1 1 1 1 0 1 i : ℤ)) = 0 := by decide +kernel
theorem z111101_5 : ∀ k < 6, EE.z (fun i => (ps 5 k 1 1 1 1 0 1 i : ℤ)) = 0 := by decide +kernel
theorem z111101 : ∀ y2 < 6, ∀ y3 < 6, EE.z (fun i => (ps y2 y3 1 1 1 1 0 1 i : ℤ)) = 0 := by
  intro y2 h; interval_cases y2
  · exact z111101_0
  · exact z111101_1
  · exact z111101_2
  · exact z111101_3
  · exact z111101_4
  · exact z111101_5
theorem z111110_0 : ∀ k < 6, EE.z (fun i => (ps 0 k 1 1 1 1 1 0 i : ℤ)) = 0 := by decide +kernel
theorem z111110_1 : ∀ k < 6, EE.z (fun i => (ps 1 k 1 1 1 1 1 0 i : ℤ)) = 0 := by decide +kernel
theorem z111110_2 : ∀ k < 6, EE.z (fun i => (ps 2 k 1 1 1 1 1 0 i : ℤ)) = 0 := by decide +kernel
theorem z111110_3 : ∀ k < 6, EE.z (fun i => (ps 3 k 1 1 1 1 1 0 i : ℤ)) = 0 := by decide +kernel
theorem z111110_4 : ∀ k < 6, EE.z (fun i => (ps 4 k 1 1 1 1 1 0 i : ℤ)) = 0 := by decide +kernel
theorem z111110_5 : ∀ k < 6, EE.z (fun i => (ps 5 k 1 1 1 1 1 0 i : ℤ)) = 0 := by decide +kernel
theorem z111110 : ∀ y2 < 6, ∀ y3 < 6, EE.z (fun i => (ps y2 y3 1 1 1 1 1 0 i : ℤ)) = 0 := by
  intro y2 h; interval_cases y2
  · exact z111110_0
  · exact z111110_1
  · exact z111110_2
  · exact z111110_3
  · exact z111110_4
  · exact z111110_5
theorem z111111_0 : ∀ k < 6, EE.z (fun i => (ps 0 k 1 1 1 1 1 1 i : ℤ)) = 0 := by decide +kernel
theorem z111111_1 : ∀ k < 6, EE.z (fun i => (ps 1 k 1 1 1 1 1 1 i : ℤ)) = 0 := by decide +kernel
theorem z111111_2 : ∀ k < 6, EE.z (fun i => (ps 2 k 1 1 1 1 1 1 i : ℤ)) = 0 := by decide +kernel
theorem z111111_3 : ∀ k < 6, EE.z (fun i => (ps 3 k 1 1 1 1 1 1 i : ℤ)) = 0 := by decide +kernel
theorem z111111_4 : ∀ k < 6, EE.z (fun i => (ps 4 k 1 1 1 1 1 1 i : ℤ)) = 0 := by decide +kernel
theorem z111111_5 : ∀ k < 6, EE.z (fun i => (ps 5 k 1 1 1 1 1 1 i : ℤ)) = 0 := by decide +kernel
theorem z111111 : ∀ y2 < 6, ∀ y3 < 6, EE.z (fun i => (ps y2 y3 1 1 1 1 1 1 i : ℤ)) = 0 := by
  intro y2 h; interval_cases y2
  · exact z111111_0
  · exact z111111_1
  · exact z111111_2
  · exact z111111_3
  · exact z111111_4
  · exact z111111_5

end Three.NF
