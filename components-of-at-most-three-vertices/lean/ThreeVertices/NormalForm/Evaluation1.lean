import ThreeVertices.NormalForm.TestPoints

/-! # Normal form: kernel evaluations, part 1 of 4 -/

open KGW KGW.PS

namespace Three.NF
set_option maxRecDepth 100000

theorem z000000_0 : ∀ k < 6, EE.z (fun i => (ps 0 k 0 0 0 0 0 0 i : ℤ)) = 0 := by decide +kernel
theorem z000000_1 : ∀ k < 6, EE.z (fun i => (ps 1 k 0 0 0 0 0 0 i : ℤ)) = 0 := by decide +kernel
theorem z000000_2 : ∀ k < 6, EE.z (fun i => (ps 2 k 0 0 0 0 0 0 i : ℤ)) = 0 := by decide +kernel
theorem z000000_3 : ∀ k < 6, EE.z (fun i => (ps 3 k 0 0 0 0 0 0 i : ℤ)) = 0 := by decide +kernel
theorem z000000_4 : ∀ k < 6, EE.z (fun i => (ps 4 k 0 0 0 0 0 0 i : ℤ)) = 0 := by decide +kernel
theorem z000000_5 : ∀ k < 6, EE.z (fun i => (ps 5 k 0 0 0 0 0 0 i : ℤ)) = 0 := by decide +kernel
theorem z000000 : ∀ y2 < 6, ∀ y3 < 6, EE.z (fun i => (ps y2 y3 0 0 0 0 0 0 i : ℤ)) = 0 := by
  intro y2 h; interval_cases y2
  · exact z000000_0
  · exact z000000_1
  · exact z000000_2
  · exact z000000_3
  · exact z000000_4
  · exact z000000_5
theorem z000001_0 : ∀ k < 6, EE.z (fun i => (ps 0 k 0 0 0 0 0 1 i : ℤ)) = 0 := by decide +kernel
theorem z000001_1 : ∀ k < 6, EE.z (fun i => (ps 1 k 0 0 0 0 0 1 i : ℤ)) = 0 := by decide +kernel
theorem z000001_2 : ∀ k < 6, EE.z (fun i => (ps 2 k 0 0 0 0 0 1 i : ℤ)) = 0 := by decide +kernel
theorem z000001_3 : ∀ k < 6, EE.z (fun i => (ps 3 k 0 0 0 0 0 1 i : ℤ)) = 0 := by decide +kernel
theorem z000001_4 : ∀ k < 6, EE.z (fun i => (ps 4 k 0 0 0 0 0 1 i : ℤ)) = 0 := by decide +kernel
theorem z000001_5 : ∀ k < 6, EE.z (fun i => (ps 5 k 0 0 0 0 0 1 i : ℤ)) = 0 := by decide +kernel
theorem z000001 : ∀ y2 < 6, ∀ y3 < 6, EE.z (fun i => (ps y2 y3 0 0 0 0 0 1 i : ℤ)) = 0 := by
  intro y2 h; interval_cases y2
  · exact z000001_0
  · exact z000001_1
  · exact z000001_2
  · exact z000001_3
  · exact z000001_4
  · exact z000001_5
theorem z000010_0 : ∀ k < 6, EE.z (fun i => (ps 0 k 0 0 0 0 1 0 i : ℤ)) = 0 := by decide +kernel
theorem z000010_1 : ∀ k < 6, EE.z (fun i => (ps 1 k 0 0 0 0 1 0 i : ℤ)) = 0 := by decide +kernel
theorem z000010_2 : ∀ k < 6, EE.z (fun i => (ps 2 k 0 0 0 0 1 0 i : ℤ)) = 0 := by decide +kernel
theorem z000010_3 : ∀ k < 6, EE.z (fun i => (ps 3 k 0 0 0 0 1 0 i : ℤ)) = 0 := by decide +kernel
theorem z000010_4 : ∀ k < 6, EE.z (fun i => (ps 4 k 0 0 0 0 1 0 i : ℤ)) = 0 := by decide +kernel
theorem z000010_5 : ∀ k < 6, EE.z (fun i => (ps 5 k 0 0 0 0 1 0 i : ℤ)) = 0 := by decide +kernel
theorem z000010 : ∀ y2 < 6, ∀ y3 < 6, EE.z (fun i => (ps y2 y3 0 0 0 0 1 0 i : ℤ)) = 0 := by
  intro y2 h; interval_cases y2
  · exact z000010_0
  · exact z000010_1
  · exact z000010_2
  · exact z000010_3
  · exact z000010_4
  · exact z000010_5
theorem z000011_0 : ∀ k < 6, EE.z (fun i => (ps 0 k 0 0 0 0 1 1 i : ℤ)) = 0 := by decide +kernel
theorem z000011_1 : ∀ k < 6, EE.z (fun i => (ps 1 k 0 0 0 0 1 1 i : ℤ)) = 0 := by decide +kernel
theorem z000011_2 : ∀ k < 6, EE.z (fun i => (ps 2 k 0 0 0 0 1 1 i : ℤ)) = 0 := by decide +kernel
theorem z000011_3 : ∀ k < 6, EE.z (fun i => (ps 3 k 0 0 0 0 1 1 i : ℤ)) = 0 := by decide +kernel
theorem z000011_4 : ∀ k < 6, EE.z (fun i => (ps 4 k 0 0 0 0 1 1 i : ℤ)) = 0 := by decide +kernel
theorem z000011_5 : ∀ k < 6, EE.z (fun i => (ps 5 k 0 0 0 0 1 1 i : ℤ)) = 0 := by decide +kernel
theorem z000011 : ∀ y2 < 6, ∀ y3 < 6, EE.z (fun i => (ps y2 y3 0 0 0 0 1 1 i : ℤ)) = 0 := by
  intro y2 h; interval_cases y2
  · exact z000011_0
  · exact z000011_1
  · exact z000011_2
  · exact z000011_3
  · exact z000011_4
  · exact z000011_5
theorem z000100_0 : ∀ k < 6, EE.z (fun i => (ps 0 k 0 0 0 1 0 0 i : ℤ)) = 0 := by decide +kernel
theorem z000100_1 : ∀ k < 6, EE.z (fun i => (ps 1 k 0 0 0 1 0 0 i : ℤ)) = 0 := by decide +kernel
theorem z000100_2 : ∀ k < 6, EE.z (fun i => (ps 2 k 0 0 0 1 0 0 i : ℤ)) = 0 := by decide +kernel
theorem z000100_3 : ∀ k < 6, EE.z (fun i => (ps 3 k 0 0 0 1 0 0 i : ℤ)) = 0 := by decide +kernel
theorem z000100_4 : ∀ k < 6, EE.z (fun i => (ps 4 k 0 0 0 1 0 0 i : ℤ)) = 0 := by decide +kernel
theorem z000100_5 : ∀ k < 6, EE.z (fun i => (ps 5 k 0 0 0 1 0 0 i : ℤ)) = 0 := by decide +kernel
theorem z000100 : ∀ y2 < 6, ∀ y3 < 6, EE.z (fun i => (ps y2 y3 0 0 0 1 0 0 i : ℤ)) = 0 := by
  intro y2 h; interval_cases y2
  · exact z000100_0
  · exact z000100_1
  · exact z000100_2
  · exact z000100_3
  · exact z000100_4
  · exact z000100_5
theorem z000101_0 : ∀ k < 6, EE.z (fun i => (ps 0 k 0 0 0 1 0 1 i : ℤ)) = 0 := by decide +kernel
theorem z000101_1 : ∀ k < 6, EE.z (fun i => (ps 1 k 0 0 0 1 0 1 i : ℤ)) = 0 := by decide +kernel
theorem z000101_2 : ∀ k < 6, EE.z (fun i => (ps 2 k 0 0 0 1 0 1 i : ℤ)) = 0 := by decide +kernel
theorem z000101_3 : ∀ k < 6, EE.z (fun i => (ps 3 k 0 0 0 1 0 1 i : ℤ)) = 0 := by decide +kernel
theorem z000101_4 : ∀ k < 6, EE.z (fun i => (ps 4 k 0 0 0 1 0 1 i : ℤ)) = 0 := by decide +kernel
theorem z000101_5 : ∀ k < 6, EE.z (fun i => (ps 5 k 0 0 0 1 0 1 i : ℤ)) = 0 := by decide +kernel
theorem z000101 : ∀ y2 < 6, ∀ y3 < 6, EE.z (fun i => (ps y2 y3 0 0 0 1 0 1 i : ℤ)) = 0 := by
  intro y2 h; interval_cases y2
  · exact z000101_0
  · exact z000101_1
  · exact z000101_2
  · exact z000101_3
  · exact z000101_4
  · exact z000101_5
theorem z000110_0 : ∀ k < 6, EE.z (fun i => (ps 0 k 0 0 0 1 1 0 i : ℤ)) = 0 := by decide +kernel
theorem z000110_1 : ∀ k < 6, EE.z (fun i => (ps 1 k 0 0 0 1 1 0 i : ℤ)) = 0 := by decide +kernel
theorem z000110_2 : ∀ k < 6, EE.z (fun i => (ps 2 k 0 0 0 1 1 0 i : ℤ)) = 0 := by decide +kernel
theorem z000110_3 : ∀ k < 6, EE.z (fun i => (ps 3 k 0 0 0 1 1 0 i : ℤ)) = 0 := by decide +kernel
theorem z000110_4 : ∀ k < 6, EE.z (fun i => (ps 4 k 0 0 0 1 1 0 i : ℤ)) = 0 := by decide +kernel
theorem z000110_5 : ∀ k < 6, EE.z (fun i => (ps 5 k 0 0 0 1 1 0 i : ℤ)) = 0 := by decide +kernel
theorem z000110 : ∀ y2 < 6, ∀ y3 < 6, EE.z (fun i => (ps y2 y3 0 0 0 1 1 0 i : ℤ)) = 0 := by
  intro y2 h; interval_cases y2
  · exact z000110_0
  · exact z000110_1
  · exact z000110_2
  · exact z000110_3
  · exact z000110_4
  · exact z000110_5
theorem z000111_0 : ∀ k < 6, EE.z (fun i => (ps 0 k 0 0 0 1 1 1 i : ℤ)) = 0 := by decide +kernel
theorem z000111_1 : ∀ k < 6, EE.z (fun i => (ps 1 k 0 0 0 1 1 1 i : ℤ)) = 0 := by decide +kernel
theorem z000111_2 : ∀ k < 6, EE.z (fun i => (ps 2 k 0 0 0 1 1 1 i : ℤ)) = 0 := by decide +kernel
theorem z000111_3 : ∀ k < 6, EE.z (fun i => (ps 3 k 0 0 0 1 1 1 i : ℤ)) = 0 := by decide +kernel
theorem z000111_4 : ∀ k < 6, EE.z (fun i => (ps 4 k 0 0 0 1 1 1 i : ℤ)) = 0 := by decide +kernel
theorem z000111_5 : ∀ k < 6, EE.z (fun i => (ps 5 k 0 0 0 1 1 1 i : ℤ)) = 0 := by decide +kernel
theorem z000111 : ∀ y2 < 6, ∀ y3 < 6, EE.z (fun i => (ps y2 y3 0 0 0 1 1 1 i : ℤ)) = 0 := by
  intro y2 h; interval_cases y2
  · exact z000111_0
  · exact z000111_1
  · exact z000111_2
  · exact z000111_3
  · exact z000111_4
  · exact z000111_5
theorem z001000_0 : ∀ k < 6, EE.z (fun i => (ps 0 k 0 0 1 0 0 0 i : ℤ)) = 0 := by decide +kernel
theorem z001000_1 : ∀ k < 6, EE.z (fun i => (ps 1 k 0 0 1 0 0 0 i : ℤ)) = 0 := by decide +kernel
theorem z001000_2 : ∀ k < 6, EE.z (fun i => (ps 2 k 0 0 1 0 0 0 i : ℤ)) = 0 := by decide +kernel
theorem z001000_3 : ∀ k < 6, EE.z (fun i => (ps 3 k 0 0 1 0 0 0 i : ℤ)) = 0 := by decide +kernel
theorem z001000_4 : ∀ k < 6, EE.z (fun i => (ps 4 k 0 0 1 0 0 0 i : ℤ)) = 0 := by decide +kernel
theorem z001000_5 : ∀ k < 6, EE.z (fun i => (ps 5 k 0 0 1 0 0 0 i : ℤ)) = 0 := by decide +kernel
theorem z001000 : ∀ y2 < 6, ∀ y3 < 6, EE.z (fun i => (ps y2 y3 0 0 1 0 0 0 i : ℤ)) = 0 := by
  intro y2 h; interval_cases y2
  · exact z001000_0
  · exact z001000_1
  · exact z001000_2
  · exact z001000_3
  · exact z001000_4
  · exact z001000_5
theorem z001001_0 : ∀ k < 6, EE.z (fun i => (ps 0 k 0 0 1 0 0 1 i : ℤ)) = 0 := by decide +kernel
theorem z001001_1 : ∀ k < 6, EE.z (fun i => (ps 1 k 0 0 1 0 0 1 i : ℤ)) = 0 := by decide +kernel
theorem z001001_2 : ∀ k < 6, EE.z (fun i => (ps 2 k 0 0 1 0 0 1 i : ℤ)) = 0 := by decide +kernel
theorem z001001_3 : ∀ k < 6, EE.z (fun i => (ps 3 k 0 0 1 0 0 1 i : ℤ)) = 0 := by decide +kernel
theorem z001001_4 : ∀ k < 6, EE.z (fun i => (ps 4 k 0 0 1 0 0 1 i : ℤ)) = 0 := by decide +kernel
theorem z001001_5 : ∀ k < 6, EE.z (fun i => (ps 5 k 0 0 1 0 0 1 i : ℤ)) = 0 := by decide +kernel
theorem z001001 : ∀ y2 < 6, ∀ y3 < 6, EE.z (fun i => (ps y2 y3 0 0 1 0 0 1 i : ℤ)) = 0 := by
  intro y2 h; interval_cases y2
  · exact z001001_0
  · exact z001001_1
  · exact z001001_2
  · exact z001001_3
  · exact z001001_4
  · exact z001001_5
theorem z001010_0 : ∀ k < 6, EE.z (fun i => (ps 0 k 0 0 1 0 1 0 i : ℤ)) = 0 := by decide +kernel
theorem z001010_1 : ∀ k < 6, EE.z (fun i => (ps 1 k 0 0 1 0 1 0 i : ℤ)) = 0 := by decide +kernel
theorem z001010_2 : ∀ k < 6, EE.z (fun i => (ps 2 k 0 0 1 0 1 0 i : ℤ)) = 0 := by decide +kernel
theorem z001010_3 : ∀ k < 6, EE.z (fun i => (ps 3 k 0 0 1 0 1 0 i : ℤ)) = 0 := by decide +kernel
theorem z001010_4 : ∀ k < 6, EE.z (fun i => (ps 4 k 0 0 1 0 1 0 i : ℤ)) = 0 := by decide +kernel
theorem z001010_5 : ∀ k < 6, EE.z (fun i => (ps 5 k 0 0 1 0 1 0 i : ℤ)) = 0 := by decide +kernel
theorem z001010 : ∀ y2 < 6, ∀ y3 < 6, EE.z (fun i => (ps y2 y3 0 0 1 0 1 0 i : ℤ)) = 0 := by
  intro y2 h; interval_cases y2
  · exact z001010_0
  · exact z001010_1
  · exact z001010_2
  · exact z001010_3
  · exact z001010_4
  · exact z001010_5
theorem z001011_0 : ∀ k < 6, EE.z (fun i => (ps 0 k 0 0 1 0 1 1 i : ℤ)) = 0 := by decide +kernel
theorem z001011_1 : ∀ k < 6, EE.z (fun i => (ps 1 k 0 0 1 0 1 1 i : ℤ)) = 0 := by decide +kernel
theorem z001011_2 : ∀ k < 6, EE.z (fun i => (ps 2 k 0 0 1 0 1 1 i : ℤ)) = 0 := by decide +kernel
theorem z001011_3 : ∀ k < 6, EE.z (fun i => (ps 3 k 0 0 1 0 1 1 i : ℤ)) = 0 := by decide +kernel
theorem z001011_4 : ∀ k < 6, EE.z (fun i => (ps 4 k 0 0 1 0 1 1 i : ℤ)) = 0 := by decide +kernel
theorem z001011_5 : ∀ k < 6, EE.z (fun i => (ps 5 k 0 0 1 0 1 1 i : ℤ)) = 0 := by decide +kernel
theorem z001011 : ∀ y2 < 6, ∀ y3 < 6, EE.z (fun i => (ps y2 y3 0 0 1 0 1 1 i : ℤ)) = 0 := by
  intro y2 h; interval_cases y2
  · exact z001011_0
  · exact z001011_1
  · exact z001011_2
  · exact z001011_3
  · exact z001011_4
  · exact z001011_5
theorem z001100_0 : ∀ k < 6, EE.z (fun i => (ps 0 k 0 0 1 1 0 0 i : ℤ)) = 0 := by decide +kernel
theorem z001100_1 : ∀ k < 6, EE.z (fun i => (ps 1 k 0 0 1 1 0 0 i : ℤ)) = 0 := by decide +kernel
theorem z001100_2 : ∀ k < 6, EE.z (fun i => (ps 2 k 0 0 1 1 0 0 i : ℤ)) = 0 := by decide +kernel
theorem z001100_3 : ∀ k < 6, EE.z (fun i => (ps 3 k 0 0 1 1 0 0 i : ℤ)) = 0 := by decide +kernel
theorem z001100_4 : ∀ k < 6, EE.z (fun i => (ps 4 k 0 0 1 1 0 0 i : ℤ)) = 0 := by decide +kernel
theorem z001100_5 : ∀ k < 6, EE.z (fun i => (ps 5 k 0 0 1 1 0 0 i : ℤ)) = 0 := by decide +kernel
theorem z001100 : ∀ y2 < 6, ∀ y3 < 6, EE.z (fun i => (ps y2 y3 0 0 1 1 0 0 i : ℤ)) = 0 := by
  intro y2 h; interval_cases y2
  · exact z001100_0
  · exact z001100_1
  · exact z001100_2
  · exact z001100_3
  · exact z001100_4
  · exact z001100_5
theorem z001101_0 : ∀ k < 6, EE.z (fun i => (ps 0 k 0 0 1 1 0 1 i : ℤ)) = 0 := by decide +kernel
theorem z001101_1 : ∀ k < 6, EE.z (fun i => (ps 1 k 0 0 1 1 0 1 i : ℤ)) = 0 := by decide +kernel
theorem z001101_2 : ∀ k < 6, EE.z (fun i => (ps 2 k 0 0 1 1 0 1 i : ℤ)) = 0 := by decide +kernel
theorem z001101_3 : ∀ k < 6, EE.z (fun i => (ps 3 k 0 0 1 1 0 1 i : ℤ)) = 0 := by decide +kernel
theorem z001101_4 : ∀ k < 6, EE.z (fun i => (ps 4 k 0 0 1 1 0 1 i : ℤ)) = 0 := by decide +kernel
theorem z001101_5 : ∀ k < 6, EE.z (fun i => (ps 5 k 0 0 1 1 0 1 i : ℤ)) = 0 := by decide +kernel
theorem z001101 : ∀ y2 < 6, ∀ y3 < 6, EE.z (fun i => (ps y2 y3 0 0 1 1 0 1 i : ℤ)) = 0 := by
  intro y2 h; interval_cases y2
  · exact z001101_0
  · exact z001101_1
  · exact z001101_2
  · exact z001101_3
  · exact z001101_4
  · exact z001101_5
theorem z001110_0 : ∀ k < 6, EE.z (fun i => (ps 0 k 0 0 1 1 1 0 i : ℤ)) = 0 := by decide +kernel
theorem z001110_1 : ∀ k < 6, EE.z (fun i => (ps 1 k 0 0 1 1 1 0 i : ℤ)) = 0 := by decide +kernel
theorem z001110_2 : ∀ k < 6, EE.z (fun i => (ps 2 k 0 0 1 1 1 0 i : ℤ)) = 0 := by decide +kernel
theorem z001110_3 : ∀ k < 6, EE.z (fun i => (ps 3 k 0 0 1 1 1 0 i : ℤ)) = 0 := by decide +kernel
theorem z001110_4 : ∀ k < 6, EE.z (fun i => (ps 4 k 0 0 1 1 1 0 i : ℤ)) = 0 := by decide +kernel
theorem z001110_5 : ∀ k < 6, EE.z (fun i => (ps 5 k 0 0 1 1 1 0 i : ℤ)) = 0 := by decide +kernel
theorem z001110 : ∀ y2 < 6, ∀ y3 < 6, EE.z (fun i => (ps y2 y3 0 0 1 1 1 0 i : ℤ)) = 0 := by
  intro y2 h; interval_cases y2
  · exact z001110_0
  · exact z001110_1
  · exact z001110_2
  · exact z001110_3
  · exact z001110_4
  · exact z001110_5
theorem z001111_0 : ∀ k < 6, EE.z (fun i => (ps 0 k 0 0 1 1 1 1 i : ℤ)) = 0 := by decide +kernel
theorem z001111_1 : ∀ k < 6, EE.z (fun i => (ps 1 k 0 0 1 1 1 1 i : ℤ)) = 0 := by decide +kernel
theorem z001111_2 : ∀ k < 6, EE.z (fun i => (ps 2 k 0 0 1 1 1 1 i : ℤ)) = 0 := by decide +kernel
theorem z001111_3 : ∀ k < 6, EE.z (fun i => (ps 3 k 0 0 1 1 1 1 i : ℤ)) = 0 := by decide +kernel
theorem z001111_4 : ∀ k < 6, EE.z (fun i => (ps 4 k 0 0 1 1 1 1 i : ℤ)) = 0 := by decide +kernel
theorem z001111_5 : ∀ k < 6, EE.z (fun i => (ps 5 k 0 0 1 1 1 1 i : ℤ)) = 0 := by decide +kernel
theorem z001111 : ∀ y2 < 6, ∀ y3 < 6, EE.z (fun i => (ps y2 y3 0 0 1 1 1 1 i : ℤ)) = 0 := by
  intro y2 h; interval_cases y2
  · exact z001111_0
  · exact z001111_1
  · exact z001111_2
  · exact z001111_3
  · exact z001111_4
  · exact z001111_5

end Three.NF
