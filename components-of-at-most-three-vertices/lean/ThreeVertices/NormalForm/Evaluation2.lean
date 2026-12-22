import ThreeVertices.NormalForm.TestPoints

/-! # Normal form: kernel evaluations, part 2 of 4 -/

open KGW KGW.PS

namespace Three.NF
set_option maxRecDepth 100000

theorem z010000_0 : ∀ k < 6, EE.z (fun i => (ps 0 k 0 1 0 0 0 0 i : ℤ)) = 0 := by decide +kernel
theorem z010000_1 : ∀ k < 6, EE.z (fun i => (ps 1 k 0 1 0 0 0 0 i : ℤ)) = 0 := by decide +kernel
theorem z010000_2 : ∀ k < 6, EE.z (fun i => (ps 2 k 0 1 0 0 0 0 i : ℤ)) = 0 := by decide +kernel
theorem z010000_3 : ∀ k < 6, EE.z (fun i => (ps 3 k 0 1 0 0 0 0 i : ℤ)) = 0 := by decide +kernel
theorem z010000_4 : ∀ k < 6, EE.z (fun i => (ps 4 k 0 1 0 0 0 0 i : ℤ)) = 0 := by decide +kernel
theorem z010000_5 : ∀ k < 6, EE.z (fun i => (ps 5 k 0 1 0 0 0 0 i : ℤ)) = 0 := by decide +kernel
theorem z010000 : ∀ y2 < 6, ∀ y3 < 6, EE.z (fun i => (ps y2 y3 0 1 0 0 0 0 i : ℤ)) = 0 := by
  intro y2 h; interval_cases y2
  · exact z010000_0
  · exact z010000_1
  · exact z010000_2
  · exact z010000_3
  · exact z010000_4
  · exact z010000_5
theorem z010001_0 : ∀ k < 6, EE.z (fun i => (ps 0 k 0 1 0 0 0 1 i : ℤ)) = 0 := by decide +kernel
theorem z010001_1 : ∀ k < 6, EE.z (fun i => (ps 1 k 0 1 0 0 0 1 i : ℤ)) = 0 := by decide +kernel
theorem z010001_2 : ∀ k < 6, EE.z (fun i => (ps 2 k 0 1 0 0 0 1 i : ℤ)) = 0 := by decide +kernel
theorem z010001_3 : ∀ k < 6, EE.z (fun i => (ps 3 k 0 1 0 0 0 1 i : ℤ)) = 0 := by decide +kernel
theorem z010001_4 : ∀ k < 6, EE.z (fun i => (ps 4 k 0 1 0 0 0 1 i : ℤ)) = 0 := by decide +kernel
theorem z010001_5 : ∀ k < 6, EE.z (fun i => (ps 5 k 0 1 0 0 0 1 i : ℤ)) = 0 := by decide +kernel
theorem z010001 : ∀ y2 < 6, ∀ y3 < 6, EE.z (fun i => (ps y2 y3 0 1 0 0 0 1 i : ℤ)) = 0 := by
  intro y2 h; interval_cases y2
  · exact z010001_0
  · exact z010001_1
  · exact z010001_2
  · exact z010001_3
  · exact z010001_4
  · exact z010001_5
theorem z010010_0 : ∀ k < 6, EE.z (fun i => (ps 0 k 0 1 0 0 1 0 i : ℤ)) = 0 := by decide +kernel
theorem z010010_1 : ∀ k < 6, EE.z (fun i => (ps 1 k 0 1 0 0 1 0 i : ℤ)) = 0 := by decide +kernel
theorem z010010_2 : ∀ k < 6, EE.z (fun i => (ps 2 k 0 1 0 0 1 0 i : ℤ)) = 0 := by decide +kernel
theorem z010010_3 : ∀ k < 6, EE.z (fun i => (ps 3 k 0 1 0 0 1 0 i : ℤ)) = 0 := by decide +kernel
theorem z010010_4 : ∀ k < 6, EE.z (fun i => (ps 4 k 0 1 0 0 1 0 i : ℤ)) = 0 := by decide +kernel
theorem z010010_5 : ∀ k < 6, EE.z (fun i => (ps 5 k 0 1 0 0 1 0 i : ℤ)) = 0 := by decide +kernel
theorem z010010 : ∀ y2 < 6, ∀ y3 < 6, EE.z (fun i => (ps y2 y3 0 1 0 0 1 0 i : ℤ)) = 0 := by
  intro y2 h; interval_cases y2
  · exact z010010_0
  · exact z010010_1
  · exact z010010_2
  · exact z010010_3
  · exact z010010_4
  · exact z010010_5
theorem z010011_0 : ∀ k < 6, EE.z (fun i => (ps 0 k 0 1 0 0 1 1 i : ℤ)) = 0 := by decide +kernel
theorem z010011_1 : ∀ k < 6, EE.z (fun i => (ps 1 k 0 1 0 0 1 1 i : ℤ)) = 0 := by decide +kernel
theorem z010011_2 : ∀ k < 6, EE.z (fun i => (ps 2 k 0 1 0 0 1 1 i : ℤ)) = 0 := by decide +kernel
theorem z010011_3 : ∀ k < 6, EE.z (fun i => (ps 3 k 0 1 0 0 1 1 i : ℤ)) = 0 := by decide +kernel
theorem z010011_4 : ∀ k < 6, EE.z (fun i => (ps 4 k 0 1 0 0 1 1 i : ℤ)) = 0 := by decide +kernel
theorem z010011_5 : ∀ k < 6, EE.z (fun i => (ps 5 k 0 1 0 0 1 1 i : ℤ)) = 0 := by decide +kernel
theorem z010011 : ∀ y2 < 6, ∀ y3 < 6, EE.z (fun i => (ps y2 y3 0 1 0 0 1 1 i : ℤ)) = 0 := by
  intro y2 h; interval_cases y2
  · exact z010011_0
  · exact z010011_1
  · exact z010011_2
  · exact z010011_3
  · exact z010011_4
  · exact z010011_5
theorem z010100_0 : ∀ k < 6, EE.z (fun i => (ps 0 k 0 1 0 1 0 0 i : ℤ)) = 0 := by decide +kernel
theorem z010100_1 : ∀ k < 6, EE.z (fun i => (ps 1 k 0 1 0 1 0 0 i : ℤ)) = 0 := by decide +kernel
theorem z010100_2 : ∀ k < 6, EE.z (fun i => (ps 2 k 0 1 0 1 0 0 i : ℤ)) = 0 := by decide +kernel
theorem z010100_3 : ∀ k < 6, EE.z (fun i => (ps 3 k 0 1 0 1 0 0 i : ℤ)) = 0 := by decide +kernel
theorem z010100_4 : ∀ k < 6, EE.z (fun i => (ps 4 k 0 1 0 1 0 0 i : ℤ)) = 0 := by decide +kernel
theorem z010100_5 : ∀ k < 6, EE.z (fun i => (ps 5 k 0 1 0 1 0 0 i : ℤ)) = 0 := by decide +kernel
theorem z010100 : ∀ y2 < 6, ∀ y3 < 6, EE.z (fun i => (ps y2 y3 0 1 0 1 0 0 i : ℤ)) = 0 := by
  intro y2 h; interval_cases y2
  · exact z010100_0
  · exact z010100_1
  · exact z010100_2
  · exact z010100_3
  · exact z010100_4
  · exact z010100_5
theorem z010101_0 : ∀ k < 6, EE.z (fun i => (ps 0 k 0 1 0 1 0 1 i : ℤ)) = 0 := by decide +kernel
theorem z010101_1 : ∀ k < 6, EE.z (fun i => (ps 1 k 0 1 0 1 0 1 i : ℤ)) = 0 := by decide +kernel
theorem z010101_2 : ∀ k < 6, EE.z (fun i => (ps 2 k 0 1 0 1 0 1 i : ℤ)) = 0 := by decide +kernel
theorem z010101_3 : ∀ k < 6, EE.z (fun i => (ps 3 k 0 1 0 1 0 1 i : ℤ)) = 0 := by decide +kernel
theorem z010101_4 : ∀ k < 6, EE.z (fun i => (ps 4 k 0 1 0 1 0 1 i : ℤ)) = 0 := by decide +kernel
theorem z010101_5 : ∀ k < 6, EE.z (fun i => (ps 5 k 0 1 0 1 0 1 i : ℤ)) = 0 := by decide +kernel
theorem z010101 : ∀ y2 < 6, ∀ y3 < 6, EE.z (fun i => (ps y2 y3 0 1 0 1 0 1 i : ℤ)) = 0 := by
  intro y2 h; interval_cases y2
  · exact z010101_0
  · exact z010101_1
  · exact z010101_2
  · exact z010101_3
  · exact z010101_4
  · exact z010101_5
theorem z010110_0 : ∀ k < 6, EE.z (fun i => (ps 0 k 0 1 0 1 1 0 i : ℤ)) = 0 := by decide +kernel
theorem z010110_1 : ∀ k < 6, EE.z (fun i => (ps 1 k 0 1 0 1 1 0 i : ℤ)) = 0 := by decide +kernel
theorem z010110_2 : ∀ k < 6, EE.z (fun i => (ps 2 k 0 1 0 1 1 0 i : ℤ)) = 0 := by decide +kernel
theorem z010110_3 : ∀ k < 6, EE.z (fun i => (ps 3 k 0 1 0 1 1 0 i : ℤ)) = 0 := by decide +kernel
theorem z010110_4 : ∀ k < 6, EE.z (fun i => (ps 4 k 0 1 0 1 1 0 i : ℤ)) = 0 := by decide +kernel
theorem z010110_5 : ∀ k < 6, EE.z (fun i => (ps 5 k 0 1 0 1 1 0 i : ℤ)) = 0 := by decide +kernel
theorem z010110 : ∀ y2 < 6, ∀ y3 < 6, EE.z (fun i => (ps y2 y3 0 1 0 1 1 0 i : ℤ)) = 0 := by
  intro y2 h; interval_cases y2
  · exact z010110_0
  · exact z010110_1
  · exact z010110_2
  · exact z010110_3
  · exact z010110_4
  · exact z010110_5
theorem z010111_0 : ∀ k < 6, EE.z (fun i => (ps 0 k 0 1 0 1 1 1 i : ℤ)) = 0 := by decide +kernel
theorem z010111_1 : ∀ k < 6, EE.z (fun i => (ps 1 k 0 1 0 1 1 1 i : ℤ)) = 0 := by decide +kernel
theorem z010111_2 : ∀ k < 6, EE.z (fun i => (ps 2 k 0 1 0 1 1 1 i : ℤ)) = 0 := by decide +kernel
theorem z010111_3 : ∀ k < 6, EE.z (fun i => (ps 3 k 0 1 0 1 1 1 i : ℤ)) = 0 := by decide +kernel
theorem z010111_4 : ∀ k < 6, EE.z (fun i => (ps 4 k 0 1 0 1 1 1 i : ℤ)) = 0 := by decide +kernel
theorem z010111_5 : ∀ k < 6, EE.z (fun i => (ps 5 k 0 1 0 1 1 1 i : ℤ)) = 0 := by decide +kernel
theorem z010111 : ∀ y2 < 6, ∀ y3 < 6, EE.z (fun i => (ps y2 y3 0 1 0 1 1 1 i : ℤ)) = 0 := by
  intro y2 h; interval_cases y2
  · exact z010111_0
  · exact z010111_1
  · exact z010111_2
  · exact z010111_3
  · exact z010111_4
  · exact z010111_5
theorem z011000_0 : ∀ k < 6, EE.z (fun i => (ps 0 k 0 1 1 0 0 0 i : ℤ)) = 0 := by decide +kernel
theorem z011000_1 : ∀ k < 6, EE.z (fun i => (ps 1 k 0 1 1 0 0 0 i : ℤ)) = 0 := by decide +kernel
theorem z011000_2 : ∀ k < 6, EE.z (fun i => (ps 2 k 0 1 1 0 0 0 i : ℤ)) = 0 := by decide +kernel
theorem z011000_3 : ∀ k < 6, EE.z (fun i => (ps 3 k 0 1 1 0 0 0 i : ℤ)) = 0 := by decide +kernel
theorem z011000_4 : ∀ k < 6, EE.z (fun i => (ps 4 k 0 1 1 0 0 0 i : ℤ)) = 0 := by decide +kernel
theorem z011000_5 : ∀ k < 6, EE.z (fun i => (ps 5 k 0 1 1 0 0 0 i : ℤ)) = 0 := by decide +kernel
theorem z011000 : ∀ y2 < 6, ∀ y3 < 6, EE.z (fun i => (ps y2 y3 0 1 1 0 0 0 i : ℤ)) = 0 := by
  intro y2 h; interval_cases y2
  · exact z011000_0
  · exact z011000_1
  · exact z011000_2
  · exact z011000_3
  · exact z011000_4
  · exact z011000_5
theorem z011001_0 : ∀ k < 6, EE.z (fun i => (ps 0 k 0 1 1 0 0 1 i : ℤ)) = 0 := by decide +kernel
theorem z011001_1 : ∀ k < 6, EE.z (fun i => (ps 1 k 0 1 1 0 0 1 i : ℤ)) = 0 := by decide +kernel
theorem z011001_2 : ∀ k < 6, EE.z (fun i => (ps 2 k 0 1 1 0 0 1 i : ℤ)) = 0 := by decide +kernel
theorem z011001_3 : ∀ k < 6, EE.z (fun i => (ps 3 k 0 1 1 0 0 1 i : ℤ)) = 0 := by decide +kernel
theorem z011001_4 : ∀ k < 6, EE.z (fun i => (ps 4 k 0 1 1 0 0 1 i : ℤ)) = 0 := by decide +kernel
theorem z011001_5 : ∀ k < 6, EE.z (fun i => (ps 5 k 0 1 1 0 0 1 i : ℤ)) = 0 := by decide +kernel
theorem z011001 : ∀ y2 < 6, ∀ y3 < 6, EE.z (fun i => (ps y2 y3 0 1 1 0 0 1 i : ℤ)) = 0 := by
  intro y2 h; interval_cases y2
  · exact z011001_0
  · exact z011001_1
  · exact z011001_2
  · exact z011001_3
  · exact z011001_4
  · exact z011001_5
theorem z011010_0 : ∀ k < 6, EE.z (fun i => (ps 0 k 0 1 1 0 1 0 i : ℤ)) = 0 := by decide +kernel
theorem z011010_1 : ∀ k < 6, EE.z (fun i => (ps 1 k 0 1 1 0 1 0 i : ℤ)) = 0 := by decide +kernel
theorem z011010_2 : ∀ k < 6, EE.z (fun i => (ps 2 k 0 1 1 0 1 0 i : ℤ)) = 0 := by decide +kernel
theorem z011010_3 : ∀ k < 6, EE.z (fun i => (ps 3 k 0 1 1 0 1 0 i : ℤ)) = 0 := by decide +kernel
theorem z011010_4 : ∀ k < 6, EE.z (fun i => (ps 4 k 0 1 1 0 1 0 i : ℤ)) = 0 := by decide +kernel
theorem z011010_5 : ∀ k < 6, EE.z (fun i => (ps 5 k 0 1 1 0 1 0 i : ℤ)) = 0 := by decide +kernel
theorem z011010 : ∀ y2 < 6, ∀ y3 < 6, EE.z (fun i => (ps y2 y3 0 1 1 0 1 0 i : ℤ)) = 0 := by
  intro y2 h; interval_cases y2
  · exact z011010_0
  · exact z011010_1
  · exact z011010_2
  · exact z011010_3
  · exact z011010_4
  · exact z011010_5
theorem z011011_0 : ∀ k < 6, EE.z (fun i => (ps 0 k 0 1 1 0 1 1 i : ℤ)) = 0 := by decide +kernel
theorem z011011_1 : ∀ k < 6, EE.z (fun i => (ps 1 k 0 1 1 0 1 1 i : ℤ)) = 0 := by decide +kernel
theorem z011011_2 : ∀ k < 6, EE.z (fun i => (ps 2 k 0 1 1 0 1 1 i : ℤ)) = 0 := by decide +kernel
theorem z011011_3 : ∀ k < 6, EE.z (fun i => (ps 3 k 0 1 1 0 1 1 i : ℤ)) = 0 := by decide +kernel
theorem z011011_4 : ∀ k < 6, EE.z (fun i => (ps 4 k 0 1 1 0 1 1 i : ℤ)) = 0 := by decide +kernel
theorem z011011_5 : ∀ k < 6, EE.z (fun i => (ps 5 k 0 1 1 0 1 1 i : ℤ)) = 0 := by decide +kernel
theorem z011011 : ∀ y2 < 6, ∀ y3 < 6, EE.z (fun i => (ps y2 y3 0 1 1 0 1 1 i : ℤ)) = 0 := by
  intro y2 h; interval_cases y2
  · exact z011011_0
  · exact z011011_1
  · exact z011011_2
  · exact z011011_3
  · exact z011011_4
  · exact z011011_5
theorem z011100_0 : ∀ k < 6, EE.z (fun i => (ps 0 k 0 1 1 1 0 0 i : ℤ)) = 0 := by decide +kernel
theorem z011100_1 : ∀ k < 6, EE.z (fun i => (ps 1 k 0 1 1 1 0 0 i : ℤ)) = 0 := by decide +kernel
theorem z011100_2 : ∀ k < 6, EE.z (fun i => (ps 2 k 0 1 1 1 0 0 i : ℤ)) = 0 := by decide +kernel
theorem z011100_3 : ∀ k < 6, EE.z (fun i => (ps 3 k 0 1 1 1 0 0 i : ℤ)) = 0 := by decide +kernel
theorem z011100_4 : ∀ k < 6, EE.z (fun i => (ps 4 k 0 1 1 1 0 0 i : ℤ)) = 0 := by decide +kernel
theorem z011100_5 : ∀ k < 6, EE.z (fun i => (ps 5 k 0 1 1 1 0 0 i : ℤ)) = 0 := by decide +kernel
theorem z011100 : ∀ y2 < 6, ∀ y3 < 6, EE.z (fun i => (ps y2 y3 0 1 1 1 0 0 i : ℤ)) = 0 := by
  intro y2 h; interval_cases y2
  · exact z011100_0
  · exact z011100_1
  · exact z011100_2
  · exact z011100_3
  · exact z011100_4
  · exact z011100_5
theorem z011101_0 : ∀ k < 6, EE.z (fun i => (ps 0 k 0 1 1 1 0 1 i : ℤ)) = 0 := by decide +kernel
theorem z011101_1 : ∀ k < 6, EE.z (fun i => (ps 1 k 0 1 1 1 0 1 i : ℤ)) = 0 := by decide +kernel
theorem z011101_2 : ∀ k < 6, EE.z (fun i => (ps 2 k 0 1 1 1 0 1 i : ℤ)) = 0 := by decide +kernel
theorem z011101_3 : ∀ k < 6, EE.z (fun i => (ps 3 k 0 1 1 1 0 1 i : ℤ)) = 0 := by decide +kernel
theorem z011101_4 : ∀ k < 6, EE.z (fun i => (ps 4 k 0 1 1 1 0 1 i : ℤ)) = 0 := by decide +kernel
theorem z011101_5 : ∀ k < 6, EE.z (fun i => (ps 5 k 0 1 1 1 0 1 i : ℤ)) = 0 := by decide +kernel
theorem z011101 : ∀ y2 < 6, ∀ y3 < 6, EE.z (fun i => (ps y2 y3 0 1 1 1 0 1 i : ℤ)) = 0 := by
  intro y2 h; interval_cases y2
  · exact z011101_0
  · exact z011101_1
  · exact z011101_2
  · exact z011101_3
  · exact z011101_4
  · exact z011101_5
theorem z011110_0 : ∀ k < 6, EE.z (fun i => (ps 0 k 0 1 1 1 1 0 i : ℤ)) = 0 := by decide +kernel
theorem z011110_1 : ∀ k < 6, EE.z (fun i => (ps 1 k 0 1 1 1 1 0 i : ℤ)) = 0 := by decide +kernel
theorem z011110_2 : ∀ k < 6, EE.z (fun i => (ps 2 k 0 1 1 1 1 0 i : ℤ)) = 0 := by decide +kernel
theorem z011110_3 : ∀ k < 6, EE.z (fun i => (ps 3 k 0 1 1 1 1 0 i : ℤ)) = 0 := by decide +kernel
theorem z011110_4 : ∀ k < 6, EE.z (fun i => (ps 4 k 0 1 1 1 1 0 i : ℤ)) = 0 := by decide +kernel
theorem z011110_5 : ∀ k < 6, EE.z (fun i => (ps 5 k 0 1 1 1 1 0 i : ℤ)) = 0 := by decide +kernel
theorem z011110 : ∀ y2 < 6, ∀ y3 < 6, EE.z (fun i => (ps y2 y3 0 1 1 1 1 0 i : ℤ)) = 0 := by
  intro y2 h; interval_cases y2
  · exact z011110_0
  · exact z011110_1
  · exact z011110_2
  · exact z011110_3
  · exact z011110_4
  · exact z011110_5
theorem z011111_0 : ∀ k < 6, EE.z (fun i => (ps 0 k 0 1 1 1 1 1 i : ℤ)) = 0 := by decide +kernel
theorem z011111_1 : ∀ k < 6, EE.z (fun i => (ps 1 k 0 1 1 1 1 1 i : ℤ)) = 0 := by decide +kernel
theorem z011111_2 : ∀ k < 6, EE.z (fun i => (ps 2 k 0 1 1 1 1 1 i : ℤ)) = 0 := by decide +kernel
theorem z011111_3 : ∀ k < 6, EE.z (fun i => (ps 3 k 0 1 1 1 1 1 i : ℤ)) = 0 := by decide +kernel
theorem z011111_4 : ∀ k < 6, EE.z (fun i => (ps 4 k 0 1 1 1 1 1 i : ℤ)) = 0 := by decide +kernel
theorem z011111_5 : ∀ k < 6, EE.z (fun i => (ps 5 k 0 1 1 1 1 1 i : ℤ)) = 0 := by decide +kernel
theorem z011111 : ∀ y2 < 6, ∀ y3 < 6, EE.z (fun i => (ps y2 y3 0 1 1 1 1 1 i : ℤ)) = 0 := by
  intro y2 h; interval_cases y2
  · exact z011111_0
  · exact z011111_1
  · exact z011111_2
  · exact z011111_3
  · exact z011111_4
  · exact z011111_5

end Three.NF
