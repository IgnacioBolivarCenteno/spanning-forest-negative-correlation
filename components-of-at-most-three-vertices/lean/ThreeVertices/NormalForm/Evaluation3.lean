import ThreeVertices.NormalForm.TestPoints

/-! # Normal form: kernel evaluations, part 3 of 4 -/

open KGW KGW.PS

namespace Three.NF
set_option maxRecDepth 100000

theorem z100000_0 : ∀ k < 6, EE.z (fun i => (ps 0 k 1 0 0 0 0 0 i : ℤ)) = 0 := by decide +kernel
theorem z100000_1 : ∀ k < 6, EE.z (fun i => (ps 1 k 1 0 0 0 0 0 i : ℤ)) = 0 := by decide +kernel
theorem z100000_2 : ∀ k < 6, EE.z (fun i => (ps 2 k 1 0 0 0 0 0 i : ℤ)) = 0 := by decide +kernel
theorem z100000_3 : ∀ k < 6, EE.z (fun i => (ps 3 k 1 0 0 0 0 0 i : ℤ)) = 0 := by decide +kernel
theorem z100000_4 : ∀ k < 6, EE.z (fun i => (ps 4 k 1 0 0 0 0 0 i : ℤ)) = 0 := by decide +kernel
theorem z100000_5 : ∀ k < 6, EE.z (fun i => (ps 5 k 1 0 0 0 0 0 i : ℤ)) = 0 := by decide +kernel
theorem z100000 : ∀ y2 < 6, ∀ y3 < 6, EE.z (fun i => (ps y2 y3 1 0 0 0 0 0 i : ℤ)) = 0 := by
  intro y2 h; interval_cases y2
  · exact z100000_0
  · exact z100000_1
  · exact z100000_2
  · exact z100000_3
  · exact z100000_4
  · exact z100000_5
theorem z100001_0 : ∀ k < 6, EE.z (fun i => (ps 0 k 1 0 0 0 0 1 i : ℤ)) = 0 := by decide +kernel
theorem z100001_1 : ∀ k < 6, EE.z (fun i => (ps 1 k 1 0 0 0 0 1 i : ℤ)) = 0 := by decide +kernel
theorem z100001_2 : ∀ k < 6, EE.z (fun i => (ps 2 k 1 0 0 0 0 1 i : ℤ)) = 0 := by decide +kernel
theorem z100001_3 : ∀ k < 6, EE.z (fun i => (ps 3 k 1 0 0 0 0 1 i : ℤ)) = 0 := by decide +kernel
theorem z100001_4 : ∀ k < 6, EE.z (fun i => (ps 4 k 1 0 0 0 0 1 i : ℤ)) = 0 := by decide +kernel
theorem z100001_5 : ∀ k < 6, EE.z (fun i => (ps 5 k 1 0 0 0 0 1 i : ℤ)) = 0 := by decide +kernel
theorem z100001 : ∀ y2 < 6, ∀ y3 < 6, EE.z (fun i => (ps y2 y3 1 0 0 0 0 1 i : ℤ)) = 0 := by
  intro y2 h; interval_cases y2
  · exact z100001_0
  · exact z100001_1
  · exact z100001_2
  · exact z100001_3
  · exact z100001_4
  · exact z100001_5
theorem z100010_0 : ∀ k < 6, EE.z (fun i => (ps 0 k 1 0 0 0 1 0 i : ℤ)) = 0 := by decide +kernel
theorem z100010_1 : ∀ k < 6, EE.z (fun i => (ps 1 k 1 0 0 0 1 0 i : ℤ)) = 0 := by decide +kernel
theorem z100010_2 : ∀ k < 6, EE.z (fun i => (ps 2 k 1 0 0 0 1 0 i : ℤ)) = 0 := by decide +kernel
theorem z100010_3 : ∀ k < 6, EE.z (fun i => (ps 3 k 1 0 0 0 1 0 i : ℤ)) = 0 := by decide +kernel
theorem z100010_4 : ∀ k < 6, EE.z (fun i => (ps 4 k 1 0 0 0 1 0 i : ℤ)) = 0 := by decide +kernel
theorem z100010_5 : ∀ k < 6, EE.z (fun i => (ps 5 k 1 0 0 0 1 0 i : ℤ)) = 0 := by decide +kernel
theorem z100010 : ∀ y2 < 6, ∀ y3 < 6, EE.z (fun i => (ps y2 y3 1 0 0 0 1 0 i : ℤ)) = 0 := by
  intro y2 h; interval_cases y2
  · exact z100010_0
  · exact z100010_1
  · exact z100010_2
  · exact z100010_3
  · exact z100010_4
  · exact z100010_5
theorem z100011_0 : ∀ k < 6, EE.z (fun i => (ps 0 k 1 0 0 0 1 1 i : ℤ)) = 0 := by decide +kernel
theorem z100011_1 : ∀ k < 6, EE.z (fun i => (ps 1 k 1 0 0 0 1 1 i : ℤ)) = 0 := by decide +kernel
theorem z100011_2 : ∀ k < 6, EE.z (fun i => (ps 2 k 1 0 0 0 1 1 i : ℤ)) = 0 := by decide +kernel
theorem z100011_3 : ∀ k < 6, EE.z (fun i => (ps 3 k 1 0 0 0 1 1 i : ℤ)) = 0 := by decide +kernel
theorem z100011_4 : ∀ k < 6, EE.z (fun i => (ps 4 k 1 0 0 0 1 1 i : ℤ)) = 0 := by decide +kernel
theorem z100011_5 : ∀ k < 6, EE.z (fun i => (ps 5 k 1 0 0 0 1 1 i : ℤ)) = 0 := by decide +kernel
theorem z100011 : ∀ y2 < 6, ∀ y3 < 6, EE.z (fun i => (ps y2 y3 1 0 0 0 1 1 i : ℤ)) = 0 := by
  intro y2 h; interval_cases y2
  · exact z100011_0
  · exact z100011_1
  · exact z100011_2
  · exact z100011_3
  · exact z100011_4
  · exact z100011_5
theorem z100100_0 : ∀ k < 6, EE.z (fun i => (ps 0 k 1 0 0 1 0 0 i : ℤ)) = 0 := by decide +kernel
theorem z100100_1 : ∀ k < 6, EE.z (fun i => (ps 1 k 1 0 0 1 0 0 i : ℤ)) = 0 := by decide +kernel
theorem z100100_2 : ∀ k < 6, EE.z (fun i => (ps 2 k 1 0 0 1 0 0 i : ℤ)) = 0 := by decide +kernel
theorem z100100_3 : ∀ k < 6, EE.z (fun i => (ps 3 k 1 0 0 1 0 0 i : ℤ)) = 0 := by decide +kernel
theorem z100100_4 : ∀ k < 6, EE.z (fun i => (ps 4 k 1 0 0 1 0 0 i : ℤ)) = 0 := by decide +kernel
theorem z100100_5 : ∀ k < 6, EE.z (fun i => (ps 5 k 1 0 0 1 0 0 i : ℤ)) = 0 := by decide +kernel
theorem z100100 : ∀ y2 < 6, ∀ y3 < 6, EE.z (fun i => (ps y2 y3 1 0 0 1 0 0 i : ℤ)) = 0 := by
  intro y2 h; interval_cases y2
  · exact z100100_0
  · exact z100100_1
  · exact z100100_2
  · exact z100100_3
  · exact z100100_4
  · exact z100100_5
theorem z100101_0 : ∀ k < 6, EE.z (fun i => (ps 0 k 1 0 0 1 0 1 i : ℤ)) = 0 := by decide +kernel
theorem z100101_1 : ∀ k < 6, EE.z (fun i => (ps 1 k 1 0 0 1 0 1 i : ℤ)) = 0 := by decide +kernel
theorem z100101_2 : ∀ k < 6, EE.z (fun i => (ps 2 k 1 0 0 1 0 1 i : ℤ)) = 0 := by decide +kernel
theorem z100101_3 : ∀ k < 6, EE.z (fun i => (ps 3 k 1 0 0 1 0 1 i : ℤ)) = 0 := by decide +kernel
theorem z100101_4 : ∀ k < 6, EE.z (fun i => (ps 4 k 1 0 0 1 0 1 i : ℤ)) = 0 := by decide +kernel
theorem z100101_5 : ∀ k < 6, EE.z (fun i => (ps 5 k 1 0 0 1 0 1 i : ℤ)) = 0 := by decide +kernel
theorem z100101 : ∀ y2 < 6, ∀ y3 < 6, EE.z (fun i => (ps y2 y3 1 0 0 1 0 1 i : ℤ)) = 0 := by
  intro y2 h; interval_cases y2
  · exact z100101_0
  · exact z100101_1
  · exact z100101_2
  · exact z100101_3
  · exact z100101_4
  · exact z100101_5
theorem z100110_0 : ∀ k < 6, EE.z (fun i => (ps 0 k 1 0 0 1 1 0 i : ℤ)) = 0 := by decide +kernel
theorem z100110_1 : ∀ k < 6, EE.z (fun i => (ps 1 k 1 0 0 1 1 0 i : ℤ)) = 0 := by decide +kernel
theorem z100110_2 : ∀ k < 6, EE.z (fun i => (ps 2 k 1 0 0 1 1 0 i : ℤ)) = 0 := by decide +kernel
theorem z100110_3 : ∀ k < 6, EE.z (fun i => (ps 3 k 1 0 0 1 1 0 i : ℤ)) = 0 := by decide +kernel
theorem z100110_4 : ∀ k < 6, EE.z (fun i => (ps 4 k 1 0 0 1 1 0 i : ℤ)) = 0 := by decide +kernel
theorem z100110_5 : ∀ k < 6, EE.z (fun i => (ps 5 k 1 0 0 1 1 0 i : ℤ)) = 0 := by decide +kernel
theorem z100110 : ∀ y2 < 6, ∀ y3 < 6, EE.z (fun i => (ps y2 y3 1 0 0 1 1 0 i : ℤ)) = 0 := by
  intro y2 h; interval_cases y2
  · exact z100110_0
  · exact z100110_1
  · exact z100110_2
  · exact z100110_3
  · exact z100110_4
  · exact z100110_5
theorem z100111_0 : ∀ k < 6, EE.z (fun i => (ps 0 k 1 0 0 1 1 1 i : ℤ)) = 0 := by decide +kernel
theorem z100111_1 : ∀ k < 6, EE.z (fun i => (ps 1 k 1 0 0 1 1 1 i : ℤ)) = 0 := by decide +kernel
theorem z100111_2 : ∀ k < 6, EE.z (fun i => (ps 2 k 1 0 0 1 1 1 i : ℤ)) = 0 := by decide +kernel
theorem z100111_3 : ∀ k < 6, EE.z (fun i => (ps 3 k 1 0 0 1 1 1 i : ℤ)) = 0 := by decide +kernel
theorem z100111_4 : ∀ k < 6, EE.z (fun i => (ps 4 k 1 0 0 1 1 1 i : ℤ)) = 0 := by decide +kernel
theorem z100111_5 : ∀ k < 6, EE.z (fun i => (ps 5 k 1 0 0 1 1 1 i : ℤ)) = 0 := by decide +kernel
theorem z100111 : ∀ y2 < 6, ∀ y3 < 6, EE.z (fun i => (ps y2 y3 1 0 0 1 1 1 i : ℤ)) = 0 := by
  intro y2 h; interval_cases y2
  · exact z100111_0
  · exact z100111_1
  · exact z100111_2
  · exact z100111_3
  · exact z100111_4
  · exact z100111_5
theorem z101000_0 : ∀ k < 6, EE.z (fun i => (ps 0 k 1 0 1 0 0 0 i : ℤ)) = 0 := by decide +kernel
theorem z101000_1 : ∀ k < 6, EE.z (fun i => (ps 1 k 1 0 1 0 0 0 i : ℤ)) = 0 := by decide +kernel
theorem z101000_2 : ∀ k < 6, EE.z (fun i => (ps 2 k 1 0 1 0 0 0 i : ℤ)) = 0 := by decide +kernel
theorem z101000_3 : ∀ k < 6, EE.z (fun i => (ps 3 k 1 0 1 0 0 0 i : ℤ)) = 0 := by decide +kernel
theorem z101000_4 : ∀ k < 6, EE.z (fun i => (ps 4 k 1 0 1 0 0 0 i : ℤ)) = 0 := by decide +kernel
theorem z101000_5 : ∀ k < 6, EE.z (fun i => (ps 5 k 1 0 1 0 0 0 i : ℤ)) = 0 := by decide +kernel
theorem z101000 : ∀ y2 < 6, ∀ y3 < 6, EE.z (fun i => (ps y2 y3 1 0 1 0 0 0 i : ℤ)) = 0 := by
  intro y2 h; interval_cases y2
  · exact z101000_0
  · exact z101000_1
  · exact z101000_2
  · exact z101000_3
  · exact z101000_4
  · exact z101000_5
theorem z101001_0 : ∀ k < 6, EE.z (fun i => (ps 0 k 1 0 1 0 0 1 i : ℤ)) = 0 := by decide +kernel
theorem z101001_1 : ∀ k < 6, EE.z (fun i => (ps 1 k 1 0 1 0 0 1 i : ℤ)) = 0 := by decide +kernel
theorem z101001_2 : ∀ k < 6, EE.z (fun i => (ps 2 k 1 0 1 0 0 1 i : ℤ)) = 0 := by decide +kernel
theorem z101001_3 : ∀ k < 6, EE.z (fun i => (ps 3 k 1 0 1 0 0 1 i : ℤ)) = 0 := by decide +kernel
theorem z101001_4 : ∀ k < 6, EE.z (fun i => (ps 4 k 1 0 1 0 0 1 i : ℤ)) = 0 := by decide +kernel
theorem z101001_5 : ∀ k < 6, EE.z (fun i => (ps 5 k 1 0 1 0 0 1 i : ℤ)) = 0 := by decide +kernel
theorem z101001 : ∀ y2 < 6, ∀ y3 < 6, EE.z (fun i => (ps y2 y3 1 0 1 0 0 1 i : ℤ)) = 0 := by
  intro y2 h; interval_cases y2
  · exact z101001_0
  · exact z101001_1
  · exact z101001_2
  · exact z101001_3
  · exact z101001_4
  · exact z101001_5
theorem z101010_0 : ∀ k < 6, EE.z (fun i => (ps 0 k 1 0 1 0 1 0 i : ℤ)) = 0 := by decide +kernel
theorem z101010_1 : ∀ k < 6, EE.z (fun i => (ps 1 k 1 0 1 0 1 0 i : ℤ)) = 0 := by decide +kernel
theorem z101010_2 : ∀ k < 6, EE.z (fun i => (ps 2 k 1 0 1 0 1 0 i : ℤ)) = 0 := by decide +kernel
theorem z101010_3 : ∀ k < 6, EE.z (fun i => (ps 3 k 1 0 1 0 1 0 i : ℤ)) = 0 := by decide +kernel
theorem z101010_4 : ∀ k < 6, EE.z (fun i => (ps 4 k 1 0 1 0 1 0 i : ℤ)) = 0 := by decide +kernel
theorem z101010_5 : ∀ k < 6, EE.z (fun i => (ps 5 k 1 0 1 0 1 0 i : ℤ)) = 0 := by decide +kernel
theorem z101010 : ∀ y2 < 6, ∀ y3 < 6, EE.z (fun i => (ps y2 y3 1 0 1 0 1 0 i : ℤ)) = 0 := by
  intro y2 h; interval_cases y2
  · exact z101010_0
  · exact z101010_1
  · exact z101010_2
  · exact z101010_3
  · exact z101010_4
  · exact z101010_5
theorem z101011_0 : ∀ k < 6, EE.z (fun i => (ps 0 k 1 0 1 0 1 1 i : ℤ)) = 0 := by decide +kernel
theorem z101011_1 : ∀ k < 6, EE.z (fun i => (ps 1 k 1 0 1 0 1 1 i : ℤ)) = 0 := by decide +kernel
theorem z101011_2 : ∀ k < 6, EE.z (fun i => (ps 2 k 1 0 1 0 1 1 i : ℤ)) = 0 := by decide +kernel
theorem z101011_3 : ∀ k < 6, EE.z (fun i => (ps 3 k 1 0 1 0 1 1 i : ℤ)) = 0 := by decide +kernel
theorem z101011_4 : ∀ k < 6, EE.z (fun i => (ps 4 k 1 0 1 0 1 1 i : ℤ)) = 0 := by decide +kernel
theorem z101011_5 : ∀ k < 6, EE.z (fun i => (ps 5 k 1 0 1 0 1 1 i : ℤ)) = 0 := by decide +kernel
theorem z101011 : ∀ y2 < 6, ∀ y3 < 6, EE.z (fun i => (ps y2 y3 1 0 1 0 1 1 i : ℤ)) = 0 := by
  intro y2 h; interval_cases y2
  · exact z101011_0
  · exact z101011_1
  · exact z101011_2
  · exact z101011_3
  · exact z101011_4
  · exact z101011_5
theorem z101100_0 : ∀ k < 6, EE.z (fun i => (ps 0 k 1 0 1 1 0 0 i : ℤ)) = 0 := by decide +kernel
theorem z101100_1 : ∀ k < 6, EE.z (fun i => (ps 1 k 1 0 1 1 0 0 i : ℤ)) = 0 := by decide +kernel
theorem z101100_2 : ∀ k < 6, EE.z (fun i => (ps 2 k 1 0 1 1 0 0 i : ℤ)) = 0 := by decide +kernel
theorem z101100_3 : ∀ k < 6, EE.z (fun i => (ps 3 k 1 0 1 1 0 0 i : ℤ)) = 0 := by decide +kernel
theorem z101100_4 : ∀ k < 6, EE.z (fun i => (ps 4 k 1 0 1 1 0 0 i : ℤ)) = 0 := by decide +kernel
theorem z101100_5 : ∀ k < 6, EE.z (fun i => (ps 5 k 1 0 1 1 0 0 i : ℤ)) = 0 := by decide +kernel
theorem z101100 : ∀ y2 < 6, ∀ y3 < 6, EE.z (fun i => (ps y2 y3 1 0 1 1 0 0 i : ℤ)) = 0 := by
  intro y2 h; interval_cases y2
  · exact z101100_0
  · exact z101100_1
  · exact z101100_2
  · exact z101100_3
  · exact z101100_4
  · exact z101100_5
theorem z101101_0 : ∀ k < 6, EE.z (fun i => (ps 0 k 1 0 1 1 0 1 i : ℤ)) = 0 := by decide +kernel
theorem z101101_1 : ∀ k < 6, EE.z (fun i => (ps 1 k 1 0 1 1 0 1 i : ℤ)) = 0 := by decide +kernel
theorem z101101_2 : ∀ k < 6, EE.z (fun i => (ps 2 k 1 0 1 1 0 1 i : ℤ)) = 0 := by decide +kernel
theorem z101101_3 : ∀ k < 6, EE.z (fun i => (ps 3 k 1 0 1 1 0 1 i : ℤ)) = 0 := by decide +kernel
theorem z101101_4 : ∀ k < 6, EE.z (fun i => (ps 4 k 1 0 1 1 0 1 i : ℤ)) = 0 := by decide +kernel
theorem z101101_5 : ∀ k < 6, EE.z (fun i => (ps 5 k 1 0 1 1 0 1 i : ℤ)) = 0 := by decide +kernel
theorem z101101 : ∀ y2 < 6, ∀ y3 < 6, EE.z (fun i => (ps y2 y3 1 0 1 1 0 1 i : ℤ)) = 0 := by
  intro y2 h; interval_cases y2
  · exact z101101_0
  · exact z101101_1
  · exact z101101_2
  · exact z101101_3
  · exact z101101_4
  · exact z101101_5
theorem z101110_0 : ∀ k < 6, EE.z (fun i => (ps 0 k 1 0 1 1 1 0 i : ℤ)) = 0 := by decide +kernel
theorem z101110_1 : ∀ k < 6, EE.z (fun i => (ps 1 k 1 0 1 1 1 0 i : ℤ)) = 0 := by decide +kernel
theorem z101110_2 : ∀ k < 6, EE.z (fun i => (ps 2 k 1 0 1 1 1 0 i : ℤ)) = 0 := by decide +kernel
theorem z101110_3 : ∀ k < 6, EE.z (fun i => (ps 3 k 1 0 1 1 1 0 i : ℤ)) = 0 := by decide +kernel
theorem z101110_4 : ∀ k < 6, EE.z (fun i => (ps 4 k 1 0 1 1 1 0 i : ℤ)) = 0 := by decide +kernel
theorem z101110_5 : ∀ k < 6, EE.z (fun i => (ps 5 k 1 0 1 1 1 0 i : ℤ)) = 0 := by decide +kernel
theorem z101110 : ∀ y2 < 6, ∀ y3 < 6, EE.z (fun i => (ps y2 y3 1 0 1 1 1 0 i : ℤ)) = 0 := by
  intro y2 h; interval_cases y2
  · exact z101110_0
  · exact z101110_1
  · exact z101110_2
  · exact z101110_3
  · exact z101110_4
  · exact z101110_5
theorem z101111_0 : ∀ k < 6, EE.z (fun i => (ps 0 k 1 0 1 1 1 1 i : ℤ)) = 0 := by decide +kernel
theorem z101111_1 : ∀ k < 6, EE.z (fun i => (ps 1 k 1 0 1 1 1 1 i : ℤ)) = 0 := by decide +kernel
theorem z101111_2 : ∀ k < 6, EE.z (fun i => (ps 2 k 1 0 1 1 1 1 i : ℤ)) = 0 := by decide +kernel
theorem z101111_3 : ∀ k < 6, EE.z (fun i => (ps 3 k 1 0 1 1 1 1 i : ℤ)) = 0 := by decide +kernel
theorem z101111_4 : ∀ k < 6, EE.z (fun i => (ps 4 k 1 0 1 1 1 1 i : ℤ)) = 0 := by decide +kernel
theorem z101111_5 : ∀ k < 6, EE.z (fun i => (ps 5 k 1 0 1 1 1 1 i : ℤ)) = 0 := by decide +kernel
theorem z101111 : ∀ y2 < 6, ∀ y3 < 6, EE.z (fun i => (ps y2 y3 1 0 1 1 1 1 i : ℤ)) = 0 := by
  intro y2 h; interval_cases y2
  · exact z101111_0
  · exact z101111_1
  · exact z101111_2
  · exact z101111_3
  · exact z101111_4
  · exact z101111_5

end Three.NF
