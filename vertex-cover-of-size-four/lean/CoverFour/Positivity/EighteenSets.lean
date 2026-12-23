import CoverFour.Positivity.ShortLists

/-!
# The 18 amplitudes for the edge sets `{az, za', a''z'}`

The tables are checked by the kernel (`decide +kernel`).
-/

namespace CoverFour
variable (x : Fin 3 → Fin 4 → ℝ) (y : Fin 3 → ℝ)

lemma AA_112 : AA x y ![.inl 1, .inl 1, .inl 2] =
    y 1 * x 0 0 * x 1 3 * x 2 3 - y 1 * x 0 3 * x 1 0 * x 2 3 - y 2 * x 0 0 * x 1 2 * x 2 3 + y 2 * x 0 2 * x 1 0 * x 2 3 - y 2 * x 0 2 * x 1 3 * x 2 0 + y 2 * x 0 3 * x 1 2 * x 2 0 := by
  rw [AA_of_list x y 1 1 2 [(1, 1, 0, 3, 3), (-1, 1, 3, 0, 3), (-1, 2, 0, 2, 3), (1, 2, 2, 0, 3), (-1, 2, 2, 3, 0), (1, 2, 3, 2, 0)]
    (by decide +kernel)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring

lemma AA_113 : AA x y ![.inl 1, .inl 1, .inl 3] =
    -y 1 * x 0 0 * x 1 3 * x 2 2 + y 1 * x 0 2 * x 1 3 * x 2 0 + y 1 * x 0 3 * x 1 0 * x 2 2 - y 1 * x 0 3 * x 1 2 * x 2 0 + y 2 * x 0 0 * x 1 2 * x 2 2 - y 2 * x 0 2 * x 1 0 * x 2 2 := by
  rw [AA_of_list x y 1 1 3 [(-1, 1, 0, 3, 2), (1, 1, 2, 3, 0), (1, 1, 3, 0, 2), (-1, 1, 3, 2, 0), (1, 2, 0, 2, 2), (-1, 2, 2, 0, 2)]
    (by decide +kernel)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring

lemma AA_121 : AA x y ![.inl 1, .inl 2, .inl 1] =
    -y 1 * x 0 0 * x 1 3 * x 2 3 + y 1 * x 0 3 * x 1 3 * x 2 0 + y 2 * x 0 0 * x 1 3 * x 2 2 + y 2 * x 0 2 * x 1 0 * x 2 3 - y 2 * x 0 2 * x 1 3 * x 2 0 - y 2 * x 0 3 * x 1 0 * x 2 2 := by
  rw [AA_of_list x y 1 2 1 [(-1, 1, 0, 3, 3), (1, 1, 3, 3, 0), (1, 2, 0, 3, 2), (1, 2, 2, 0, 3), (-1, 2, 2, 3, 0), (-1, 2, 3, 0, 2)]
    (by decide +kernel)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring

lemma AA_122 : AA x y ![.inl 1, .inl 2, .inl 2] =
    -y 0 * x 0 3 * x 1 0 * x 2 3 + y 0 * x 0 3 * x 1 3 * x 2 0 + y 2 * x 0 0 * x 1 1 * x 2 3 - y 2 * x 0 0 * x 1 3 * x 2 1 + y 2 * x 0 3 * x 1 0 * x 2 1 - y 2 * x 0 3 * x 1 1 * x 2 0 := by
  rw [AA_of_list x y 1 2 2 [(-1, 0, 3, 0, 3), (1, 0, 3, 3, 0), (1, 2, 0, 1, 3), (-1, 2, 0, 3, 1), (1, 2, 3, 0, 1), (-1, 2, 3, 1, 0)]
    (by decide +kernel)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring

lemma AA_131 : AA x y ![.inl 1, .inl 3, .inl 1] =
    y 1 * x 0 0 * x 1 2 * x 2 3 - y 1 * x 0 2 * x 1 0 * x 2 3 + y 1 * x 0 3 * x 1 0 * x 2 2 - y 1 * x 0 3 * x 1 2 * x 2 0 - y 2 * x 0 0 * x 1 2 * x 2 2 + y 2 * x 0 2 * x 1 2 * x 2 0 := by
  rw [AA_of_list x y 1 3 1 [(1, 1, 0, 2, 3), (-1, 1, 2, 0, 3), (1, 1, 3, 0, 2), (-1, 1, 3, 2, 0), (-1, 2, 0, 2, 2), (1, 2, 2, 2, 0)]
    (by decide +kernel)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring

lemma AA_133 : AA x y ![.inl 1, .inl 3, .inl 3] =
    -y 0 * x 0 2 * x 1 0 * x 2 2 + y 0 * x 0 2 * x 1 2 * x 2 0 + y 1 * x 0 0 * x 1 1 * x 2 2 - y 1 * x 0 0 * x 1 2 * x 2 1 + y 1 * x 0 2 * x 1 0 * x 2 1 - y 1 * x 0 2 * x 1 1 * x 2 0 := by
  rw [AA_of_list x y 1 3 3 [(-1, 0, 2, 0, 2), (1, 0, 2, 2, 0), (1, 1, 0, 1, 2), (-1, 1, 0, 2, 1), (1, 1, 2, 0, 1), (-1, 1, 2, 1, 0)]
    (by decide +kernel)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring

lemma AA_211 : AA x y ![.inl 2, .inl 1, .inl 1] =
    -y 1 * x 0 3 * x 1 0 * x 2 3 + y 1 * x 0 3 * x 1 3 * x 2 0 + y 2 * x 0 0 * x 1 2 * x 2 3 - y 2 * x 0 0 * x 1 3 * x 2 2 + y 2 * x 0 3 * x 1 0 * x 2 2 - y 2 * x 0 3 * x 1 2 * x 2 0 := by
  rw [AA_of_list x y 2 1 1 [(-1, 1, 3, 0, 3), (1, 1, 3, 3, 0), (1, 2, 0, 2, 3), (-1, 2, 0, 3, 2), (1, 2, 3, 0, 2), (-1, 2, 3, 2, 0)]
    (by decide +kernel)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring

lemma AA_212 : AA x y ![.inl 2, .inl 1, .inl 2] =
    -y 0 * x 0 0 * x 1 3 * x 2 3 + y 0 * x 0 3 * x 1 3 * x 2 0 + y 2 * x 0 0 * x 1 3 * x 2 1 + y 2 * x 0 1 * x 1 0 * x 2 3 - y 2 * x 0 1 * x 1 3 * x 2 0 - y 2 * x 0 3 * x 1 0 * x 2 1 := by
  rw [AA_of_list x y 2 1 2 [(-1, 0, 0, 3, 3), (1, 0, 3, 3, 0), (1, 2, 0, 3, 1), (1, 2, 1, 0, 3), (-1, 2, 1, 3, 0), (-1, 2, 3, 0, 1)]
    (by decide +kernel)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring

lemma AA_221 : AA x y ![.inl 2, .inl 2, .inl 1] =
    y 0 * x 0 0 * x 1 3 * x 2 3 - y 0 * x 0 3 * x 1 0 * x 2 3 - y 2 * x 0 0 * x 1 1 * x 2 3 + y 2 * x 0 1 * x 1 0 * x 2 3 - y 2 * x 0 1 * x 1 3 * x 2 0 + y 2 * x 0 3 * x 1 1 * x 2 0 := by
  rw [AA_of_list x y 2 2 1 [(1, 0, 0, 3, 3), (-1, 0, 3, 0, 3), (-1, 2, 0, 1, 3), (1, 2, 1, 0, 3), (-1, 2, 1, 3, 0), (1, 2, 3, 1, 0)]
    (by decide +kernel)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring

lemma AA_223 : AA x y ![.inl 2, .inl 2, .inl 3] =
    -y 0 * x 0 0 * x 1 3 * x 2 1 + y 0 * x 0 1 * x 1 3 * x 2 0 + y 0 * x 0 3 * x 1 0 * x 2 1 - y 0 * x 0 3 * x 1 1 * x 2 0 + y 2 * x 0 0 * x 1 1 * x 2 1 - y 2 * x 0 1 * x 1 0 * x 2 1 := by
  rw [AA_of_list x y 2 2 3 [(-1, 0, 0, 3, 1), (1, 0, 1, 3, 0), (1, 0, 3, 0, 1), (-1, 0, 3, 1, 0), (1, 2, 0, 1, 1), (-1, 2, 1, 0, 1)]
    (by decide +kernel)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring

lemma AA_232 : AA x y ![.inl 2, .inl 3, .inl 2] =
    y 0 * x 0 0 * x 1 1 * x 2 3 - y 0 * x 0 1 * x 1 0 * x 2 3 + y 0 * x 0 3 * x 1 0 * x 2 1 - y 0 * x 0 3 * x 1 1 * x 2 0 - y 2 * x 0 0 * x 1 1 * x 2 1 + y 2 * x 0 1 * x 1 1 * x 2 0 := by
  rw [AA_of_list x y 2 3 2 [(1, 0, 0, 1, 3), (-1, 0, 1, 0, 3), (1, 0, 3, 0, 1), (-1, 0, 3, 1, 0), (-1, 2, 0, 1, 1), (1, 2, 1, 1, 0)]
    (by decide +kernel)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring

lemma AA_233 : AA x y ![.inl 2, .inl 3, .inl 3] =
    -y 0 * x 0 0 * x 1 1 * x 2 2 + y 0 * x 0 0 * x 1 2 * x 2 1 + y 0 * x 0 1 * x 1 0 * x 2 2 - y 0 * x 0 1 * x 1 2 * x 2 0 - y 1 * x 0 1 * x 1 0 * x 2 1 + y 1 * x 0 1 * x 1 1 * x 2 0 := by
  rw [AA_of_list x y 2 3 3 [(-1, 0, 0, 1, 2), (1, 0, 0, 2, 1), (1, 0, 1, 0, 2), (-1, 0, 1, 2, 0), (-1, 1, 1, 0, 1), (1, 1, 1, 1, 0)]
    (by decide +kernel)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring

lemma AA_311 : AA x y ![.inl 3, .inl 1, .inl 1] =
    -y 1 * x 0 0 * x 1 2 * x 2 3 + y 1 * x 0 0 * x 1 3 * x 2 2 + y 1 * x 0 2 * x 1 0 * x 2 3 - y 1 * x 0 2 * x 1 3 * x 2 0 - y 2 * x 0 2 * x 1 0 * x 2 2 + y 2 * x 0 2 * x 1 2 * x 2 0 := by
  rw [AA_of_list x y 3 1 1 [(-1, 1, 0, 2, 3), (1, 1, 0, 3, 2), (1, 1, 2, 0, 3), (-1, 1, 2, 3, 0), (-1, 2, 2, 0, 2), (1, 2, 2, 2, 0)]
    (by decide +kernel)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring

lemma AA_313 : AA x y ![.inl 3, .inl 1, .inl 3] =
    -y 0 * x 0 0 * x 1 2 * x 2 2 + y 0 * x 0 2 * x 1 2 * x 2 0 + y 1 * x 0 0 * x 1 2 * x 2 1 + y 1 * x 0 1 * x 1 0 * x 2 2 - y 1 * x 0 1 * x 1 2 * x 2 0 - y 1 * x 0 2 * x 1 0 * x 2 1 := by
  rw [AA_of_list x y 3 1 3 [(-1, 0, 0, 2, 2), (1, 0, 2, 2, 0), (1, 1, 0, 2, 1), (1, 1, 1, 0, 2), (-1, 1, 1, 2, 0), (-1, 1, 2, 0, 1)]
    (by decide +kernel)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring

lemma AA_322 : AA x y ![.inl 3, .inl 2, .inl 2] =
    -y 0 * x 0 0 * x 1 1 * x 2 3 + y 0 * x 0 0 * x 1 3 * x 2 1 + y 0 * x 0 1 * x 1 0 * x 2 3 - y 0 * x 0 1 * x 1 3 * x 2 0 - y 2 * x 0 1 * x 1 0 * x 2 1 + y 2 * x 0 1 * x 1 1 * x 2 0 := by
  rw [AA_of_list x y 3 2 2 [(-1, 0, 0, 1, 3), (1, 0, 0, 3, 1), (1, 0, 1, 0, 3), (-1, 0, 1, 3, 0), (-1, 2, 1, 0, 1), (1, 2, 1, 1, 0)]
    (by decide +kernel)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring

lemma AA_323 : AA x y ![.inl 3, .inl 2, .inl 3] =
    y 0 * x 0 0 * x 1 1 * x 2 2 - y 0 * x 0 1 * x 1 0 * x 2 2 + y 0 * x 0 2 * x 1 0 * x 2 1 - y 0 * x 0 2 * x 1 1 * x 2 0 - y 1 * x 0 0 * x 1 1 * x 2 1 + y 1 * x 0 1 * x 1 1 * x 2 0 := by
  rw [AA_of_list x y 3 2 3 [(1, 0, 0, 1, 2), (-1, 0, 1, 0, 2), (1, 0, 2, 0, 1), (-1, 0, 2, 1, 0), (-1, 1, 0, 1, 1), (1, 1, 1, 1, 0)]
    (by decide +kernel)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring

lemma AA_331 : AA x y ![.inl 3, .inl 3, .inl 1] =
    y 0 * x 0 0 * x 1 2 * x 2 2 - y 0 * x 0 2 * x 1 0 * x 2 2 - y 1 * x 0 0 * x 1 1 * x 2 2 + y 1 * x 0 1 * x 1 0 * x 2 2 - y 1 * x 0 1 * x 1 2 * x 2 0 + y 1 * x 0 2 * x 1 1 * x 2 0 := by
  rw [AA_of_list x y 3 3 1 [(1, 0, 0, 2, 2), (-1, 0, 2, 0, 2), (-1, 1, 0, 1, 2), (1, 1, 1, 0, 2), (-1, 1, 1, 2, 0), (1, 1, 2, 1, 0)]
    (by decide +kernel)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring

lemma AA_332 : AA x y ![.inl 3, .inl 3, .inl 2] =
    -y 0 * x 0 0 * x 1 2 * x 2 1 + y 0 * x 0 1 * x 1 2 * x 2 0 + y 0 * x 0 2 * x 1 0 * x 2 1 - y 0 * x 0 2 * x 1 1 * x 2 0 + y 1 * x 0 0 * x 1 1 * x 2 1 - y 1 * x 0 1 * x 1 0 * x 2 1 := by
  rw [AA_of_list x y 3 3 2 [(-1, 0, 0, 2, 1), (1, 0, 1, 2, 0), (1, 0, 2, 0, 1), (-1, 0, 2, 1, 0), (1, 1, 0, 1, 1), (-1, 1, 1, 0, 1)]
    (by decide +kernel)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; ring

end CoverFour
