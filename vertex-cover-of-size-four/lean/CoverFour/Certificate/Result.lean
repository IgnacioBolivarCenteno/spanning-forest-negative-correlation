import CoverFour.Certificate.CaseTree

/-!
# `D0 ≥ 0`

The 12 cases with their 1,078 blocks are checked by the kernel in `Case01` to `Case12`. Here: the densities `a_j / y_j`, `b_j / y_j`,
`c_j / y_j`, the choice of the least of the last six, and the limit in which weights `y_j` may be 0.
-/

open ForestCorrelations Finset
open scoped Classical

namespace CoverFour
universe u v

namespace Certificate

lemma dens {l0 l1 l2 y0 y1 y2 b0 b1 b2 k0 k1 t : ℝ}
    (hl0 : 0 ≤ l0) (hl1 : 0 ≤ l1) (hl2 : 0 ≤ l2) (hy0 : 0 ≤ y0) (hy1 : 0 ≤ y1) (hy2 : 0 ≤ y2)
    (hb0 : 0 ≤ b0) (hb1 : 0 ≤ b1) (hb2 : 0 ≤ b2) (hk0 : 0 ≤ k0) (hk1 : 0 ≤ k1) (ht : 0 ≤ t) :
    0 ≤ DR (y0 * l0) (y1 * l1) (y2 * l2) (y0 * (b0 + t)) (y1 * (b1 + t)) (y2 * (b2 + t)) (y0 * (k0 + t)) (y1 * (k1 + t))
      (y2 * t) y0 y1 y2 := by
  rw [shift_eq]
  have p0 := P0_nonneg hl0 hl1 hl2 hy0 hy1 hy2 hb0 hb1 hb2 hk0 hk1
  have p1 := P1_nonneg hl0 hl1 hl2 hy0 hy1 hy2 hb0 hb1 hb2 hk0 hk1
  have p2 := P2_nonneg hl0 hl1 hl2 hy0 hy1 hy2 hb0 hb1 hb2 hk0 hk1
  exact mul_nonneg (sq_nonneg _) (add_nonneg (add_nonneg p0 (mul_nonneg ht p1)) (mul_nonneg (sq_nonneg _) p2))

/-- `y > 0` and the least density is `c₃ / y₃`. -/
lemma least {a0 a1 a2 b0 b1 b2 c0 c1 c2 y0 y1 y2 : ℝ} (ha0 : 0 ≤ a0) (ha1 : 0 ≤ a1) (ha2 : 0 ≤ a2)
    (hc2 : 0 ≤ c2) (hy0 : 0 < y0) (hy1 : 0 < y1) (hy2 : 0 < y2)
    (h0 : c2 / y2 ≤ b0 / y0) (h1 : c2 / y2 ≤ b1 / y1) (h2 : c2 / y2 ≤ b2 / y2)
    (h3 : c2 / y2 ≤ c0 / y0) (h4 : c2 / y2 ≤ c1 / y1) : 0 ≤ DR a0 a1 a2 b0 b1 b2 c0 c1 c2 y0 y1 y2 := by
  have h := dens (div_nonneg ha0 hy0.le) (div_nonneg ha1 hy1.le) (div_nonneg ha2 hy2.le) hy0.le hy1.le hy2.le
    (sub_nonneg.2 h0) (sub_nonneg.2 h1) (sub_nonneg.2 h2) (sub_nonneg.2 h3) (sub_nonneg.2 h4) (div_nonneg hc2 hy2.le)
  simp only [sub_add_cancel] at h
  simpa only [mul_div_cancel₀ _ hy0.ne', mul_div_cancel₀ _ hy1.ne', mul_div_cancel₀ _ hy2.ne'] using h

/-- `y > 0` and the least density is among the `c`. -/
lemma least_c {a0 a1 a2 b0 b1 b2 c0 c1 c2 y0 y1 y2 : ℝ} (ha0 : 0 ≤ a0) (ha1 : 0 ≤ a1) (ha2 : 0 ≤ a2)
    (hc0 : 0 ≤ c0) (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2) (hy0 : 0 < y0) (hy1 : 0 < y1) (hy2 : 0 < y2)
    (h : ∀ z, z ≤ c0 / y0 → z ≤ c1 / y1 → z ≤ c2 / y2 → z ≤ b0 / y0 ∧ z ≤ b1 / y1 ∧ z ≤ b2 / y2) :
    0 ≤ DR a0 a1 a2 b0 b1 b2 c0 c1 c2 y0 y1 y2 := by
  rcases le_total (c0 / y0) (c1 / y1) with h1 | h1
  · rcases le_total (c0 / y0) (c2 / y2) with h2 | h2
    · obtain ⟨e0, e1, e2⟩ := h _ le_rfl h1 h2
      rw [DR_cyc]
      exact least ha1 ha2 ha0 hc0 hy1 hy2 hy0 e1 e2 e0 h1 h2
    · obtain ⟨e0, e1, e2⟩ := h _ h2 (h2.trans h1) le_rfl
      exact least ha0 ha1 ha2 hc2 hy0 hy1 hy2 e0 e1 e2 h2 (h2.trans h1)
  · rcases le_total (c1 / y1) (c2 / y2) with h2 | h2
    · obtain ⟨e0, e1, e2⟩ := h _ h1 le_rfl h2
      rw [DR_cyc, DR_cyc]
      exact least ha2 ha0 ha1 hc1 hy2 hy0 hy1 e2 e0 e1 h2 h1
    · obtain ⟨e0, e1, e2⟩ := h _ (h2.trans h1) h2 le_rfl
      exact least ha0 ha1 ha2 hc2 hy0 hy1 hy2 e0 e1 e2 (h2.trans h1) h2

lemma tri_pos {a0 a1 a2 b0 b1 b2 c0 c1 c2 y0 y1 y2 : ℝ} (ha0 : 0 ≤ a0) (ha1 : 0 ≤ a1) (ha2 : 0 ≤ a2)
    (hb0 : 0 ≤ b0) (hb1 : 0 ≤ b1) (hb2 : 0 ≤ b2) (hc0 : 0 ≤ c0) (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2)
    (hy0 : 0 < y0) (hy1 : 0 < y1) (hy2 : 0 < y2) : 0 ≤ DR a0 a1 a2 b0 b1 b2 c0 c1 c2 y0 y1 y2 := by
  rcases le_total (min (c0 / y0) (min (c1 / y1) (c2 / y2))) (min (b0 / y0) (min (b1 / y1) (b2 / y2))) with h | h
  · refine least_c ha0 ha1 ha2 hc0 hc1 hc2 hy0 hy1 hy2 fun z z0 z1 z2 => ?_
    have := (le_min z0 (le_min z1 z2)).trans h
    simpa only [le_min_iff] using this
  · rw [DR_bc]
    refine least_c ha0 ha1 ha2 hb0 hb1 hb2 hy0 hy1 hy2 fun z z0 z1 z2 => ?_
    have := (le_min z0 (le_min z1 z2)).trans h
    simpa only [le_min_iff] using this

end Certificate

open Certificate in
theorem tri_pf : tri_st := by
  intro a b c y ha hb hc hy
  rw [D0_eq]
  have hcont : Continuous fun e : ℝ => DR (a 0) (a 1) (a 2) (b 0) (b 1) (b 2) (c 0) (c 1) (c 2) (y 0 + e) (y 1 + e) (y 2 + e) := by
    simp only [DR, DG, AG, WG, tG, tG', sqG]
    fun_prop
  have ht := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  simp only [add_zero] at ht
  refine ge_of_tendsto ht ?_
  filter_upwards [self_mem_nhdsWithin] with e he
  have he' : (0 : ℝ) < e := he
  exact tri_pos (ha 0) (ha 1) (ha 2) (hb 0) (hb 1) (hb 2) (hc 0) (hc 1) (hc 2)
    (add_pos_of_nonneg_of_pos (hy 0) he') (add_pos_of_nonneg_of_pos (hy 1) he') (add_pos_of_nonneg_of_pos (hy 2) he')

end CoverFour
