import CoverFour.Certificate.Densities
import CoverFour.Certificate.Case01
import CoverFour.Certificate.Case02
import CoverFour.Certificate.Case03
import CoverFour.Certificate.Case04
import CoverFour.Certificate.Case05
import CoverFour.Certificate.Case06
import CoverFour.Certificate.Case07
import CoverFour.Certificate.Case08
import CoverFour.Certificate.Case09
import CoverFour.Certificate.Case10
import CoverFour.Certificate.Case11
import CoverFour.Certificate.Case12

/-!
# The three coefficients are nonnegative (Proposition 7.4)

The 11 variables are numbered `α₁ α₂ α₃ = 0 1 2`, `y₁ y₂ y₃ = 3 4 5`, `β₁ β₂ β₃ = 6 7 8`, `γ₁ γ₂ = 9 10`. A condition `[i, j]` of a case
says that the variable `i` is at least the variable `j`; then `i` is replaced by its excess over `j`, and later conditions refer to the
new variables. `use1` to `use12` are the certificates as inequalities; the case trees follow.
-/

namespace CoverFour.Certificate

lemma all11 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 : ℝ} (h0 : 0 ≤ x0) (h1 : 0 ≤ x1) (h2 : 0 ≤ x2) (h3 : 0 ≤ x3) (h4 : 0 ≤ x4)
    (h5 : 0 ≤ x5) (h6 : 0 ≤ x6) (h7 : 0 ≤ x7) (h8 : 0 ≤ x8) (h9 : 0 ≤ x9) (h10 : 0 ≤ x10) :
    ∀ x ∈ [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10], 0 ≤ x := by
  simp [*]

variable {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 : ℝ}

lemma use1 (h : ∀ x ∈ [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10], 0 ≤ x) :
    0 ≤ ev [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10] P2L := by
  simpa [idx1] using check_case case1 (by decide) _ rfl h

lemma use2 (h : ∀ x ∈ [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10], 0 ≤ x) :
    0 ≤ ev [x0, x1, x2, x3, x4, x5, x6 + x8, x7 + x8, x8, x9, x10] P1L := by
  simpa [idx2] using check_case case2 (by decide) _ rfl h

lemma use3 (h : ∀ x ∈ [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10], 0 ≤ x) :
    0 ≤ ev [x0, x1, x2, x3, x4, x5, x6, x6 + (x7 + x8), x6 + x8, x9, x10] P1L := by
  simpa [idx3] using check_case case3 (by decide) _ rfl h

lemma use4 (h : ∀ x ∈ [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10], 0 ≤ x) :
    0 ≤ ev [x0 + x2, x1, x2, x3, x4, x5, x6, x7, x7 + x8, x9, x10] P1L := by
  simpa [idx4] using check_case case4 (by decide) _ rfl h

lemma use5 (h : ∀ x ∈ [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10], 0 ≤ x) :
    0 ≤ ev [x0, x1, x0 + x2, x3, x4, x5, x6, x7, x7 + x8, x9, x10] P1L := by
  simpa [idx5] using check_case case5 (by decide) _ rfl h

lemma use6 (h : ∀ x ∈ [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10], 0 ≤ x) :
    0 ≤ ev [x0 + (x1 + x2), x1 + x2, x2, x3, x4, x5, x6 + x8, x7 + (x8 + x10), x8, x9 + x10, x10] P0L := by
  simpa [idx6] using check_case case6 (by decide) _ rfl h

lemma use7 (h : ∀ x ∈ [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10], 0 ≤ x) :
    0 ≤ ev [x0 + x1, x1, x1 + x2, x3, x4, x5, x6 + (x8 + x9), x7 + (x8 + x10), x8, x9 + x10, x10] P0L := by
  simpa [idx7] using check_case case7 (by decide) _ rfl h

lemma use8 (h : ∀ x ∈ [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10], 0 ≤ x) :
    0 ≤ ev [x0 + x1, x1, x1 + x2, x3, x4, x5, x6 + x8, x7 + (x8 + x10), x8, x6 + (x9 + x10), x10] P0L := by
  simpa [idx8] using check_case case8 (by decide) _ rfl h

lemma use9 (h : ∀ x ∈ [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10], 0 ≤ x) :
    0 ≤ ev [x0 + x1, x1, x2, x3, x4, x5, x6 + x8, x7 + x8, x8, x7 + (x9 + x10), x7 + x10] P0L := by
  simpa [idx9] using check_case case9 (by decide) _ rfl h

lemma use10 (h : ∀ x ∈ [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10], 0 ≤ x) :
    0 ≤ ev [x0 + x1, x1, x2, x3, x4, x5, x6 + x8, x7 + x8, x8, x9, x9 + x10] P0L := by
  simpa [idx10] using check_case case10 (by decide) _ rfl h

lemma use11 (h : ∀ x ∈ [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10], 0 ≤ x) :
    0 ≤ ev [x0 + x1, x1, x2, x3, x4, x5, x6, x7, x6 + x8, x9, x10] P0L := by
  simpa [idx11] using check_case case11 (by decide) _ rfl h

lemma use12 (h : ∀ x ∈ [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10], 0 ≤ x) :
    0 ≤ ev [x0, x0 + x1, x2, x3, x4, x5, x6, x7, x6 + x8, x9, x10] P0L := by
  simpa [idx12] using check_case case12 (by decide) _ rfl h

/-! ## The case trees -/

theorem P2_nonneg {l0 l1 l2 y0 y1 y2 b0 b1 b2 k0 k1 : ℝ}
    (hl0 : 0 ≤ l0) (hl1 : 0 ≤ l1) (hl2 : 0 ≤ l2) (hy0 : 0 ≤ y0) (hy1 : 0 ≤ y1) (hy2 : 0 ≤ y2)
    (hb0 : 0 ≤ b0) (hb1 : 0 ≤ b1) (hb2 : 0 ≤ b2) (hk0 : 0 ≤ k0) (hk1 : 0 ≤ k1) :
    0 ≤ ev [l0, l1, l2, y0, y1, y2, b0, b1, b2, k0, k1] P2L := by
  exact use1 (all11 hl0 hl1 hl2 hy0 hy1 hy2 hb0 hb1 hb2 hk0 hk1)

theorem P1_nonneg {l0 l1 l2 y0 y1 y2 b0 b1 b2 k0 k1 : ℝ}
    (hl0 : 0 ≤ l0) (hl1 : 0 ≤ l1) (hl2 : 0 ≤ l2) (hy0 : 0 ≤ y0) (hy1 : 0 ≤ y1) (hy2 : 0 ≤ y2)
    (hb0 : 0 ≤ b0) (hb1 : 0 ≤ b1) (hb2 : 0 ≤ b2) (hk0 : 0 ≤ k0) (hk1 : 0 ≤ k1) :
    0 ≤ ev [l0, l1, l2, y0, y1, y2, b0, b1, b2, k0, k1] P1L := by
  rcases le_total b2 b1 with h1 | h1
  · rcases le_total b2 b0 with h2 | h2
    · have h := use2 (x0 := l0) (x1 := l1) (x2 := l2) (x3 := y0) (x4 := y1) (x5 := y2) (x6 := b0 - b2) (x7 := b1 - b2) (x8 := b2) (x9 := k0) (x10 := k1)
        (all11 hl0 hl1 hl2 hy0 hy1 hy2 (sub_nonneg.2 (by assumption)) (sub_nonneg.2 (by assumption)) hb2 hk0 hk1)
      rw [(by ring : (b0 - b2) + b2 = b0), (by ring : (b1 - b2) + b2 = b1)] at h
      exact h
    · have h := use3 (x0 := l0) (x1 := l1) (x2 := l2) (x3 := y0) (x4 := y1) (x5 := y2) (x6 := b0) (x7 := b1 - b2) (x8 := b2 - b0) (x9 := k0) (x10 := k1)
        (all11 hl0 hl1 hl2 hy0 hy1 hy2 hb0 (sub_nonneg.2 (by assumption)) (sub_nonneg.2 (by assumption)) hk0 hk1)
      rw [(by ring : b0 + ((b1 - b2) + (b2 - b0)) = b1), (by ring : b0 + (b2 - b0) = b2)] at h
      exact h
  · rcases le_total l2 l0 with h2 | h2
    · have h := use4 (x0 := l0 - l2) (x1 := l1) (x2 := l2) (x3 := y0) (x4 := y1) (x5 := y2) (x6 := b0) (x7 := b1) (x8 := b2 - b1) (x9 := k0) (x10 := k1)
        (all11 (sub_nonneg.2 (by assumption)) hl1 hl2 hy0 hy1 hy2 hb0 hb1 (sub_nonneg.2 (by assumption)) hk0 hk1)
      rw [(by ring : (l0 - l2) + l2 = l0), (by ring : b1 + (b2 - b1) = b2)] at h
      exact h
    · have h := use5 (x0 := l0) (x1 := l1) (x2 := l2 - l0) (x3 := y0) (x4 := y1) (x5 := y2) (x6 := b0) (x7 := b1) (x8 := b2 - b1) (x9 := k0) (x10 := k1)
        (all11 hl0 hl1 (sub_nonneg.2 (by assumption)) hy0 hy1 hy2 hb0 hb1 (sub_nonneg.2 (by assumption)) hk0 hk1)
      rw [(by ring : l0 + (l2 - l0) = l2), (by ring : b1 + (b2 - b1) = b2)] at h
      exact h

theorem P0_a {l0 l1 l2 y0 y1 y2 b0 b1 b2 k0 k1 : ℝ}
    (hl0 : 0 ≤ l0) (hl1 : 0 ≤ l1) (hl2 : 0 ≤ l2) (hy0 : 0 ≤ y0) (hy1 : 0 ≤ y1) (hy2 : 0 ≤ y2)
    (hb0 : 0 ≤ b0) (hb1 : 0 ≤ b1) (hb2 : 0 ≤ b2) (hk0 : 0 ≤ k0) (hk1 : 0 ≤ k1) (h1 : b0 ≤ b2) :
    0 ≤ ev [l0, l1, l2, y0, y1, y2, b0, b1, b2, k0, k1] P0L := by
  rcases le_total l1 l0 with h2 | h2
  · have h := use11 (x0 := l0 - l1) (x1 := l1) (x2 := l2) (x3 := y0) (x4 := y1) (x5 := y2) (x6 := b0) (x7 := b1) (x8 := b2 - b0) (x9 := k0) (x10 := k1)
      (all11 (sub_nonneg.2 (by assumption)) hl1 hl2 hy0 hy1 hy2 hb0 hb1 (sub_nonneg.2 (by assumption)) hk0 hk1)
    rw [(by ring : (l0 - l1) + l1 = l0), (by ring : b0 + (b2 - b0) = b2)] at h
    exact h
  · have h := use12 (x0 := l0) (x1 := l1 - l0) (x2 := l2) (x3 := y0) (x4 := y1) (x5 := y2) (x6 := b0) (x7 := b1) (x8 := b2 - b0) (x9 := k0) (x10 := k1)
      (all11 hl0 (sub_nonneg.2 (by assumption)) hl2 hy0 hy1 hy2 hb0 hb1 (sub_nonneg.2 (by assumption)) hk0 hk1)
    rw [(by ring : l0 + (l1 - l0) = l1), (by ring : b0 + (b2 - b0) = b2)] at h
    exact h

theorem P0_b {l0 l1 l2 y0 y1 y2 b0 b1 b2 k0 k1 : ℝ}
    (hl0 : 0 ≤ l0) (hl1 : 0 ≤ l1) (hl2 : 0 ≤ l2) (hy0 : 0 ≤ y0) (hy1 : 0 ≤ y1) (hy2 : 0 ≤ y2)
    (hb0 : 0 ≤ b0) (hb1 : 0 ≤ b1) (hb2 : 0 ≤ b2) (hk0 : 0 ≤ k0) (hk1 : 0 ≤ k1) (h1 : b2 ≤ b0) (h2 : b2 ≤ b1) (h3 : l1 ≤ l0) :
    0 ≤ ev [l0, l1, l2, y0, y1, y2, b0, b1, b2, k0, k1] P0L := by
  rcases le_total k1 k0 with h4 | h4
  · rcases le_total k1 (b1 - b2) with h5 | h5
    · rcases le_total l2 l1 with h6 | h6
      · have h := use6 (x0 := l0 - l1) (x1 := l1 - l2) (x2 := l2) (x3 := y0) (x4 := y1) (x5 := y2) (x6 := b0 - b2) (x7 := b1 - b2 - k1) (x8 := b2) (x9 := k0 - k1) (x10 := k1)
          (all11 (sub_nonneg.2 (by assumption)) (sub_nonneg.2 (by assumption)) hl2 hy0 hy1 hy2 (sub_nonneg.2 (by assumption)) (sub_nonneg.2 (by assumption)) hb2 (sub_nonneg.2 (by assumption)) hk1)
        rw [(by ring : (l0 - l1) + ((l1 - l2) + l2) = l0), (by ring : (l1 - l2) + l2 = l1), (by ring : (b0 - b2) + b2 = b0), (by ring : (b1 - b2 - k1) + (b2 + k1) = b1), (by ring : (k0 - k1) + k1 = k0)] at h
        exact h
      · rcases le_total (k0 - k1) (b0 - b2) with h7 | h7
        · have h := use7 (x0 := l0 - l1) (x1 := l1) (x2 := l2 - l1) (x3 := y0) (x4 := y1) (x5 := y2) (x6 := b0 - b2 - (k0 - k1)) (x7 := b1 - b2 - k1) (x8 := b2) (x9 := k0 - k1) (x10 := k1)
            (all11 (sub_nonneg.2 (by assumption)) hl1 (sub_nonneg.2 (by assumption)) hy0 hy1 hy2 (sub_nonneg.2 (by assumption)) (sub_nonneg.2 (by assumption)) hb2 (sub_nonneg.2 (by assumption)) hk1)
          rw [(by ring : (l0 - l1) + l1 = l0), (by ring : l1 + (l2 - l1) = l2), (by ring : (b0 - b2 - (k0 - k1)) + (b2 + (k0 - k1)) = b0), (by ring : (b1 - b2 - k1) + (b2 + k1) = b1), (by ring : (k0 - k1) + k1 = k0)] at h
          exact h
        · have h := use8 (x0 := l0 - l1) (x1 := l1) (x2 := l2 - l1) (x3 := y0) (x4 := y1) (x5 := y2) (x6 := b0 - b2) (x7 := b1 - b2 - k1) (x8 := b2) (x9 := k0 - k1 - (b0 - b2)) (x10 := k1)
            (all11 (sub_nonneg.2 (by assumption)) hl1 (sub_nonneg.2 (by assumption)) hy0 hy1 hy2 (sub_nonneg.2 (by assumption)) (sub_nonneg.2 (by assumption)) hb2 (sub_nonneg.2 (by assumption)) hk1)
          rw [(by ring : (l0 - l1) + l1 = l0), (by ring : l1 + (l2 - l1) = l2), (by ring : (b0 - b2) + b2 = b0), (by ring : (b1 - b2 - k1) + (b2 + k1) = b1), (by ring : (b0 - b2) + ((k0 - k1 - (b0 - b2)) + k1) = k0)] at h
          exact h
    · have h := use9 (x0 := l0 - l1) (x1 := l1) (x2 := l2) (x3 := y0) (x4 := y1) (x5 := y2) (x6 := b0 - b2) (x7 := b1 - b2) (x8 := b2) (x9 := k0 - k1) (x10 := k1 - (b1 - b2))
        (all11 (sub_nonneg.2 (by assumption)) hl1 hl2 hy0 hy1 hy2 (sub_nonneg.2 (by assumption)) (sub_nonneg.2 (by assumption)) hb2 (sub_nonneg.2 (by assumption)) (sub_nonneg.2 (by assumption)))
      rw [(by ring : (l0 - l1) + l1 = l0), (by ring : (b0 - b2) + b2 = b0), (by ring : (b1 - b2) + b2 = b1), (by ring : (b1 - b2) + ((k0 - k1) + (k1 - (b1 - b2))) = k0), (by ring : (b1 - b2) + (k1 - (b1 - b2)) = k1)] at h
      exact h
  · have h := use10 (x0 := l0 - l1) (x1 := l1) (x2 := l2) (x3 := y0) (x4 := y1) (x5 := y2) (x6 := b0 - b2) (x7 := b1 - b2) (x8 := b2) (x9 := k0) (x10 := k1 - k0)
      (all11 (sub_nonneg.2 (by assumption)) hl1 hl2 hy0 hy1 hy2 (sub_nonneg.2 (by assumption)) (sub_nonneg.2 (by assumption)) hb2 hk0 (sub_nonneg.2 (by assumption)))
    rw [(by ring : (l0 - l1) + l1 = l0), (by ring : (b0 - b2) + b2 = b0), (by ring : (b1 - b2) + b2 = b1), (by ring : k0 + (k1 - k0) = k1)] at h
    exact h

theorem P0_nonneg {l0 l1 l2 y0 y1 y2 b0 b1 b2 k0 k1 : ℝ}
    (hl0 : 0 ≤ l0) (hl1 : 0 ≤ l1) (hl2 : 0 ≤ l2) (hy0 : 0 ≤ y0) (hy1 : 0 ≤ y1) (hy2 : 0 ≤ y2)
    (hb0 : 0 ≤ b0) (hb1 : 0 ≤ b1) (hb2 : 0 ≤ b2) (hk0 : 0 ≤ k0) (hk1 : 0 ≤ k1) :
    0 ≤ ev [l0, l1, l2, y0, y1, y2, b0, b1, b2, k0, k1] P0L := by
  rcases le_total b0 b2 with h1 | h1
  · exact P0_a hl0 hl1 hl2 hy0 hy1 hy2 hb0 hb1 hb2 hk0 hk1 h1
  · rcases le_total b1 b2 with h2 | h2
    · rw [← P0_mirror]; exact P0_a hl1 hl0 hl2 hy1 hy0 hy2 hb1 hb0 hb2 hk1 hk0 h2
    · rcases le_total l1 l0 with h3 | h3
      · exact P0_b hl0 hl1 hl2 hy0 hy1 hy2 hb0 hb1 hb2 hk0 hk1 h1 h2 h3
      · rw [← P0_mirror]; exact P0_b hl1 hl0 hl2 hy1 hy0 hy2 hb1 hb0 hb2 hk1 hk0 h2 h1 h3

end CoverFour.Certificate
