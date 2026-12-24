import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Tactic

/-!
# The inequality for four variables

Steps 3 to 5 in Section 2 of the paper: an inequality between eleven real numbers `n_A`, the
coefficients of a polynomial that is affine in each of four variables. The hypotheses are the
Rayleigh inequalities of the pairs `0, 1` and `2, 3`. Nothing here speaks about graphs.
-/

namespace ThreeGaps

/-- A quadratic that is nonnegative on the positive half-line. -/
lemma half_line {A M C : ℝ} (hA : 0 ≤ A) (h : ∀ s : ℝ, 0 < s → 0 ≤ A - M * s + C * s ^ 2)
    (hM : 0 < M) : M ^ 2 ≤ 4 * A * C := by
  rcases le_or_gt C 0 with hC | hC
  · exfalso
    have hs : 0 < (A + 1) / M := by positivity
    have h1 := h _ hs
    have h2 : M * ((A + 1) / M) = A + 1 := by field_simp
    have h3 : C * ((A + 1) / M) ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hC (sq_nonneg _)
    linarith
  · have hs : 0 < M / (2 * C) := by positivity
    have h1 := h _ hs
    have h2 : A - M * (M / (2 * C)) + C * (M / (2 * C)) ^ 2 = (4 * A * C - M ^ 2) / (4 * C) := by
      field_simp; ring
    rw [h2] at h1
    have h3 : 0 < 4 * C := by positivity
    by_contra hn
    have := div_neg_of_neg_of_pos (show 4 * A * C - M ^ 2 < 0 by linarith) h3
    linarith

lemma discr {a b c : ℝ} (h : ∀ x : ℝ, 0 ≤ c - b * x + a * x ^ 2) : b ^ 2 ≤ 4 * a * c := by
  have := discrim_le_zero (a := a) (b := -b) (c := c) (fun x => by have := h x; nlinarith)
  unfold discrim at this
  nlinarith

/-- The four-variable inequality. `h1` is the Rayleigh inequality for the pair `a, b` of
`1 - ∑ k_ij x_i x_j + ∑ t_i ∏_{j ≠ i} x_j + K x_a x_b x_c x_d` at `(x_c, x_d) = (c, d)`;
`h2`, `h3` are that for `c, d` at `x_b = 0` and at `x_a = 0`. -/
theorem core_or {kab kac kad kbc kbd kcd ta tb tc td K u v w : ℝ}
    (hab : 0 ≤ kab) (_hac : 0 ≤ kac) (had : 0 ≤ kad) (hbc : 0 ≤ kbc) (hbd : 0 ≤ kbd)
    (hcd : 0 ≤ kcd) (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (eu : u ^ 2 = kab * kcd) (ev : v ^ 2 = kac * kbd) (ew : w ^ 2 = kad * kbc)
    (h1 : ∀ c d : ℝ, 0 ≤ (-kac * c - kad * d + tb * c * d) * (-kbc * c - kbd * d + ta * c * d)
      - (1 - kcd * c * d) * (-kab + td * c + tc * d + K * c * d))
    (h2 : ∀ x : ℝ, 0 ≤ kcd - tb * x + kac * kad * x ^ 2)
    (h3 : ∀ x : ℝ, 0 ≤ kcd - ta * x + kbc * kbd * x ^ 2) :
    -K ≤ u ^ 2 - (v - w) ^ 2 ∨ -K ≤ 2 * u * (v + w) - u ^ 2 - (v - w) ^ 2 := by
  have hvw : 0 ≤ v * w := mul_nonneg hv hw
  have key : ∀ s : ℝ, 0 < s →
      0 ≤ kab - ((v - w) ^ 2 - u ^ 2 - K) * s + (ta * tb + kcd * K) * s ^ 2 := by
    intro s hs
    set R : ℝ := kab - (v ^ 2 + w ^ 2 - u ^ 2 - K) * s + (ta * tb + kcd * K) * s ^ 2 with hR
    have ht : ∀ t : ℝ, 0 < t → 0 ≤ kac * kbc * t ^ 4 + R * t ^ 2 + kad * kbd * s ^ 2 := by
      intro t ht
      have p1 := h1 t (-(s / t))
      have p2 := h1 (-t) (s / t)
      have hts : t * (s / t) = s := by field_simp
      have e : ((-kac * t - kad * (-(s / t)) + tb * t * (-(s / t))) *
            (-kbc * t - kbd * (-(s / t)) + ta * t * (-(s / t)))
            - (1 - kcd * t * (-(s / t))) * (-kab + td * t + tc * (-(s / t)) + K * t * (-(s / t))))
          + ((-kac * (-t) - kad * (s / t) + tb * (-t) * (s / t)) *
            (-kbc * (-t) - kbd * (s / t) + ta * (-t) * (s / t))
            - (1 - kcd * (-t) * (s / t)) * (-kab + td * (-t) + tc * (s / t) + K * (-t) * (s / t)))
          = 2 * (kac * kbc * t ^ 2 + R + kad * kbd * (s / t) ^ 2) := by
        generalize hq : s / t = q at *
        rw [hR, ← hts, eu, ev, ew]; ring
      have p3 : 0 ≤ kac * kbc * t ^ 2 + R + kad * kbd * (s / t) ^ 2 := by linarith
      have p4 := mul_nonneg p3 (sq_nonneg t)
      have e2 : (kac * kbc * t ^ 2 + R + kad * kbd * (s / t) ^ 2) * t ^ 2
          = kac * kbc * t ^ 4 + R * t ^ 2 + kad * kbd * s ^ 2 := by field_simp
      rwa [e2] at p4
    by_contra hneg
    have hRneg : R < -(2 * (v * w) * s) := by rw [hR]; push Not at hneg; nlinarith
    have hM : 0 < -R := by have : 0 ≤ 2 * (v * w) * s := by positivity
                           linarith
    have hq := half_line (A := kad * kbd * s ^ 2) (M := -R) (C := kac * kbc) (by positivity)
      (fun τ hτ => by
        have := ht (Real.sqrt τ) (Real.sqrt_pos.2 hτ)
        have e4 : Real.sqrt τ ^ 4 = τ ^ 2 := by
          rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt hτ.le]
        rw [e4, Real.sq_sqrt hτ.le] at this
        linarith) hM
    have e5 : 4 * (kad * kbd * s ^ 2) * (kac * kbc) = (2 * (v * w) * s) ^ 2 := by
      have : (v * w) ^ 2 = kac * kbd * (kad * kbc) := by rw [mul_pow, ev, ew]
      linear_combination (-4 * s ^ 2) * this
    rw [e5] at hq
    have hpos : 0 ≤ 2 * (v * w) * s := by positivity
    nlinarith
  rcases le_or_gt ((v - w) ^ 2 - u ^ 2 - K) 0 with hM | hM
  · left; linarith
  · right
    have q1 := half_line hab key hM
    have q2 := discr h2
    have q3 := discr h3
    have q4 : ta * tb ≤ 4 * kcd * (v * w) := by
      refine le_trans (le_abs_self _) (abs_le_of_sq_le_sq ?_ (by positivity))
      have e6 : (v * w) ^ 2 = kac * kbd * (kad * kbc) := by rw [mul_pow, ev, ew]
      have := mul_le_mul q3 q2 (sq_nonneg _) (by positivity)
      calc (ta * tb) ^ 2 = ta ^ 2 * tb ^ 2 := by ring
        _ ≤ 4 * (kbc * kbd) * kcd * (4 * (kac * kad) * kcd) := this
        _ = (4 * kcd * (v * w)) ^ 2 := by linear_combination (-16 * kcd ^ 2) * e6
    have q5 : 4 * kab * (ta * tb) ≤ 16 * u ^ 2 * (v * w) := by
      rw [eu]; nlinarith [mul_le_mul_of_nonneg_left q4 hab]
    have q6 : (-K + u ^ 2 + (v - w) ^ 2) ^ 2 ≤ (2 * u * (v + w)) ^ 2 := by
      have : 4 * kab * (kcd * K) = 4 * u ^ 2 * K := by rw [eu]; ring
      nlinarith
    have q7 : -K + u ^ 2 + (v - w) ^ 2 ≤ 2 * u * (v + w) :=
      le_trans (le_abs_self _) (abs_le_of_sq_le_sq q6 (by positivity))
    linarith

/-- All three pairings are treated alike: the bound with the least of `u, v, w` in the first place. -/
theorem core_strong {kab kac kad kbc kbd kcd ta tb tc td K u v w : ℝ}
    (hab : 0 ≤ kab) (hac : 0 ≤ kac) (had : 0 ≤ kad) (hbc : 0 ≤ kbc) (hbd : 0 ≤ kbd)
    (hcd : 0 ≤ kcd) (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (eu : u ^ 2 = kab * kcd) (ev : v ^ 2 = kac * kbd) (ew : w ^ 2 = kad * kbc)
    (h1 : ∀ c d : ℝ, 0 ≤ (-kac * c - kad * d + tb * c * d) * (-kbc * c - kbd * d + ta * c * d)
      - (1 - kcd * c * d) * (-kab + td * c + tc * d + K * c * d))
    (h2 : ∀ x : ℝ, 0 ≤ kcd - tb * x + kac * kad * x ^ 2)
    (h3 : ∀ x : ℝ, 0 ≤ kcd - ta * x + kbc * kbd * x ^ 2) :
    0 ≤ u ^ 2 + v ^ 2 + w ^ 2 + K ∧
    (u ≤ v + w → (u - v) ^ 2 + (v - w) ^ 2 + (w - u) ^ 2 ≤ u ^ 2 + v ^ 2 + w ^ 2 + K) := by
  rcases core_or hab hac had hbc hbd hcd hu hv hw eu ev ew h1 h2 h3 with h | h
  · exact ⟨by nlinarith [mul_nonneg hv hw], fun h' => by nlinarith [mul_nonneg hu (sub_nonneg.2 h')]⟩
  · exact ⟨by nlinarith [sq_nonneg (u - v), sq_nonneg (v - w), sq_nonneg (w - u)], fun _ => by nlinarith⟩

lemma nonneg_of_ne_one {f : ℝ → ℝ} (hf : Continuous f) (h : ∀ x, x ≠ 1 → 0 ≤ f x) (x : ℝ) :
    0 ≤ f x := by
  have hc : IsClosed {x | 0 ≤ f x} := isClosed_le continuous_const hf
  have hd : closure ({1}ᶜ : Set ℝ) ⊆ {x | 0 ≤ f x} := hc.closure_subset_iff.2 (fun y hy => h y hy)
  rw [(dense_compl_singleton (1 : ℝ)).closure_eq] at hd
  exact hd (Set.mem_univ x)

/-- Rayleigh for the pair `0, 1` in the variables of `P`, moved to the variables of `Γ` (Step 3). -/
lemma change {n01 n02 n03 n12 n13 n23 n012 n013 n023 n123 n0123 : ℝ}
    (R : ∀ c d : ℝ, (1 + c + d + n23 * c * d) * (n01 + n012 * c + n013 * d + n0123 * c * d) ≤
      (1 + n02 * c + n03 * d + n023 * c * d) * (1 + n12 * c + n13 * d + n123 * c * d)) (c d : ℝ) :
    0 ≤ (-(1 - n02) * c - (1 - n03) * d + (n023 - n23 - n02 - n03 + 2) * c * d) *
        (-(1 - n12) * c - (1 - n13) * d + (n123 - n23 - n12 - n13 + 2) * c * d)
      - (1 - (1 - n23) * c * d) * (-(1 - n01) + (n012 - n01 - n02 - n12 + 2) * c
        + (n013 - n01 - n03 - n13 + 2) * d
        + (n0123 - (n012 + n013 + n023 + n123) + (n01 + n02 + n03 + n12 + n13 + n23) - 3) * c * d) := by
  revert c
  refine nonneg_of_ne_one (by fun_prop) (fun c hc => ?_)
  revert d
  refine nonneg_of_ne_one (by fun_prop) (fun d hd => ?_)
  have hc' : 1 - c ≠ 0 := sub_ne_zero.2 (Ne.symm hc)
  have hd' : 1 - d ≠ 0 := sub_ne_zero.2 (Ne.symm hd)
  have h := sub_nonneg.2 (R (c / (1 - c)) (d / (1 - d)))
  have h2 := mul_nonneg h (mul_nonneg (sq_nonneg (1 - c)) (sq_nonneg (1 - d)))
  refine le_of_le_of_eq h2 ?_
  field_simp
  ring

/-- The inequality for a normalised multiaffine polynomial with coefficients `n_A`. Only the
Rayleigh inequalities of the pairs `0, 1` and `2, 3` are used. -/
theorem rayleigh_four {n01 n02 n03 n12 n13 n23 n012 n013 n023 n123 n0123 : ℝ}
    (h01 : n01 ≤ 1) (h02 : n02 ≤ 1) (h03 : n03 ≤ 1) (h12 : n12 ≤ 1) (h13 : n13 ≤ 1) (h23 : n23 ≤ 1)
    (R01 : ∀ c d : ℝ, (1 + c + d + n23 * c * d) * (n01 + n012 * c + n013 * d + n0123 * c * d) ≤
      (1 + n02 * c + n03 * d + n023 * c * d) * (1 + n12 * c + n13 * d + n123 * c * d))
    (R23 : ∀ a b : ℝ, (1 + a + b + n01 * a * b) * (n23 + n023 * a + n123 * b + n0123 * a * b) ≤
      (1 + n02 * a + n12 * b + n012 * a * b) * (1 + n03 * a + n13 * b + n013 * a * b)) :
    let S := n01 * n23 + n02 * n13 + n03 * n12 - (n012 + n013 + n023 + n123 - n0123)
    let u := Real.sqrt ((1 - n01) * (1 - n23))
    let v := Real.sqrt ((1 - n02) * (1 - n13))
    let w := Real.sqrt ((1 - n03) * (1 - n12))
    0 ≤ S ∧ (u ≤ v + w → (u - v) ^ 2 + (v - w) ^ 2 + (w - u) ^ 2 ≤ S) := by
  intro S u v w
  have k01 := sub_nonneg.2 h01
  have k02 := sub_nonneg.2 h02
  have k03 := sub_nonneg.2 h03
  have k12 := sub_nonneg.2 h12
  have k13 := sub_nonneg.2 h13
  have k23 := sub_nonneg.2 h23
  have eu : u ^ 2 = (1 - n01) * (1 - n23) := Real.sq_sqrt (mul_nonneg k01 k23)
  have ev : v ^ 2 = (1 - n02) * (1 - n13) := Real.sq_sqrt (mul_nonneg k02 k13)
  have ew : w ^ 2 = (1 - n03) * (1 - n12) := Real.sq_sqrt (mul_nonneg k03 k12)
  have R23' := change (n01 := n23) (n02 := n02) (n03 := n12) (n12 := n03) (n13 := n13) (n23 := n01)
    (n012 := n023) (n013 := n123) (n023 := n012) (n123 := n013) (n0123 := n0123)
    (fun a b => R23 a b)
  have H := core_strong k01 k02 k03 k12 k13 k23 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    (Real.sqrt_nonneg _) eu ev ew (change R01)
    (fun x => by have := R23' x 0; refine le_of_le_of_eq this ?_; ring)
    (fun x => by have := R23' 0 x; refine le_of_le_of_eq this ?_; ring)
  have e : u ^ 2 + v ^ 2 + w ^ 2 +
      (n0123 - (n012 + n013 + n023 + n123) + (n01 + n02 + n03 + n12 + n13 + n23) - 3) = S := by
    rw [eu, ev, ew]; ring
  rw [e] at H
  exact H

end ThreeGaps
