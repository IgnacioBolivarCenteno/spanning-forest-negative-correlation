import Criterion.Coefficients

/-! # Positivity at large equal weights, uniformly along a path of tables -/

namespace KGW.PS

set_option maxRecDepth 20000

open Filter Topology

/-! ### Expansion at equal weights -/

theorem dstep0 (F : Fn6) (h : MA F) (t x1 x2 x3 x4 x5 : ℝ) :
    F t x1 x2 x3 x4 x5 = ∑ b : Bool, t ^ b.toNat * op0 b F 0 x1 x2 x3 x4 x5 := by
  have ha := h.1
  rw [Fintype.sum_bool]
  simp only [op0, kz, Bool.toNat_true, Bool.toNat_false]
  rw [ha]; push_cast; ring

theorem dstep1 (F : Fn6) (h : MA F) (t x2 x3 x4 x5 : ℝ) :
    F 0 t x2 x3 x4 x5 = ∑ b : Bool, t ^ b.toNat * op1 b F 0 0 x2 x3 x4 x5 := by
  have ha := h.2.1
  rw [Fintype.sum_bool]
  simp only [op1, kz, Bool.toNat_true, Bool.toNat_false]
  rw [ha]; push_cast; ring

theorem dstep2 (F : Fn6) (h : MA F) (t x3 x4 x5 : ℝ) :
    F 0 0 t x3 x4 x5 = ∑ b : Bool, t ^ b.toNat * op2 b F 0 0 0 x3 x4 x5 := by
  have ha := h.2.2.1
  rw [Fintype.sum_bool]
  simp only [op2, kz, Bool.toNat_true, Bool.toNat_false]
  rw [ha]; push_cast; ring

theorem dstep3 (F : Fn6) (h : MA F) (t x4 x5 : ℝ) :
    F 0 0 0 t x4 x5 = ∑ b : Bool, t ^ b.toNat * op3 b F 0 0 0 0 x4 x5 := by
  have ha := h.2.2.2.1
  rw [Fintype.sum_bool]
  simp only [op3, kz, Bool.toNat_true, Bool.toNat_false]
  rw [ha]; push_cast; ring

theorem dstep4 (F : Fn6) (h : MA F) (t x5 : ℝ) :
    F 0 0 0 0 t x5 = ∑ b : Bool, t ^ b.toNat * op4 b F 0 0 0 0 0 x5 := by
  have ha := h.2.2.2.2.1
  rw [Fintype.sum_bool]
  simp only [op4, kz, Bool.toNat_true, Bool.toNat_false]
  rw [ha]; push_cast; ring

theorem dstep5 (F : Fn6) (h : MA F) (t  : ℝ) :
    F 0 0 0 0 0 t = ∑ b : Bool, t ^ b.toNat * op5 b F 0 0 0 0 0 0 := by
  have ha := h.2.2.2.2.2
  rw [Fintype.sum_bool]
  simp only [op5, kz, Bool.toNat_true, Bool.toNat_false]
  rw [ha]; push_cast; ring

theorem diag (F : Fn6) (h : MA F) (t : ℝ) : F t t t t t t =
    ∑ b0 : Bool, t ^ b0.toNat * ∑ b1 : Bool, t ^ b1.toNat * ∑ b2 : Bool, t ^ b2.toNat *
    ∑ b3 : Bool, t ^ b3.toNat * ∑ b4 : Bool, t ^ b4.toNat * ∑ b5 : Bool, t ^ b5.toNat *
      op b0 b1 b2 b3 b4 b5 F 0 0 0 0 0 0 := by
  rw [dstep0 F h]
  refine Finset.sum_congr rfl fun b0 _ => ?_
  have h1 := MA_op0 b0 _ h
  rw [dstep1 _ h1]
  congr 1
  refine Finset.sum_congr rfl fun b1 _ => ?_
  have h2 := MA_op1 b1 _ h1
  rw [dstep2 _ h2]
  congr 1
  refine Finset.sum_congr rfl fun b2 _ => ?_
  have h3 := MA_op2 b2 _ h2
  rw [dstep3 _ h3]
  congr 1
  refine Finset.sum_congr rfl fun b3 _ => ?_
  have h4 := MA_op3 b3 _ h3
  rw [dstep4 _ h4]
  congr 1
  refine Finset.sum_congr rfl fun b4 _ => ?_
  have h5 := MA_op4 b4 _ h4
  rw [dstep5 _ h5]
  congr 1

theorem diag_lower (F : Fn6) (h : MA F) (t : ℝ) (ht : 1 ≤ t) :
    op true true true true true true F 0 0 0 0 0 0 * t^6
      - (∑ b0 : Bool, ∑ b1 : Bool, ∑ b2 : Bool, ∑ b3 : Bool, ∑ b4 : Bool, ∑ b5 : Bool, |op b0 b1 b2 b3 b4 b5 F 0 0 0 0 0 0|) * t^5 ≤ F t t t t t t := by
  have e : op true true true true true true F 0 0 0 0 0 0 * t^6 = ∑ b0 : Bool, ∑ b1 : Bool, ∑ b2 : Bool, ∑ b3 : Bool, ∑ b4 : Bool, ∑ b5 : Bool, 
      if (b0 && b1 && b2 && b3 && b4 && b5) = true then
        op true true true true true true F 0 0 0 0 0 0 * t^6 else 0 := by
    simp [Fintype.sum_bool]
  rw [diag F h t, e]
  simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun b0 _ => ?_
  refine Finset.sum_le_sum fun b1 _ => ?_
  refine Finset.sum_le_sum fun b2 _ => ?_
  refine Finset.sum_le_sum fun b3 _ => ?_
  refine Finset.sum_le_sum fun b4 _ => ?_
  refine Finset.sum_le_sum fun b5 _ => ?_
  have t0 : 0 ≤ t := by linarith
  have e2 : t ^ b0.toNat * (t ^ b1.toNat * (t ^ b2.toNat * (t ^ b3.toNat * (t ^ b4.toNat *
      (t ^ b5.toNat * op b0 b1 b2 b3 b4 b5 F 0 0 0 0 0 0)))))
      = t ^ (b0.toNat + b1.toNat + b2.toNat + b3.toNat + b4.toNat + b5.toNat)
        * op b0 b1 b2 b3 b4 b5 F 0 0 0 0 0 0 := by
    simp only [pow_add]; ring
  rw [e2]
  have h5 : 0 ≤ |op b0 b1 b2 b3 b4 b5 F 0 0 0 0 0 0| * t^5 := by positivity
  split_ifs with hb
  · simp only [Bool.and_eq_true] at hb
    obtain ⟨⟨⟨⟨⟨r0, r1⟩, r2⟩, r3⟩, r4⟩, r5⟩ := hb
    subst r0 r1 r2 r3 r4 r5
    change op true true true true true true F 0 0 0 0 0 0 * t^6
      - |op true true true true true true F 0 0 0 0 0 0| * t^5
      ≤ t^6 * op true true true true true true F 0 0 0 0 0 0
    rw [mul_comm (t^6)]
    linarith
  · have hn : b0.toNat + b1.toNat + b2.toNat + b3.toNat + b4.toNat + b5.toNat ≤ 5 := by
      revert hb
      cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> decide
    have hp := pow_le_pow_right₀ ht hn
    have h1 := mul_le_mul_of_nonneg_right hp (abs_nonneg (op b0 b1 b2 b3 b4 b5 F 0 0 0 0 0 0))
    have h2 := mul_le_mul_of_nonneg_left (neg_abs_le (op b0 b1 b2 b3 b4 b5 F 0 0 0 0 0 0))
      (pow_nonneg t0 (b0.toNat + b1.toNat + b2.toNat + b3.toNat + b4.toNat + b5.toNat))
    linarith

/-- A family of functions of six variables, continuous in the parameter. -/
def CF (G : ℝ → Fn6) : Prop := ∀ x0 x1 x2 x3 x4 x5 : ℝ, Continuous fun l => G l x0 x1 x2 x3 x4 x5

theorem CF_op0 (b : Bool) (G : ℝ → Fn6) (h : CF G) : CF (fun l => op0 b (G l)) := by
  intro x0 x1 x2 x3 x4 x5
  exact (continuous_const.mul (h 1 x1 x2 x3 x4 x5)).add
    (continuous_const.mul (h 0 x1 x2 x3 x4 x5))

theorem CF_op1 (b : Bool) (G : ℝ → Fn6) (h : CF G) : CF (fun l => op1 b (G l)) := by
  intro x0 x1 x2 x3 x4 x5
  exact (continuous_const.mul (h x0 1 x2 x3 x4 x5)).add
    (continuous_const.mul (h x0 0 x2 x3 x4 x5))

theorem CF_op2 (b : Bool) (G : ℝ → Fn6) (h : CF G) : CF (fun l => op2 b (G l)) := by
  intro x0 x1 x2 x3 x4 x5
  exact (continuous_const.mul (h x0 x1 1 x3 x4 x5)).add
    (continuous_const.mul (h x0 x1 0 x3 x4 x5))

theorem CF_op3 (b : Bool) (G : ℝ → Fn6) (h : CF G) : CF (fun l => op3 b (G l)) := by
  intro x0 x1 x2 x3 x4 x5
  exact (continuous_const.mul (h x0 x1 x2 1 x4 x5)).add
    (continuous_const.mul (h x0 x1 x2 0 x4 x5))

theorem CF_op4 (b : Bool) (G : ℝ → Fn6) (h : CF G) : CF (fun l => op4 b (G l)) := by
  intro x0 x1 x2 x3 x4 x5
  exact (continuous_const.mul (h x0 x1 x2 x3 1 x5)).add
    (continuous_const.mul (h x0 x1 x2 x3 0 x5))

theorem CF_op5 (b : Bool) (G : ℝ → Fn6) (h : CF G) : CF (fun l => op5 b (G l)) := by
  intro x0 x1 x2 x3 x4 x5
  exact (continuous_const.mul (h x0 x1 x2 x3 x4 1)).add
    (continuous_const.mul (h x0 x1 x2 x3 x4 0))

theorem CF_op (b0 b1 b2 b3 b4 b5 : Bool) (G : ℝ → Fn6) (h : CF G) : CF (fun l => op b0 b1 b2 b3 b4 b5 (G l)) :=
  CF_op5 b5 _ (CF_op4 b4 _ (CF_op3 b3 _ (CF_op2 b2 _ (CF_op1 b1 _ (CF_op0 b0 _ h)))))

/-- If the top coefficient is `4` along a continuous family, the functions are positive at all large
equal weights, uniformly for the parameter in `[0, 1]`. -/
theorem diag_pos (G : ℝ → Fn6) (hM : ∀ l, MA (G l)) (hC : CF G)
    (h4 : ∀ l, op true true true true true true (G l) 0 0 0 0 0 0 = 4) :
    ∃ C : ℝ, ∀ t : ℝ, 1 ≤ t → C ≤ t → ∀ l ∈ Set.Icc (0:ℝ) 1, 0 < G l t t t t t t := by
  have hc : Continuous (fun l => ∑ b0 : Bool, ∑ b1 : Bool, ∑ b2 : Bool, ∑ b3 : Bool, ∑ b4 : Bool, ∑ b5 : Bool, |op b0 b1 b2 b3 b4 b5 (G l) 0 0 0 0 0 0|) := by
    refine continuous_finsetSum _ fun b0 _ => ?_
    refine continuous_finsetSum _ fun b1 _ => ?_
    refine continuous_finsetSum _ fun b2 _ => ?_
    refine continuous_finsetSum _ fun b3 _ => ?_
    refine continuous_finsetSum _ fun b4 _ => ?_
    refine continuous_finsetSum _ fun b5 _ => ?_
    exact (CF_op b0 b1 b2 b3 b4 b5 G hC 0 0 0 0 0 0).abs
  obtain ⟨C, hCb⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc (0:ℝ) 1) hc.continuousOn
  refine ⟨C, fun t ht hCt l hl => ?_⟩
  have h1 := diag_lower (G l) (hM l) t ht
  rw [h4 l] at h1
  have h2 := (le_abs_self _).trans (hCb l hl)
  have h5 : 0 < t^5 := by positivity
  have h3 := mul_le_mul_of_nonneg_right (h2.trans hCt) h5.le
  have h6 : t * t^5 = t^6 := by ring
  have h7 : 0 < t^6 := by positivity
  linarith

end KGW.PS
