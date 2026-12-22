import ThreeVertices.NormalForm.Expressions

/-! # Test points for the kernel evaluations, bounds, affine functions -/

open KGW KGW.PS

namespace Three.NF
set_option maxRecDepth 100000

/-- Test points: `y2, y3` in `0..5`, and the 0/1 values of `w1, w2, w3, u1, u2, u3`. -/
def ps (y2 y3 b7 b8 b9 b10 b11 b12 : ℕ) : ℕ → ℕ
  | 0 => 2^44 | 1 => 2^238 | 2 => 2^1208 | 3 => 2^6058 | 4 => 2^30308 | 5 => y2 | 6 => y3
  | 7 => b7 | 8 => b8 | 9 => b9 | 10 => b10 | 11 => b11 | 12 => b12 | _ => 0

theorem bd : ∀ j < 5, EE.n (fun i => if i < 5 then tr (ps 5 5 1 1 1 1 1 1) j i else ps 5 5 1 1 1 1 1 1 i) < ps 5 5 1 1 1 1 1 1 j := by
  decide +kernel
theorem dg5 : EE.d 5 ≤ 5 := by decide +kernel
theorem dg6 : EE.d 6 ≤ 5 := by decide +kernel

theorem test5 (y2 y3 b7 b8 b9 b10 b11 b12 : ℕ) (h5 : y2 ≤ 5) (h6 : y3 ≤ 5) (h7 : b7 ≤ 1) (h8 : b8 ≤ 1) (h9 : b9 ≤ 1) (h10 : b10 ≤ 1)
    (h11 : b11 ≤ 1) (h12 : b12 ≤ 1) (hz : EE.z (fun i => (ps y2 y3 b7 b8 b9 b10 b11 b12 i : ℤ)) = 0) (l1 l2 l3 a y1 : ℝ) :
    EE.r (pp l1 l2 l3 a y1 y2 y3 b7 b8 b9 b10 b11 b12) = 0 := by
  refine EE.test 5 (ps y2 y3 b7 b8 b9 b10 b11 b12) (fun j hj => ?_) hz _ (fun i hi => ?_)
  · have h1 : ∀ i, ps y2 y3 b7 b8 b9 b10 b11 b12 i ≤ ps 5 5 1 1 1 1 1 1 i := by
      intro i
      unfold ps
      split <;> first | exact le_rfl | assumption
    refine lt_of_le_of_lt (EE.n_mono fun i => ?_) ((bd j hj).trans_le (le_of_eq ?_))
    · split_ifs
      · unfold tr; split_ifs
        · exact h1 i
        · exact le_rfl
      · exact h1 i
    · interval_cases j <;> rfl
  · match i, hi with
    | 5, _ => rfl
    | 6, _ => rfl
    | 7, _ => rfl
    | 8, _ => rfl
    | 9, _ => rfl
    | 10, _ => rfl
    | 11, _ => rfl
    | 12, _ => rfl
    | (k + 13), _ => simp [ps, pp]

theorem test (b7 b8 b9 b10 b11 b12 : ℕ) (h7 : b7 ≤ 1) (h8 : b8 ≤ 1) (h9 : b9 ≤ 1) (h10 : b10 ≤ 1) (h11 : b11 ≤ 1) (h12 : b12 ≤ 1)
    (hz : ∀ y2 < 6, ∀ y3 < 6, EE.z (fun i => (ps y2 y3 b7 b8 b9 b10 b11 b12 i : ℤ)) = 0) (l1 l2 l3 a y1 y2 y3 : ℝ) :
    EE.r (pp l1 l2 l3 a y1 y2 y3 b7 b8 b9 b10 b11 b12) = 0 := by
  refine EE.grid 6 dg6 _ fun k6 h6 => ?_
  refine EE.grid 5 dg5 _ fun k5 h5 => ?_
  have e : Function.update (Function.update (pp l1 l2 l3 a y1 y2 y3 b7 b8 b9 b10 b11 b12) 6 (k6:ℝ)) 5 (k5:ℝ) =
      pp l1 l2 l3 a y1 k5 k6 b7 b8 b9 b10 b11 b12 := by
    funext i; unfold pp; split <;> simp_all [Function.update]
  rw [e]
  exact test5 k5 k6 b7 b8 b9 b10 b11 b12 (by omega) (by omega) h7 h8 h9 h10 h11 h12 (hz k5 h5 k6 h6) _ _ _ _ _

/-- A function affine in each variable that vanishes on `{0,1}^6` vanishes. -/
theorem MA_zero (F : Fn6) (h : MA F)
    (h0 : ∀ b0 b1 b2 b3 b4 b5 : ℕ, b0 ≤ 1 → b1 ≤ 1 → b2 ≤ 1 → b3 ≤ 1 → b4 ≤ 1 → b5 ≤ 1 → F b0 b1 b2 b3 b4 b5 = 0)
    (x0 x1 x2 x3 x4 x5 : ℝ) : F x0 x1 x2 x3 x4 x5 = 0 := by
  obtain ⟨a0, a1, a2, a3, a4, a5⟩ := h
  have two : ∀ f : ℝ → ℝ, (∀ b : ℕ, b ≤ 1 → f b = 0) → f 0 = 0 ∧ f 1 = 0 := fun f hf =>
    ⟨by simpa using hf 0 (by norm_num), by simpa using hf 1 le_rfl⟩
  have s5 : ∀ b0 b1 b2 b3 b4 : ℕ, b0 ≤ 1 → b1 ≤ 1 → b2 ≤ 1 → b3 ≤ 1 → b4 ≤ 1 → F b0 b1 b2 b3 b4 x5 = 0 := by
    intro b0 b1 b2 b3 b4 h0' h1 h2 h3 h4
    obtain ⟨e0, e1⟩ := two (fun t => F b0 b1 b2 b3 b4 t) (fun b hb => h0 b0 b1 b2 b3 b4 b h0' h1 h2 h3 h4 hb)
    rw [a5, e0, e1]; ring
  have s4 : ∀ b0 b1 b2 b3 : ℕ, b0 ≤ 1 → b1 ≤ 1 → b2 ≤ 1 → b3 ≤ 1 → F b0 b1 b2 b3 x4 x5 = 0 := by
    intro b0 b1 b2 b3 h0' h1 h2 h3
    obtain ⟨e0, e1⟩ := two (fun t => F b0 b1 b2 b3 t x5) (fun b hb => s5 b0 b1 b2 b3 b h0' h1 h2 h3 hb)
    rw [a4, e0, e1]; ring
  have s3 : ∀ b0 b1 b2 : ℕ, b0 ≤ 1 → b1 ≤ 1 → b2 ≤ 1 → F b0 b1 b2 x3 x4 x5 = 0 := by
    intro b0 b1 b2 h0' h1 h2
    obtain ⟨e0, e1⟩ := two (fun t => F b0 b1 b2 t x4 x5) (fun b hb => s4 b0 b1 b2 b h0' h1 h2 hb)
    rw [a3, e0, e1]; ring
  have s2 : ∀ b0 b1 : ℕ, b0 ≤ 1 → b1 ≤ 1 → F b0 b1 x2 x3 x4 x5 = 0 := by
    intro b0 b1 h0' h1
    obtain ⟨e0, e1⟩ := two (fun t => F b0 b1 t x3 x4 x5) (fun b hb => s3 b0 b1 b h0' h1 hb)
    rw [a2, e0, e1]; ring
  have s1 : ∀ b0 : ℕ, b0 ≤ 1 → F b0 x1 x2 x3 x4 x5 = 0 := by
    intro b0 h0'
    obtain ⟨e0, e1⟩ := two (fun t => F b0 t x2 x3 x4 x5) (fun b hb => s2 b0 b h0' hb)
    rw [a1, e0, e1]; ring
  obtain ⟨e0, e1⟩ := two (fun t => F t x1 x2 x3 x4 x5) s1
  rw [a0, e0, e1]; ring

theorem aff (E : Ex) (i : ℕ) (hd : E.d i ≤ 1) (v : ℕ → ℝ) (t : ℝ) : E.r (Function.update v i t) =
    E.r (Function.update v i 0) + t * (E.r (Function.update v i 1) - E.r (Function.update v i 0)) := by
  obtain ⟨P, hP, eP⟩ := E.poly i v
  obtain ⟨b, c, rfl⟩ := Polynomial.exists_eq_X_add_C_of_natDegree_le_one (hP.trans hd)
  rw [← eP, ← eP, ← eP]; simp; ring

theorem FR_MA (l1 l2 l3 a y1 y2 y3 : ℝ) :
    MA (fun w1 w2 w3 u3 u2 u1 => FR l1 l2 l3 a y1 y2 y3 w1 w2 w3 u1 u2 u3) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro w1 w2 w3 u3 u2 u1 <;> simp only [← FE_r]
  · have e : ∀ t, pp l1 l2 l3 a y1 y2 y3 t w2 w3 u1 u2 u3 =
        Function.update (pp l1 l2 l3 a y1 y2 y3 w1 w2 w3 u1 u2 u3) 7 t := by
      intro t; funext i; unfold pp; split <;> simp_all [Function.update]
    rw [e w1, e 0, e 1]; exact aff FE 7 (dg 7 (by norm_num) (by norm_num)) _ _
  · have e : ∀ t, pp l1 l2 l3 a y1 y2 y3 w1 t w3 u1 u2 u3 =
        Function.update (pp l1 l2 l3 a y1 y2 y3 w1 w2 w3 u1 u2 u3) 8 t := by
      intro t; funext i; unfold pp; split <;> simp_all [Function.update]
    rw [e w2, e 0, e 1]; exact aff FE 8 (dg 8 (by norm_num) (by norm_num)) _ _
  · have e : ∀ t, pp l1 l2 l3 a y1 y2 y3 w1 w2 t u1 u2 u3 =
        Function.update (pp l1 l2 l3 a y1 y2 y3 w1 w2 w3 u1 u2 u3) 9 t := by
      intro t; funext i; unfold pp; split <;> simp_all [Function.update]
    rw [e w3, e 0, e 1]; exact aff FE 9 (dg 9 (by norm_num) (by norm_num)) _ _
  · have e : ∀ t, pp l1 l2 l3 a y1 y2 y3 w1 w2 w3 u1 u2 t =
        Function.update (pp l1 l2 l3 a y1 y2 y3 w1 w2 w3 u1 u2 u3) 12 t := by
      intro t; funext i; unfold pp; split <;> simp_all [Function.update]
    rw [e u3, e 0, e 1]; exact aff FE 12 (dg 12 (by norm_num) (by norm_num)) _ _
  · have e : ∀ t, pp l1 l2 l3 a y1 y2 y3 w1 w2 w3 u1 t u3 =
        Function.update (pp l1 l2 l3 a y1 y2 y3 w1 w2 w3 u1 u2 u3) 11 t := by
      intro t; funext i; unfold pp; split <;> simp_all [Function.update]
    rw [e u2, e 0, e 1]; exact aff FE 11 (dg 11 (by norm_num) (by norm_num)) _ _
  · have e : ∀ t, pp l1 l2 l3 a y1 y2 y3 w1 w2 w3 t u2 u3 =
        Function.update (pp l1 l2 l3 a y1 y2 y3 w1 w2 w3 u1 u2 u3) 10 t := by
      intro t; funext i; unfold pp; split <;> simp_all [Function.update]
    rw [e u1, e 0, e 1]; exact aff FE 10 (dg 10 (by norm_num) (by norm_num)) _ _

theorem MA_comb (F H : Fn6) (c : ℝ) (hF : MA F) (hH : MA H) :
    MA (fun x0 x1 x2 x3 x4 x5 => F x0 x1 x2 x3 x4 x5 + c * H x0 x1 x2 x3 x4 x5) := by
  obtain ⟨a0, a1, a2, a3, a4, a5⟩ := hF
  obtain ⟨b0, b1, b2, b3, b4, b5⟩ := hH
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro x0 x1 x2 x3 x4 x5 <;> simp only []
  · linear_combination a0 x0 x1 x2 x3 x4 x5 + c * b0 x0 x1 x2 x3 x4 x5
  · linear_combination a1 x0 x1 x2 x3 x4 x5 + c * b1 x0 x1 x2 x3 x4 x5
  · linear_combination a2 x0 x1 x2 x3 x4 x5 + c * b2 x0 x1 x2 x3 x4 x5
  · linear_combination a3 x0 x1 x2 x3 x4 x5 + c * b3 x0 x1 x2 x3 x4 x5
  · linear_combination a4 x0 x1 x2 x3 x4 x5 + c * b4 x0 x1 x2 x3 x4 x5
  · linear_combination a5 x0 x1 x2 x3 x4 x5 + c * b5 x0 x1 x2 x3 x4 x5

end Three.NF
