import Criterion.Sufficiency

/-! # Functions of six variables that are affine in each variable, and the signs of their 64 coefficients -/

namespace KGW.PS

set_option maxRecDepth 20000

abbrev Fn6 := ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ

/-- Affine in each of the six variables. -/
def MA (F : Fn6) : Prop :=
  (∀ x0 x1 x2 x3 x4 x5 : ℝ, F x0 x1 x2 x3 x4 x5 = F 0 x1 x2 x3 x4 x5 + x0 * (F 1 x1 x2 x3 x4 x5 - F 0 x1 x2 x3 x4 x5)) ∧
  (∀ x0 x1 x2 x3 x4 x5 : ℝ, F x0 x1 x2 x3 x4 x5 = F x0 0 x2 x3 x4 x5 + x1 * (F x0 1 x2 x3 x4 x5 - F x0 0 x2 x3 x4 x5)) ∧
  (∀ x0 x1 x2 x3 x4 x5 : ℝ, F x0 x1 x2 x3 x4 x5 = F x0 x1 0 x3 x4 x5 + x2 * (F x0 x1 1 x3 x4 x5 - F x0 x1 0 x3 x4 x5)) ∧
  (∀ x0 x1 x2 x3 x4 x5 : ℝ, F x0 x1 x2 x3 x4 x5 = F x0 x1 x2 0 x4 x5 + x3 * (F x0 x1 x2 1 x4 x5 - F x0 x1 x2 0 x4 x5)) ∧
  (∀ x0 x1 x2 x3 x4 x5 : ℝ, F x0 x1 x2 x3 x4 x5 = F x0 x1 x2 x3 0 x5 + x4 * (F x0 x1 x2 x3 1 x5 - F x0 x1 x2 x3 0 x5)) ∧
  (∀ x0 x1 x2 x3 x4 x5 : ℝ, F x0 x1 x2 x3 x4 x5 = F x0 x1 x2 x3 x4 0 + x5 * (F x0 x1 x2 x3 x4 1 - F x0 x1 x2 x3 x4 0))

/-- Nonnegative on the closed orthant. -/
def NN (F : Fn6) : Prop := ∀ x0 x1 x2 x3 x4 x5 : ℝ, 0 ≤ x0 → 0 ≤ x1 → 0 ≤ x2 → 0 ≤ x3 → 0 ≤ x4 → 0 ≤ x5 → 0 ≤ F x0 x1 x2 x3 x4 x5

def kz : Bool → Bool → ℤ
  | true, true => 1
  | true, false => -1
  | false, true => 0
  | false, false => 1

theorem aff_nonneg {a b : ℝ} (h : ∀ t : ℝ, 0 ≤ t → 0 ≤ a + t * b) : 0 ≤ a ∧ 0 ≤ b := by
  have ha : 0 ≤ a := by simpa using h 0 le_rfl
  refine ⟨ha, ?_⟩
  by_contra hb
  push_neg at hb
  have h1 := h ((a+1)/(-b)) (div_nonneg (by linarith) (by linarith))
  have h2 : (a+1)/(-b) * b = -(a+1) := by rw [div_neg, neg_mul, div_mul_cancel₀ _ hb.ne]
  rw [h2] at h1
  linarith

def op0 (b : Bool) (F : Fn6) : Fn6 := fun x0 x1 x2 x3 x4 x5 =>
  (kz b true : ℝ) * F 1 x1 x2 x3 x4 x5 + (kz b false : ℝ) * F 0 x1 x2 x3 x4 x5

theorem MA_op0 (b : Bool) (F : Fn6) (h : MA F) : MA (op0 b F) := by
  obtain ⟨a0, a1, a2, a3, a4, a5⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro x0 x1 x2 x3 x4 x5 <;> simp only [op0]
  · ring
  · linear_combination (kz b true : ℝ) * a1 1 x1 x2 x3 x4 x5 + (kz b false : ℝ) * a1 0 x1 x2 x3 x4 x5
  · linear_combination (kz b true : ℝ) * a2 1 x1 x2 x3 x4 x5 + (kz b false : ℝ) * a2 0 x1 x2 x3 x4 x5
  · linear_combination (kz b true : ℝ) * a3 1 x1 x2 x3 x4 x5 + (kz b false : ℝ) * a3 0 x1 x2 x3 x4 x5
  · linear_combination (kz b true : ℝ) * a4 1 x1 x2 x3 x4 x5 + (kz b false : ℝ) * a4 0 x1 x2 x3 x4 x5
  · linear_combination (kz b true : ℝ) * a5 1 x1 x2 x3 x4 x5 + (kz b false : ℝ) * a5 0 x1 x2 x3 x4 x5

theorem NN_op0 (F : Fn6) (h : MA F) : NN F ↔ ∀ b, NN (op0 b F) := by
  have ha := h.1
  constructor
  · intro hF b x0 x1 x2 x3 x4 x5 h0 h1 h2 h3 h4 h5
    have := aff_nonneg (a := F 0 x1 x2 x3 x4 x5) (b := F 1 x1 x2 x3 x4 x5 - F 0 x1 x2 x3 x4 x5) (fun t ht => by
      have h1 := hF t x1 x2 x3 x4 x5 ht h1 h2 h3 h4 h5
      rw [ha] at h1; exact h1)
    cases b
    · simp only [op0, kz]; push_cast; linarith [this.1]
    · simp only [op0, kz]; push_cast; linarith [this.2]
  · intro hF x0 x1 x2 x3 x4 x5 h0 h1 h2 h3 h4 h5
    have t1 := hF true x0 x1 x2 x3 x4 x5 h0 h1 h2 h3 h4 h5
    have t0 := hF false x0 x1 x2 x3 x4 x5 h0 h1 h2 h3 h4 h5
    simp only [op0, kz] at t1 t0
    push_cast at t1 t0
    rw [ha]
    have : 0 ≤ x0 * (F 1 x1 x2 x3 x4 x5 - F 0 x1 x2 x3 x4 x5) := mul_nonneg h0 (by linarith)
    linarith

def op1 (b : Bool) (F : Fn6) : Fn6 := fun x0 x1 x2 x3 x4 x5 =>
  (kz b true : ℝ) * F x0 1 x2 x3 x4 x5 + (kz b false : ℝ) * F x0 0 x2 x3 x4 x5

theorem MA_op1 (b : Bool) (F : Fn6) (h : MA F) : MA (op1 b F) := by
  obtain ⟨a0, a1, a2, a3, a4, a5⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro x0 x1 x2 x3 x4 x5 <;> simp only [op1]
  · linear_combination (kz b true : ℝ) * a0 x0 1 x2 x3 x4 x5 + (kz b false : ℝ) * a0 x0 0 x2 x3 x4 x5
  · ring
  · linear_combination (kz b true : ℝ) * a2 x0 1 x2 x3 x4 x5 + (kz b false : ℝ) * a2 x0 0 x2 x3 x4 x5
  · linear_combination (kz b true : ℝ) * a3 x0 1 x2 x3 x4 x5 + (kz b false : ℝ) * a3 x0 0 x2 x3 x4 x5
  · linear_combination (kz b true : ℝ) * a4 x0 1 x2 x3 x4 x5 + (kz b false : ℝ) * a4 x0 0 x2 x3 x4 x5
  · linear_combination (kz b true : ℝ) * a5 x0 1 x2 x3 x4 x5 + (kz b false : ℝ) * a5 x0 0 x2 x3 x4 x5

theorem NN_op1 (F : Fn6) (h : MA F) : NN F ↔ ∀ b, NN (op1 b F) := by
  have ha := h.2.1
  constructor
  · intro hF b x0 x1 x2 x3 x4 x5 h0 h1 h2 h3 h4 h5
    have := aff_nonneg (a := F x0 0 x2 x3 x4 x5) (b := F x0 1 x2 x3 x4 x5 - F x0 0 x2 x3 x4 x5) (fun t ht => by
      have h1 := hF x0 t x2 x3 x4 x5 h0 ht h2 h3 h4 h5
      rw [ha] at h1; exact h1)
    cases b
    · simp only [op1, kz]; push_cast; linarith [this.1]
    · simp only [op1, kz]; push_cast; linarith [this.2]
  · intro hF x0 x1 x2 x3 x4 x5 h0 h1 h2 h3 h4 h5
    have t1 := hF true x0 x1 x2 x3 x4 x5 h0 h1 h2 h3 h4 h5
    have t0 := hF false x0 x1 x2 x3 x4 x5 h0 h1 h2 h3 h4 h5
    simp only [op1, kz] at t1 t0
    push_cast at t1 t0
    rw [ha]
    have : 0 ≤ x1 * (F x0 1 x2 x3 x4 x5 - F x0 0 x2 x3 x4 x5) := mul_nonneg h1 (by linarith)
    linarith

def op2 (b : Bool) (F : Fn6) : Fn6 := fun x0 x1 x2 x3 x4 x5 =>
  (kz b true : ℝ) * F x0 x1 1 x3 x4 x5 + (kz b false : ℝ) * F x0 x1 0 x3 x4 x5

theorem MA_op2 (b : Bool) (F : Fn6) (h : MA F) : MA (op2 b F) := by
  obtain ⟨a0, a1, a2, a3, a4, a5⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro x0 x1 x2 x3 x4 x5 <;> simp only [op2]
  · linear_combination (kz b true : ℝ) * a0 x0 x1 1 x3 x4 x5 + (kz b false : ℝ) * a0 x0 x1 0 x3 x4 x5
  · linear_combination (kz b true : ℝ) * a1 x0 x1 1 x3 x4 x5 + (kz b false : ℝ) * a1 x0 x1 0 x3 x4 x5
  · ring
  · linear_combination (kz b true : ℝ) * a3 x0 x1 1 x3 x4 x5 + (kz b false : ℝ) * a3 x0 x1 0 x3 x4 x5
  · linear_combination (kz b true : ℝ) * a4 x0 x1 1 x3 x4 x5 + (kz b false : ℝ) * a4 x0 x1 0 x3 x4 x5
  · linear_combination (kz b true : ℝ) * a5 x0 x1 1 x3 x4 x5 + (kz b false : ℝ) * a5 x0 x1 0 x3 x4 x5

theorem NN_op2 (F : Fn6) (h : MA F) : NN F ↔ ∀ b, NN (op2 b F) := by
  have ha := h.2.2.1
  constructor
  · intro hF b x0 x1 x2 x3 x4 x5 h0 h1 h2 h3 h4 h5
    have := aff_nonneg (a := F x0 x1 0 x3 x4 x5) (b := F x0 x1 1 x3 x4 x5 - F x0 x1 0 x3 x4 x5) (fun t ht => by
      have h1 := hF x0 x1 t x3 x4 x5 h0 h1 ht h3 h4 h5
      rw [ha] at h1; exact h1)
    cases b
    · simp only [op2, kz]; push_cast; linarith [this.1]
    · simp only [op2, kz]; push_cast; linarith [this.2]
  · intro hF x0 x1 x2 x3 x4 x5 h0 h1 h2 h3 h4 h5
    have t1 := hF true x0 x1 x2 x3 x4 x5 h0 h1 h2 h3 h4 h5
    have t0 := hF false x0 x1 x2 x3 x4 x5 h0 h1 h2 h3 h4 h5
    simp only [op2, kz] at t1 t0
    push_cast at t1 t0
    rw [ha]
    have : 0 ≤ x2 * (F x0 x1 1 x3 x4 x5 - F x0 x1 0 x3 x4 x5) := mul_nonneg h2 (by linarith)
    linarith

def op3 (b : Bool) (F : Fn6) : Fn6 := fun x0 x1 x2 x3 x4 x5 =>
  (kz b true : ℝ) * F x0 x1 x2 1 x4 x5 + (kz b false : ℝ) * F x0 x1 x2 0 x4 x5

theorem MA_op3 (b : Bool) (F : Fn6) (h : MA F) : MA (op3 b F) := by
  obtain ⟨a0, a1, a2, a3, a4, a5⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro x0 x1 x2 x3 x4 x5 <;> simp only [op3]
  · linear_combination (kz b true : ℝ) * a0 x0 x1 x2 1 x4 x5 + (kz b false : ℝ) * a0 x0 x1 x2 0 x4 x5
  · linear_combination (kz b true : ℝ) * a1 x0 x1 x2 1 x4 x5 + (kz b false : ℝ) * a1 x0 x1 x2 0 x4 x5
  · linear_combination (kz b true : ℝ) * a2 x0 x1 x2 1 x4 x5 + (kz b false : ℝ) * a2 x0 x1 x2 0 x4 x5
  · ring
  · linear_combination (kz b true : ℝ) * a4 x0 x1 x2 1 x4 x5 + (kz b false : ℝ) * a4 x0 x1 x2 0 x4 x5
  · linear_combination (kz b true : ℝ) * a5 x0 x1 x2 1 x4 x5 + (kz b false : ℝ) * a5 x0 x1 x2 0 x4 x5

theorem NN_op3 (F : Fn6) (h : MA F) : NN F ↔ ∀ b, NN (op3 b F) := by
  have ha := h.2.2.2.1
  constructor
  · intro hF b x0 x1 x2 x3 x4 x5 h0 h1 h2 h3 h4 h5
    have := aff_nonneg (a := F x0 x1 x2 0 x4 x5) (b := F x0 x1 x2 1 x4 x5 - F x0 x1 x2 0 x4 x5) (fun t ht => by
      have h1 := hF x0 x1 x2 t x4 x5 h0 h1 h2 ht h4 h5
      rw [ha] at h1; exact h1)
    cases b
    · simp only [op3, kz]; push_cast; linarith [this.1]
    · simp only [op3, kz]; push_cast; linarith [this.2]
  · intro hF x0 x1 x2 x3 x4 x5 h0 h1 h2 h3 h4 h5
    have t1 := hF true x0 x1 x2 x3 x4 x5 h0 h1 h2 h3 h4 h5
    have t0 := hF false x0 x1 x2 x3 x4 x5 h0 h1 h2 h3 h4 h5
    simp only [op3, kz] at t1 t0
    push_cast at t1 t0
    rw [ha]
    have : 0 ≤ x3 * (F x0 x1 x2 1 x4 x5 - F x0 x1 x2 0 x4 x5) := mul_nonneg h3 (by linarith)
    linarith

def op4 (b : Bool) (F : Fn6) : Fn6 := fun x0 x1 x2 x3 x4 x5 =>
  (kz b true : ℝ) * F x0 x1 x2 x3 1 x5 + (kz b false : ℝ) * F x0 x1 x2 x3 0 x5

theorem MA_op4 (b : Bool) (F : Fn6) (h : MA F) : MA (op4 b F) := by
  obtain ⟨a0, a1, a2, a3, a4, a5⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro x0 x1 x2 x3 x4 x5 <;> simp only [op4]
  · linear_combination (kz b true : ℝ) * a0 x0 x1 x2 x3 1 x5 + (kz b false : ℝ) * a0 x0 x1 x2 x3 0 x5
  · linear_combination (kz b true : ℝ) * a1 x0 x1 x2 x3 1 x5 + (kz b false : ℝ) * a1 x0 x1 x2 x3 0 x5
  · linear_combination (kz b true : ℝ) * a2 x0 x1 x2 x3 1 x5 + (kz b false : ℝ) * a2 x0 x1 x2 x3 0 x5
  · linear_combination (kz b true : ℝ) * a3 x0 x1 x2 x3 1 x5 + (kz b false : ℝ) * a3 x0 x1 x2 x3 0 x5
  · ring
  · linear_combination (kz b true : ℝ) * a5 x0 x1 x2 x3 1 x5 + (kz b false : ℝ) * a5 x0 x1 x2 x3 0 x5

theorem NN_op4 (F : Fn6) (h : MA F) : NN F ↔ ∀ b, NN (op4 b F) := by
  have ha := h.2.2.2.2.1
  constructor
  · intro hF b x0 x1 x2 x3 x4 x5 h0 h1 h2 h3 h4 h5
    have := aff_nonneg (a := F x0 x1 x2 x3 0 x5) (b := F x0 x1 x2 x3 1 x5 - F x0 x1 x2 x3 0 x5) (fun t ht => by
      have h1 := hF x0 x1 x2 x3 t x5 h0 h1 h2 h3 ht h5
      rw [ha] at h1; exact h1)
    cases b
    · simp only [op4, kz]; push_cast; linarith [this.1]
    · simp only [op4, kz]; push_cast; linarith [this.2]
  · intro hF x0 x1 x2 x3 x4 x5 h0 h1 h2 h3 h4 h5
    have t1 := hF true x0 x1 x2 x3 x4 x5 h0 h1 h2 h3 h4 h5
    have t0 := hF false x0 x1 x2 x3 x4 x5 h0 h1 h2 h3 h4 h5
    simp only [op4, kz] at t1 t0
    push_cast at t1 t0
    rw [ha]
    have : 0 ≤ x4 * (F x0 x1 x2 x3 1 x5 - F x0 x1 x2 x3 0 x5) := mul_nonneg h4 (by linarith)
    linarith

def op5 (b : Bool) (F : Fn6) : Fn6 := fun x0 x1 x2 x3 x4 x5 =>
  (kz b true : ℝ) * F x0 x1 x2 x3 x4 1 + (kz b false : ℝ) * F x0 x1 x2 x3 x4 0

theorem MA_op5 (b : Bool) (F : Fn6) (h : MA F) : MA (op5 b F) := by
  obtain ⟨a0, a1, a2, a3, a4, a5⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro x0 x1 x2 x3 x4 x5 <;> simp only [op5]
  · linear_combination (kz b true : ℝ) * a0 x0 x1 x2 x3 x4 1 + (kz b false : ℝ) * a0 x0 x1 x2 x3 x4 0
  · linear_combination (kz b true : ℝ) * a1 x0 x1 x2 x3 x4 1 + (kz b false : ℝ) * a1 x0 x1 x2 x3 x4 0
  · linear_combination (kz b true : ℝ) * a2 x0 x1 x2 x3 x4 1 + (kz b false : ℝ) * a2 x0 x1 x2 x3 x4 0
  · linear_combination (kz b true : ℝ) * a3 x0 x1 x2 x3 x4 1 + (kz b false : ℝ) * a3 x0 x1 x2 x3 x4 0
  · linear_combination (kz b true : ℝ) * a4 x0 x1 x2 x3 x4 1 + (kz b false : ℝ) * a4 x0 x1 x2 x3 x4 0
  · ring

theorem NN_op5 (F : Fn6) (h : MA F) : NN F ↔ ∀ b, NN (op5 b F) := by
  have ha := h.2.2.2.2.2
  constructor
  · intro hF b x0 x1 x2 x3 x4 x5 h0 h1 h2 h3 h4 h5
    have := aff_nonneg (a := F x0 x1 x2 x3 x4 0) (b := F x0 x1 x2 x3 x4 1 - F x0 x1 x2 x3 x4 0) (fun t ht => by
      have h1 := hF x0 x1 x2 x3 x4 t h0 h1 h2 h3 h4 ht
      rw [ha] at h1; exact h1)
    cases b
    · simp only [op5, kz]; push_cast; linarith [this.1]
    · simp only [op5, kz]; push_cast; linarith [this.2]
  · intro hF x0 x1 x2 x3 x4 x5 h0 h1 h2 h3 h4 h5
    have t1 := hF true x0 x1 x2 x3 x4 x5 h0 h1 h2 h3 h4 h5
    have t0 := hF false x0 x1 x2 x3 x4 x5 h0 h1 h2 h3 h4 h5
    simp only [op5, kz] at t1 t0
    push_cast at t1 t0
    rw [ha]
    have : 0 ≤ x5 * (F x0 x1 x2 x3 x4 1 - F x0 x1 x2 x3 x4 0) := mul_nonneg h5 (by linarith)
    linarith

def op (b0 b1 b2 b3 b4 b5 : Bool) (F : Fn6) : Fn6 := (op5 b5 (op4 b4 (op3 b3 (op2 b2 (op1 b1 (op0 b0 F))))))

theorem NN_op (F : Fn6) (h : MA F) : NN F ↔ ∀ b0 b1 b2 b3 b4 b5, NN (op b0 b1 b2 b3 b4 b5 F) := by
  rw [NN_op0 F h]
  refine forall_congr' fun b0 => ?_
  have h0 := MA_op0 b0 F h
  rw [NN_op1 _ h0]
  refine forall_congr' fun b1 => ?_
  have h1 := MA_op1 b1 _ h0
  rw [NN_op2 _ h1]
  refine forall_congr' fun b2 => ?_
  have h2 := MA_op2 b2 _ h1
  rw [NN_op3 _ h2]
  refine forall_congr' fun b3 => ?_
  have h3 := MA_op3 b3 _ h2
  rw [NN_op4 _ h3]
  refine forall_congr' fun b4 => ?_
  have h4 := MA_op4 b4 _ h3
  rw [NN_op5 _ h4]
  rfl

theorem op_const (b0 b1 b2 b3 b4 b5 : Bool) (F : Fn6) (x0 x1 x2 x3 x4 x5 : ℝ) :
    op b0 b1 b2 b3 b4 b5 F x0 x1 x2 x3 x4 x5 = op b0 b1 b2 b3 b4 b5 F 0 0 0 0 0 0 := rfl

/-- The real value of a bit. -/
noncomputable def bv (b : Bool) : ℝ := if b then 1 else 0

/-- The Moebius coefficient of a function of six variables. -/
noncomputable def cf (F : Fn6) (m : ℕ) : ℝ := ∑ s ∈ Finset.range 64,
  if s &&& m = s then (-1) ^ (pop6 m - pop6 s) * F (maskW s 0) (maskW s 1) (maskW s 2) (maskW s 3)
    (maskW s 4) (maskW s 5) else 0

theorem kz_prod : ∀ m < 64, ∀ s < 64, (if s &&& m = s then (-1:ℤ) ^ (pop6 m - pop6 s) else 0) =
    kz (m.testBit 0) (s.testBit 0) * kz (m.testBit 1) (s.testBit 1) * kz (m.testBit 2) (s.testBit 2) * kz (m.testBit 3) (s.testBit 3) * kz (m.testBit 4) (s.testBit 4) * kz (m.testBit 5) (s.testBit 5) := by
  decide +kernel

theorem sum_bits (g : Bool → Bool → Bool → Bool → Bool → Bool → ℝ) :
    ∑ s ∈ Finset.range 64, g (s.testBit 0) (s.testBit 1) (s.testBit 2) (s.testBit 3) (s.testBit 4) (s.testBit 5) =
    g false false false false false false
    + g true false false false false false
    + g false true false false false false
    + g true true false false false false
    + g false false true false false false
    + g true false true false false false
    + g false true true false false false
    + g true true true false false false
    + g false false false true false false
    + g true false false true false false
    + g false true false true false false
    + g true true false true false false
    + g false false true true false false
    + g true false true true false false
    + g false true true true false false
    + g true true true true false false
    + g false false false false true false
    + g true false false false true false
    + g false true false false true false
    + g true true false false true false
    + g false false true false true false
    + g true false true false true false
    + g false true true false true false
    + g true true true false true false
    + g false false false true true false
    + g true false false true true false
    + g false true false true true false
    + g true true false true true false
    + g false false true true true false
    + g true false true true true false
    + g false true true true true false
    + g true true true true true false
    + g false false false false false true
    + g true false false false false true
    + g false true false false false true
    + g true true false false false true
    + g false false true false false true
    + g true false true false false true
    + g false true true false false true
    + g true true true false false true
    + g false false false true false true
    + g true false false true false true
    + g false true false true false true
    + g true true false true false true
    + g false false true true false true
    + g true false true true false true
    + g false true true true false true
    + g true true true true false true
    + g false false false false true true
    + g true false false false true true
    + g false true false false true true
    + g true true false false true true
    + g false false true false true true
    + g true false true false true true
    + g false true true false true true
    + g true true true false true true
    + g false false false true true true
    + g true false false true true true
    + g false true false true true true
    + g true true false true true true
    + g false false true true true true
    + g true false true true true true
    + g false true true true true true
    + g true true true true true true := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rfl

theorem cf_eq (F : Fn6) (m : ℕ) (hm : m < 64) : cf F m = op (m.testBit 0) (m.testBit 1) (m.testBit 2) (m.testBit 3) (m.testBit 4) (m.testBit 5) F 0 0 0 0 0 0 := by
  have e : cf F m = ∑ s ∈ Finset.range 64, (fun b0 b1 b2 b3 b4 b5 : Bool =>
      ((kz (m.testBit 0) b0 * kz (m.testBit 1) b1 * kz (m.testBit 2) b2 * kz (m.testBit 3) b3 * kz (m.testBit 4) b4 * kz (m.testBit 5) b5 : ℤ) : ℝ)
        * F (bv b0) (bv b1) (bv b2) (bv b3) (bv b4) (bv b5)) (s.testBit 0) (s.testBit 1) (s.testBit 2) (s.testBit 3) (s.testBit 4) (s.testBit 5) := by
    refine Finset.sum_congr rfl fun s hs => ?_
    have := kz_prod m hm s (Finset.mem_range.1 hs)
    simp only [← this, bv, maskW]
    split_ifs <;> push_cast <;> ring
  refine (e.trans (sum_bits (fun b0 b1 b2 b3 b4 b5 : Bool =>
      ((kz (m.testBit 0) b0 * kz (m.testBit 1) b1 * kz (m.testBit 2) b2 * kz (m.testBit 3) b3 * kz (m.testBit 4) b4 * kz (m.testBit 5) b5 : ℤ) : ℝ)
        * F (bv b0) (bv b1) (bv b2) (bv b3) (bv b4) (bv b5)))).trans ?_
  have b1 : bv true = 1 := rfl
  have b0 : bv false = 0 := rfl
  simp only [b1, b0, op, op0, op1, op2, op3, op4, op5]
  push_cast
  ring

theorem bits_surj (b0 b1 b2 b3 b4 b5 : Bool) : ∃ m < 64, Nat.testBit m 0 = b0 ∧ Nat.testBit m 1 = b1 ∧ Nat.testBit m 2 = b2 ∧ Nat.testBit m 3 = b3 ∧ Nat.testBit m 4 = b4 ∧ Nat.testBit m 5 = b5 := by
  refine ⟨1 * b0.toNat + 2 * b1.toNat + 4 * b2.toNat + 8 * b3.toNat + 16 * b4.toNat + 32 * b5.toNat, ?_⟩
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> decide

/-- For a function affine in each variable: all 64 coefficients are nonnegative iff the function is
nonnegative on the closed orthant. -/
theorem cf_iff (F : Fn6) (h : MA F) : (∀ m < 64, 0 ≤ cf F m) ↔ NN F := by
  rw [NN_op F h]
  constructor
  · intro H b0 b1 b2 b3 b4 b5 x0 x1 x2 x3 x4 x5 _ _ _ _ _ _
    obtain ⟨m, hm, e0, e1, e2, e3, e4, e5⟩ := bits_surj b0 b1 b2 b3 b4 b5
    have := H m hm
    rw [cf_eq F m hm, e0, e1, e2, e3, e4, e5] at this
    rw [op_const]; exact this
  · intro H m hm
    rw [cf_eq F m hm]
    exact H (m.testBit 0) (m.testBit 1) (m.testBit 2) (m.testBit 3) (m.testBit 4) (m.testBit 5) 0 0 0 0 0 0 le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl

theorem aff_strict {a b s t : ℝ} (h : ∀ t : ℝ, 0 ≤ t → 0 ≤ a + t * b) (hs : 0 ≤ s)
    (hp : 0 < a + s * b) (ht : 0 < t) : 0 < a + t * b := by
  obtain ⟨ha, hb⟩ := aff_nonneg h
  rcases ha.lt_or_eq with h1 | h1
  · have := mul_nonneg ht.le hb; linarith
  · rcases hb.lt_or_eq with h2 | h2
    · have := mul_pos ht h2; linarith
    · rw [← h1, ← h2] at hp; simp at hp

/-- A nonnegative function on the orthant, affine in each variable, that is positive somewhere on
the orthant, is positive wherever all the variables are positive. -/
theorem MA_strict (F : Fn6) (h : MA F) (hF : NN F) (y0 y1 y2 y3 y4 y5 x0 x1 x2 x3 x4 x5 : ℝ)
    (g0 : 0 ≤ y0) (g1 : 0 ≤ y1) (g2 : 0 ≤ y2) (g3 : 0 ≤ y3) (g4 : 0 ≤ y4) (g5 : 0 ≤ y5)
    (h0 : 0 < x0) (h1 : 0 < x1) (h2 : 0 < x2) (h3 : 0 < x3) (h4 : 0 < x4) (h5 : 0 < x5)
    (hp : 0 < F y0 y1 y2 y3 y4 y5) : 0 < F x0 x1 x2 x3 x4 x5 := by
  obtain ⟨a0, a1, a2, a3, a4, a5⟩ := h
  have s0 : 0 < F x0 y1 y2 y3 y4 y5 := by
    rw [a0]
    refine aff_strict (s := y0) (fun t ht => ?_) g0 ?_ h0
    · rw [← a0]; exact hF t y1 y2 y3 y4 y5 ht g1 g2 g3 g4 g5
    · rw [← a0]; exact hp
  have s1 : 0 < F x0 x1 y2 y3 y4 y5 := by
    rw [a1]
    refine aff_strict (s := y1) (fun t ht => ?_) g1 ?_ h1
    · rw [← a1]; exact hF x0 t y2 y3 y4 y5 h0.le ht g2 g3 g4 g5
    · rw [← a1]; exact s0
  have s2 : 0 < F x0 x1 x2 y3 y4 y5 := by
    rw [a2]
    refine aff_strict (s := y2) (fun t ht => ?_) g2 ?_ h2
    · rw [← a2]; exact hF x0 x1 t y3 y4 y5 h0.le h1.le ht g3 g4 g5
    · rw [← a2]; exact s1
  have s3 : 0 < F x0 x1 x2 x3 y4 y5 := by
    rw [a3]
    refine aff_strict (s := y3) (fun t ht => ?_) g3 ?_ h3
    · rw [← a3]; exact hF x0 x1 x2 t y4 y5 h0.le h1.le h2.le ht g4 g5
    · rw [← a3]; exact s2
  have s4 : 0 < F x0 x1 x2 x3 x4 y5 := by
    rw [a4]
    refine aff_strict (s := y4) (fun t ht => ?_) g4 ?_ h4
    · rw [← a4]; exact hF x0 x1 x2 x3 t y5 h0.le h1.le h2.le h3.le ht g5
    · rw [← a4]; exact s3
  have s5 : 0 < F x0 x1 x2 x3 x4 x5 := by
    rw [a5]
    refine aff_strict (s := y5) (fun t ht => ?_) g5 ?_ h5
    · rw [← a5]; exact hF x0 x1 x2 x3 x4 t h0.le h1.le h2.le h3.le h4.le ht
    · rw [← a5]; exact s4
  exact s5

theorem comm01 (u w : ℝ) (T : Table ℝ) : ed1 w (ed0 u T) = ed0 u (ed1 w T) := by
  funext k; fin_cases k <;> simp only [ed0, ed1, Matrix.cons_val] <;> simp <;> ring
theorem comm02 (u w : ℝ) (T : Table ℝ) : ed2 w (ed0 u T) = ed0 u (ed2 w T) := by
  funext k; fin_cases k <;> simp only [ed0, ed2, Matrix.cons_val] <;> simp <;> ring
theorem comm03 (u w : ℝ) (T : Table ℝ) : ed3 w (ed0 u T) = ed0 u (ed3 w T) := by
  funext k; fin_cases k <;> simp only [ed0, ed3, Matrix.cons_val] <;> simp <;> ring
theorem comm04 (u w : ℝ) (T : Table ℝ) : ed4 w (ed0 u T) = ed0 u (ed4 w T) := by
  funext k; fin_cases k <;> simp only [ed0, ed4, Matrix.cons_val] <;> simp <;> ring
theorem comm05 (u w : ℝ) (T : Table ℝ) : ed5 w (ed0 u T) = ed0 u (ed5 w T) := by
  funext k; fin_cases k <;> simp only [ed0, ed5, Matrix.cons_val] <;> simp <;> ring
theorem comm12 (u w : ℝ) (T : Table ℝ) : ed2 w (ed1 u T) = ed1 u (ed2 w T) := by
  funext k; fin_cases k <;> simp only [ed1, ed2, Matrix.cons_val] <;> simp <;> ring
theorem comm13 (u w : ℝ) (T : Table ℝ) : ed3 w (ed1 u T) = ed1 u (ed3 w T) := by
  funext k; fin_cases k <;> simp only [ed1, ed3, Matrix.cons_val] <;> simp <;> ring
theorem comm14 (u w : ℝ) (T : Table ℝ) : ed4 w (ed1 u T) = ed1 u (ed4 w T) := by
  funext k; fin_cases k <;> simp only [ed1, ed4, Matrix.cons_val] <;> simp <;> ring
theorem comm15 (u w : ℝ) (T : Table ℝ) : ed5 w (ed1 u T) = ed1 u (ed5 w T) := by
  funext k; fin_cases k <;> simp only [ed1, ed5, Matrix.cons_val] <;> simp <;> ring
theorem comm23 (u w : ℝ) (T : Table ℝ) : ed3 w (ed2 u T) = ed2 u (ed3 w T) := by
  funext k; fin_cases k <;> simp only [ed2, ed3, Matrix.cons_val] <;> simp <;> ring
theorem comm24 (u w : ℝ) (T : Table ℝ) : ed4 w (ed2 u T) = ed2 u (ed4 w T) := by
  funext k; fin_cases k <;> simp only [ed2, ed4, Matrix.cons_val] <;> simp <;> ring
theorem comm25 (u w : ℝ) (T : Table ℝ) : ed5 w (ed2 u T) = ed2 u (ed5 w T) := by
  funext k; fin_cases k <;> simp only [ed2, ed5, Matrix.cons_val] <;> simp <;> ring
theorem comm34 (u w : ℝ) (T : Table ℝ) : ed4 w (ed3 u T) = ed3 u (ed4 w T) := by
  funext k; fin_cases k <;> simp only [ed3, ed4, Matrix.cons_val] <;> simp <;> ring
theorem comm35 (u w : ℝ) (T : Table ℝ) : ed5 w (ed3 u T) = ed3 u (ed5 w T) := by
  funext k; fin_cases k <;> simp only [ed3, ed5, Matrix.cons_val] <;> simp <;> ring
theorem comm45 (u w : ℝ) (T : Table ℝ) : ed5 w (ed4 u T) = ed4 u (ed5 w T) := by
  funext k; fin_cases k <;> simp only [ed4, ed5, Matrix.cons_val] <;> simp <;> ring

/-- `Phi` after adding terminal edges with the given weights. -/
noncomputable def Fw (T : Table ℝ) : Fn6 := fun w0 w1 w2 w3 w4 w5 => Ph (edAll w0 w1 w2 w3 w4 w5 T)

theorem MA_Fw (T : Table ℝ) : MA (Fw T) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro x0 x1 x2 x3 x4 x5 <;> simp only [Fw, edAll]
  · simp only [comm01, comm02, comm03, comm04, comm05, Ph_ed0]; ring
  · simp only [comm12, comm13, comm14, comm15, Ph_ed1]; ring
  · simp only [comm23, comm24, comm25, Ph_ed2]; ring
  · simp only [comm34, comm35, Ph_ed3]; ring
  · simp only [comm45, Ph_ed4]; ring
  · simp only [Ph_ed5]; ring

end KGW.PS
