import CoverFour.Positivity.PolynomialD

/-!
# `D ≥ 0` (Theorem 7.1)

`Gf_nonneg`: the gradient at `(∑ a, ∑ b, ∑ c)` is nonnegative (Lemma 7.2). `face_nonneg`: if one of `p, q, r` is 0, the form is `D0`,
up to a factor (formula (7.1) and Remark 7.5). `DD_nonneg`: so one of the three may be made 0 (Lemma 7.3).
-/

namespace CoverFour

lemma sv_nonneg {a : Fin 3 → ℝ} (h : ∀ i, 0 ≤ a i) : 0 ≤ sv a := by
  unfold sv; linarith [h 0, h 1, h 2]
lemma sv_pos {a : Fin 3 → ℝ} (h : ∀ i, 0 < a i) : 0 < sv a := by
  unfold sv; linarith [h 0, h 1, h 2]

lemma Tb_hh (b a y : Fin 3 → ℝ) : Tb b (hv a y) (hv a y) =
    sv a ^ 2 * Tb b y y - 2 * sv a * sv y * Tb b y a + sv y ^ 2 * Tb b a a := by
  unfold Tb hv; ring
lemma Tb_hb (b a y : Fin 3 → ℝ) : Tb b (hv a y) (hv b y) = sv b * (sv a * Tb b y y - sv y * Tb b y a) := by
  unfold Tb hv sv; ring
lemma Tb_bb (b y : Fin 3 → ℝ) : Tb b (hv b y) (hv b y) = sv b * (sv b * Tb b y y - ev b * sv y ^ 2) := by
  unfold Tb hv sv ev; ring

/-- The sum of nine squares of Lemma 7.2 (b), without denominators. -/
lemma nine_nonneg (b c p q r : Fin 3 → ℝ) (β γ : ℝ) (hb : ∀ i, 0 ≤ b i) (hc : ∀ i, 0 ≤ c i) :
    0 ≤ β ^ 2 * (Tb b p p * Tb c r r) - 2 * β * γ * (Tb b p q * Tb c p r) + γ ^ 2 * (Tb b q q * Tb c p p) := by
  have e : β ^ 2 * (Tb b p p * Tb c r r) - 2 * β * γ * (Tb b p q * Tb c p r) + γ ^ 2 * (Tb b q q * Tb c p p) =
      (b 1 * b 2) * ((c 1 * c 2) * (β * r 0 * p 0 - γ * q 0 * p 0) ^ 2 + (c 0 * c 2) * (β * r 1 * p 0 - γ * q 0 * p 1) ^ 2
        + (c 0 * c 1) * (β * r 2 * p 0 - γ * q 0 * p 2) ^ 2)
      + (b 0 * b 2) * ((c 1 * c 2) * (β * r 0 * p 1 - γ * q 1 * p 0) ^ 2 + (c 0 * c 2) * (β * r 1 * p 1 - γ * q 1 * p 1) ^ 2
        + (c 0 * c 1) * (β * r 2 * p 1 - γ * q 1 * p 2) ^ 2)
      + (b 0 * b 1) * ((c 1 * c 2) * (β * r 0 * p 2 - γ * q 2 * p 0) ^ 2 + (c 0 * c 2) * (β * r 1 * p 2 - γ * q 2 * p 1) ^ 2
        + (c 0 * c 1) * (β * r 2 * p 2 - γ * q 2 * p 2) ^ 2) := by
    unfold Tb; ring
  rw [e]
  have := hb 0; have := hb 1; have := hb 2; have := hc 0; have := hc 1; have := hc 2
  positivity

/-- Lemma 7.2 (b): the gradient is nonnegative. -/
lemma Gf_nonneg (a b c y : Fin 3 → ℝ) (hb : ∀ i, 0 < b i) (hc : ∀ i, 0 < c i) (hy : ∀ i, 0 < y i) :
    0 ≤ Gf a b c y := by
  have h := nine_nonneg b c (hv a y) (hv b y) (hv c y) (sv b) (sv c) (fun i => (hb i).le) (fun i => (hc i).le)
  have e : Gf a b c y * (sv y ^ 2 * (sv b * sv c)) =
      2 * (sv b ^ 2 * (Tb b (hv a y) (hv a y) * Tb c (hv c y) (hv c y))
        - 2 * sv b * sv c * (Tb b (hv a y) (hv b y) * Tb c (hv a y) (hv c y))
        + sv c ^ 2 * (Tb b (hv b y) (hv b y) * Tb c (hv a y) (hv a y))) := by
    rw [Gf_eq, Tb_bb b, Tb_bb c, Tb_hb b, Tb_hb c, Tb_hh b a, Tb_hh c a]; ring
  have p : 0 < sv y ^ 2 * (sv b * sv c) := by have := sv_pos hb; have := sv_pos hc; have := sv_pos hy; positivity
  exact nonneg_of_mul_nonneg_left (by rw [e]; linarith) p

/-! ## One variable equal to 0 -/

lemma face_eq (q r : ℝ) (a b c y : Fin 3 → ℝ) :
    q * r * DD 0 q r a b c y = D0 a (fun i => r * b i) (fun i => q * c i) y := by
  simp only [D0, triA, triW, crs, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  unfold DD Pf Qf; ring

/-- A continuous function that is nonnegative on the right of 0 is nonnegative at 0. -/
lemma nonneg_zero_of_pos {f : ℝ → ℝ} (hf : Continuous f) (h : ∀ t, 0 < t → 0 ≤ f t) : 0 ≤ f 0 :=
  ge_of_tendsto (hf.continuousWithinAt (s := Set.Ioi 0) (x := 0)) (Filter.eventually_of_mem self_mem_nhdsWithin fun t ht => h t ht)

lemma face_nonneg (H : tri_st) (q r : ℝ) (a b c y : Fin 3 → ℝ) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (hc : ∀ i, 0 ≤ c i) (hy : ∀ i, 0 ≤ y i) : 0 ≤ DD 0 q r a b c y := by
  have key : ∀ q r : ℝ, 0 < q → 0 < r → 0 ≤ DD 0 q r a b c y := fun q r hq hr => by
    have h := H a (fun i => r * b i) (fun i => q * c i) y ha (fun i => mul_nonneg hr.le (hb i))
      (fun i => mul_nonneg hq.le (hc i)) hy
    rw [← face_eq] at h
    exact nonneg_of_mul_nonneg_right h (mul_pos hq hr)
  have := nonneg_zero_of_pos (f := fun t => DD 0 (q + t) (r + t) a b c y)
    (by unfold DD; fun_prop)
    (fun t ht => key _ _ (by linarith) (by linarith))
  simpa using this

/-! ## Removing one variable -/

/-- `D` on the segment in the direction `(∑ a, ∑ b, ∑ c)`. -/
lemma DD_shift (t p q r : ℝ) (a b c y : Fin 3 → ℝ) :
    DD (p + t * sv a) (q + t * sv b) (r + t * sv c) a b c y = DD p q r a b c y
      + t * (p * Gf a b c y + q * Gf b a c y + r * Gf c a b y)
      + t ^ 2 / 2 * (sv a * Gf a b c y + sv b * Gf b a c y + sv c * Gf c a b y) := by
  unfold DD Gf; rw [Qf_comm a b c y, Qf_comm a c b y, Qf_comm b c a y]; ring

/-- Case in which `a` gives the smallest quotient. -/
lemma DD_nonneg_aux (H : tri_st) (p q r : ℝ) (a b c y : Fin 3 → ℝ) (hp : 0 ≤ p)
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (hc : ∀ i, 0 < c i) (hy : ∀ i, 0 < y i)
    (h1 : p / sv a ≤ q / sv b) (h2 : p / sv a ≤ r / sv c) : 0 ≤ DD p q r a b c y := by
  have sa := sv_pos ha; have sb := sv_pos hb; have sc := sv_pos hc
  have ht : 0 ≤ p / sv a := by positivity
  have h1' : 0 ≤ q - p / sv a * sv b := by have := (le_div_iff₀ sb).1 h1; linarith
  have h2' : 0 ≤ r - p / sv a * sv c := by have := (le_div_iff₀ sc).1 h2; linarith
  have e := DD_shift (p / sv a) 0 (q - p / sv a * sv b) (r - p / sv a * sv c) a b c y
  rw [show 0 + p / sv a * sv a = p by field_simp; simp, sub_add_cancel, sub_add_cancel] at e
  rw [e]
  have f := face_nonneg H _ _ a b c y h1' h2' (fun i => (ha i).le) (fun i => (hb i).le) (fun i => (hc i).le)
    (fun i => (hy i).le)
  have ga := Gf_nonneg a b c y hb hc hy
  have gb := Gf_nonneg b a c y ha hc hy
  have gc := Gf_nonneg c a b y ha hb hy
  have := sa.le; have := sb.le; have := sc.le
  positivity

lemma DD_nonneg_pos (H : tri_st) (p q r : ℝ) (a b c y : Fin 3 → ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (hc : ∀ i, 0 < c i) (hy : ∀ i, 0 < y i) : 0 ≤ DD p q r a b c y := by
  rcases le_total (p / sv a) (q / sv b) with h1 | h1
  · rcases le_total (p / sv a) (r / sv c) with h2 | h2
    · exact DD_nonneg_aux H p q r a b c y hp ha hb hc hy h1 h2
    · rw [← DD_swap02]; exact DD_nonneg_aux H r q p c b a y hr hc hb ha hy (h2.trans h1) h2
  · rcases le_total (q / sv b) (r / sv c) with h2 | h2
    · rw [← DD_swap01]; exact DD_nonneg_aux H q p r b a c y hq hb ha hc hy h1 h2
    · rw [← DD_swap02]; exact DD_nonneg_aux H r q p c b a y hr hc hb ha hy h2 (h2.trans h1)

lemma cont_Pf {a b c y : ℝ → Fin 3 → ℝ} (ha : ∀ i, Continuous fun t => a t i) (hb : ∀ i, Continuous fun t => b t i)
    (hc : ∀ i, Continuous fun t => c t i) (hy : ∀ i, Continuous fun t => y t i) :
    Continuous fun t => Pf (a t) (b t) (c t) (y t) := by
  have := ha 0; have := ha 1; have := ha 2; have := hb 0; have := hb 1; have := hb 2
  have := hc 0; have := hc 1; have := hc 2; have := hy 0; have := hy 1; have := hy 2
  unfold Pf
  fun_prop

lemma cont_Qf {a b c y : ℝ → Fin 3 → ℝ} (ha : ∀ i, Continuous fun t => a t i) (hb : ∀ i, Continuous fun t => b t i)
    (hc : ∀ i, Continuous fun t => c t i) (hy : ∀ i, Continuous fun t => y t i) :
    Continuous fun t => Qf (a t) (b t) (c t) (y t) := by
  have := ha 0; have := ha 1; have := ha 2; have := hb 0; have := hb 1; have := hb 2
  have := hc 0; have := hc 1; have := hc 2; have := hy 0; have := hy 1; have := hy 2
  unfold Qf
  fun_prop

/-- `D ≥ 0`. -/
theorem DD_nonneg (H : tri_st) (p q r : ℝ) (a b c y : Fin 3 → ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (hc : ∀ i, 0 ≤ c i) (hy : ∀ i, 0 ≤ y i) : 0 ≤ DD p q r a b c y := by
  have := nonneg_zero_of_pos
    (f := fun t => DD p q r (fun i => a i + t) (fun i => b i + t) (fun i => c i + t) (fun i => y i + t))
    (by
      have ca : ∀ a : Fin 3 → ℝ, ∀ i, Continuous fun t : ℝ => a i + t := fun a i => by fun_prop
      have h1 := cont_Pf (ca a) (ca b) (ca c) (ca y); have h2 := cont_Pf (ca b) (ca a) (ca c) (ca y)
      have h3 := cont_Pf (ca c) (ca a) (ca b) (ca y); have h4 := cont_Qf (ca a) (ca b) (ca c) (ca y)
      have h5 := cont_Qf (ca a) (ca c) (ca b) (ca y); have h6 := cont_Qf (ca b) (ca c) (ca a) (ca y)
      unfold DD
      exact ((((h1.const_mul _).add (h2.const_mul _)).add (h3.const_mul _)).add (h4.const_mul _)).add (h5.const_mul _)
        |>.add (h6.const_mul _))
    (fun t ht => DD_nonneg_pos H p q r _ _ _ _ hp hq hr (fun i => add_pos_of_nonneg_of_pos (ha i) ht)
      (fun i => add_pos_of_nonneg_of_pos (hb i) ht) (fun i => add_pos_of_nonneg_of_pos (hc i) ht)
      (fun i => add_pos_of_nonneg_of_pos (hy i) ht))
  simpa using this

end CoverFour
