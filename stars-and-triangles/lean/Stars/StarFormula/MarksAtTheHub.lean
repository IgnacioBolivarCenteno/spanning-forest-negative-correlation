import Stars.StarFormula.DegreeTwo

/-!
# Marks at the hub add up
-/

open KGW
namespace Stars

set_option maxHeartbeats 4000000

/-- Degree at most 2, in the form of the interpolation formula at 0, 1, -1. -/
def Quad (f : ℝ → ℝ) : Prop := ∀ x, f x = f 0 + (f 1 - f (-1)) / 2 * x + ((f 1 + f (-1)) / 2 - f 0) * x ^ 2

theorem mean1_comm (p q : ℝ) (f : ℝ → ℝ → ℝ) :
    (mean1 p fun x => mean1 q fun y => f x y) = mean1 q fun y => mean1 p fun x => f x y := by
  simp only [mean1, div_eq_mul_inv]; ring

theorem mean1_congr {p : ℝ} {f g : ℝ → ℝ} (h : ∀ x, f x = g x) : mean1 p f = mean1 p g := by
  rw [funext h]

theorem Quad.mean1 {p : ℝ} {f : ℝ → ℝ → ℝ} (h : ∀ y, Quad fun x => f x y) : Quad fun x => mean1 p fun y => f x y := by
  intro x
  have h0 := h 0 x; have h1 := h (1 + p) x
  simp only at h0 h1
  simp only [Stars.mean1]
  rw [h0, h1]; ring

/-- Independent marks with means `a` and `b` add up, for functions of degree at most 2. -/
theorem mean1_add {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {f : ℝ → ℝ} (h : Quad f) :
    (Stars.mean1 a fun x => Stars.mean1 b fun y => f (x + y)) = Stars.mean1 (a + b) f := by
  have h1 : 1 + a ≠ 0 := by positivity
  have h2 : 1 + b ≠ 0 := by positivity
  have h3 : 1 + (a + b) ≠ 0 := by positivity
  simp only [Stars.mean1]
  rw [h (0 + (1 + b)), h (1 + a + 0), h (1 + a + (1 + b)), h (1 + (a + b)), h (0 + 0)]
  field_simp
  ring

/-- Four marks. -/
theorem mean_add {p q : Fin 4 → ℝ} (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) (F : ℝ → ℝ → ℝ → ℝ → ℝ)
    (h0 : ∀ b c d, Quad fun x => F x b c d) (h1 : ∀ a c d, Quad fun x => F a x c d)
    (h2 : ∀ a b d, Quad fun x => F a b x d) (h3 : ∀ a b c, Quad fun x => F a b c x) :
    (mean q fun n => mean p fun m => F (n 0 + m 0) (n 1 + m 1) (n 2 + m 2) (n 3 + m 3)) =
      mean (q + p) fun n => F (n 0) (n 1) (n 2) (n 3) := by
  simp only [mean, Matrix.cons_val, Pi.add_apply]
  rw [← mean1_add (hq 0) (hp 0) (Quad.mean1 fun b => Quad.mean1 fun c => Quad.mean1 fun d => h0 b c d)]
  refine mean1_congr fun a => ?_
  rw [mean1_congr fun b => mean1_congr fun c => mean1_comm (q 3) (p 0) _, mean1_congr fun b => mean1_comm (q 2) (p 0) _,
    mean1_comm (q 1) (p 0)]
  refine mean1_congr fun a' => ?_
  rw [← mean1_add (hq 1) (hp 1) (Quad.mean1 fun c => Quad.mean1 fun d => h1 (a + a') c d)]
  refine mean1_congr fun b => ?_
  rw [mean1_congr fun c => mean1_comm (q 3) (p 1) _, mean1_comm (q 2) (p 1)]
  refine mean1_congr fun b' => ?_
  rw [← mean1_add (hq 2) (hp 2) (Quad.mean1 fun d => h2 (a + a') (b + b') d)]
  refine mean1_congr fun c => ?_
  rw [mean1_comm (q 3) (p 2)]
  refine mean1_congr fun c' => ?_
  exact mean1_add (hq 3) (hp 3) (h3 (a + a') (b + b') (c + c'))

/-- `Psi` with the marks `a, b, c, d` added at the hub. -/
noncomputable def hubPsi (s : St ℝ) (a b c d : ℝ) : ℝ := Psi { s with h := fun i => s.h i + ![a, b, c, d] i }

theorem hubPsi_eq (s : St ℝ) {v : Fin 4 → ℝ} {a b c d : ℝ} (h0 : v 0 = s.h 0 + a) (h1 : v 1 = s.h 1 + b)
    (h2 : v 2 = s.h 2 + c) (h3 : v 3 = s.h 3 + d) : Psi { s with h := v } = hubPsi s a b c d := by
  have : v = fun i => s.h i + ![a, b, c, d] i := by
    funext i; fin_cases i
    exacts [h0, h1, h2, h3]
  rw [this, hubPsi]

theorem hubPsi_quad (s : St ℝ) (a b c d : ℝ) : (Quad fun x => hubPsi s x b c d) ∧ (Quad fun x => hubPsi s a x c d) ∧
    (Quad fun x => hubPsi s a b x d) ∧ Quad fun x => hubPsi s a b c x := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro x <;> simp only [hubPsi, Psi, Psi0_eq, Matrix.cons_val] <;> ring

theorem hub_add_pf : hub_add_st := by
  intro s p q hp hq
  have e1 : ∀ n m : Fin 4 → ℝ, Psi { s with h := fun i => s.h i + n i + m i } =
      hubPsi s (n 0 + m 0) (n 1 + m 1) (n 2 + m 2) (n 3 + m 3) := fun n m =>
    hubPsi_eq s (add_assoc _ _ _) (add_assoc _ _ _) (add_assoc _ _ _) (add_assoc _ _ _)
  have e2 : ∀ n : Fin 4 → ℝ, Psi { s with h := fun i => s.h i + n i } = hubPsi s (n 0) (n 1) (n 2) (n 3) := fun n =>
    hubPsi_eq s rfl rfl rfl rfl
  simp only [e1, e2]
  exact mean_add hp hq (hubPsi s) (fun b c d => (hubPsi_quad s 0 b c d).1) (fun a c d => (hubPsi_quad s a 0 c d).2.1)
    (fun a b d => (hubPsi_quad s a b 0 d).2.2.1) (fun a b c => (hubPsi_quad s a b c 0).2.2.2)

end Stars
