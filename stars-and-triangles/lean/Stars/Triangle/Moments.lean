import Stars.Triangle.Definitions
import ThreeVertices.TableProduct

/-!
# The three moments of the triangle

The three functions of the marks are affine in each of the twelve marks, because every terminal occurs once in each
product. The mean of such a function is its value at the means `s`, and there the identities are polynomial identities.
-/

open KGW Finset
namespace Stars

set_option maxHeartbeats 4000000

/-- Degree at most 1. -/
def triMoment_Aff (f : ℝ → ℝ) : Prop := ∀ x, f x = f 0 + x * (f 1 - f 0)

theorem triMoment_mean1 {p : ℝ} (hp : 0 ≤ p) {f : ℝ → ℝ} (h : triMoment_Aff f) : mean1 p f = f p := by
  have h1 : 1 + p ≠ 0 := by positivity
  simp only [mean1]
  rw [h (1 + p), h p]
  field_simp
  ring

/-- Affine in each of the four entries. -/
def triMoment_MA (f : (Fin 4 → ℝ) → ℝ) : Prop := ∀ a b c d : ℝ, (triMoment_Aff fun x => f ![x, b, c, d]) ∧ (triMoment_Aff fun x => f ![a, x, c, d]) ∧
  (triMoment_Aff fun x => f ![a, b, x, d]) ∧ triMoment_Aff fun x => f ![a, b, c, x]

theorem triMoment_mean {p : Fin 4 → ℝ} (hp : ∀ i, 0 ≤ p i) {f : (Fin 4 → ℝ) → ℝ} (h : triMoment_MA f) : mean p f = f p := by
  have e : p = ![p 0, p 1, p 2, p 3] := by funext i; fin_cases i <;> rfl
  have e3 : ∀ a b c, mean1 (p 3) (fun d => f ![a, b, c, d]) = f ![a, b, c, p 3] := fun a b c =>
    triMoment_mean1 (hp 3) (h a b c 0).2.2.2
  have e2 : ∀ a b, mean1 (p 2) (fun c => f ![a, b, c, p 3]) = f ![a, b, p 2, p 3] := fun a b =>
    triMoment_mean1 (hp 2) (h a b 0 (p 3)).2.2.1
  have e1 : ∀ a, mean1 (p 1) (fun b => f ![a, b, p 2, p 3]) = f ![a, p 1, p 2, p 3] := fun a =>
    triMoment_mean1 (hp 1) (h a 0 (p 2) (p 3)).2.1
  have e0 : mean1 (p 0) (fun a => f ![a, p 1, p 2, p 3]) = f ![p 0, p 1, p 2, p 3] :=
    triMoment_mean1 (hp 0) (h 0 (p 1) (p 2) (p 3)).1
  simp only [mean, e3, e2, e1, e0]
  rw [← e]

theorem triMoment_mean3 {s : Fin 3 → Fin 4 → ℝ} (hs : ∀ i a, 0 ≤ s i a) {f : (Fin 3 → Fin 4 → ℝ) → ℝ}
    (h0 : ∀ b c, triMoment_MA fun a => f ![a, b, c]) (h1 : ∀ a c, triMoment_MA fun b => f ![a, b, c])
    (h2 : ∀ a b, triMoment_MA fun c => f ![a, b, c]) : mean3 s f = f s := by
  have e : s = ![s 0, s 1, s 2] := by funext i; fin_cases i <;> rfl
  have e2 : ∀ a b, mean (s 2) (fun c => f ![a, b, c]) = f ![a, b, s 2] := fun a b => triMoment_mean (hs 2) (h2 a b)
  have e1 : ∀ a, mean (s 1) (fun b => f ![a, b, s 2]) = f ![a, s 1, s 2] := fun a => triMoment_mean (hs 1) (h1 a (s 2))
  have e0 : mean (s 0) (fun a => f ![a, s 1, s 2]) = f ![s 0, s 1, s 2] := triMoment_mean (hs 0) (h0 (s 1) (s 2))
  simp only [mean3, e2, e1, e0]
  rw [← e]

/-! ## The bilinear form and the 2 x 2 minors -/

/-- `uᵀ g v`. -/
noncomputable def triMoment_bil (g : Fin 3 → Fin 3 → ℝ) (t : ℝ) (u v : Fin 3 → ℝ) : ℝ :=
  (u 0 * g 0 0 * v 0 + u 0 * g 0 1 * v 1 + u 0 * g 0 2 * v 2 + (u 1 * g 1 0 * v 0 + u 1 * g 1 1 * v 1 + u 1 * g 1 2 * v 2)
    + (u 2 * g 2 0 * v 0 + u 2 * g 2 1 * v 1 + u 2 * g 2 2 * v 2)) / t

theorem triMoment_triR (s : Fin 3 → Fin 4 → ℝ) (r : Fin 3 → ℝ) (n : Fin 3 → Fin 4 → ℝ) : triR s r n =
    ![triMoment_bil (triG s r) (tri14 s r) (fun i => n i 0) fun i => n i 2, triMoment_bil (triG s r) (tri14 s r) (fun i => n i 0) fun i => n i 3,
      triMoment_bil (triG s r) (tri14 s r) (fun i => n i 1) fun i => n i 2, triMoment_bil (triG s r) (tri14 s r) (fun i => n i 1) fun i => n i 3] := by
  simp only [triR, triMoment_bil, Fin.sum_univ_three]

/-- `(a × b) · θ (c × d)`. -/
def triMoment_cr (θ : Fin 3 → Fin 3 → ℝ) (n : Fin 3 → Fin 4 → ℝ) : ℝ :=
  let u0 := n 1 0 * n 2 1 - n 2 0 * n 1 1
  let u1 := n 2 0 * n 0 1 - n 0 0 * n 2 1
  let u2 := n 0 0 * n 1 1 - n 1 0 * n 0 1
  let v0 := n 1 2 * n 2 3 - n 2 2 * n 1 3
  let v1 := n 2 2 * n 0 3 - n 0 2 * n 2 3
  let v2 := n 0 2 * n 1 3 - n 1 2 * n 0 3
  u0 * θ 0 0 * v0 + u0 * θ 0 1 * v1 + u0 * θ 0 2 * v2 + (u1 * θ 1 0 * v0 + u1 * θ 1 1 * v1 + u1 * θ 1 2 * v2)
    + (u2 * θ 2 0 * v0 + u2 * θ 2 1 * v1 + u2 * θ 2 2 * v2)

theorem triMoment_triK (s : Fin 3 → Fin 4 → ℝ) (r : Fin 3 → ℝ) (n : Fin 3 → Fin 4 → ℝ) : triK s r n = triMoment_cr (triTh s r) n := by
  simp only [triK, Fin.sum_univ_three]
  rfl

theorem triMoment_mean_bil {s : Fin 3 → Fin 4 → ℝ} (hs : ∀ i a, 0 ≤ s i a) (g : Fin 3 → Fin 3 → ℝ) (t : ℝ) {a c : Fin 4} (h : a ≠ c) :
    mean3 s (fun n => triMoment_bil g t (fun i => n i a) fun i => n i c) = triMoment_bil g t (fun i => s i a) fun i => s i c := by
  refine triMoment_mean3 (f := fun n => triMoment_bil g t (fun i => n i a) fun i => n i c) hs ?_ ?_ ?_ <;>
  · intro u v a' b' c' d'
    fin_cases a <;> fin_cases c <;> first
    | exact absurd rfl h
    | (refine ⟨?_, ?_, ?_, ?_⟩ <;> intro x <;>
        simp only [triMoment_bil, Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> ring)

theorem triMoment_mean_det {s : Fin 3 → Fin 4 → ℝ} (hs : ∀ i a, 0 ≤ s i a) (g : Fin 3 → Fin 3 → ℝ) (t : ℝ) :
    mean3 s (fun n => triMoment_bil g t (fun i => n i 0) (fun i => n i 2) * triMoment_bil g t (fun i => n i 1) (fun i => n i 3)
      - triMoment_bil g t (fun i => n i 0) (fun i => n i 3) * triMoment_bil g t (fun i => n i 1) fun i => n i 2) =
    triMoment_bil g t (fun i => s i 0) (fun i => s i 2) * triMoment_bil g t (fun i => s i 1) (fun i => s i 3)
      - triMoment_bil g t (fun i => s i 0) (fun i => s i 3) * triMoment_bil g t (fun i => s i 1) fun i => s i 2 := by
  refine triMoment_mean3 (f := fun n => triMoment_bil g t (fun i => n i 0) (fun i => n i 2) * triMoment_bil g t (fun i => n i 1) (fun i => n i 3)
      - triMoment_bil g t (fun i => n i 0) (fun i => n i 3) * triMoment_bil g t (fun i => n i 1) fun i => n i 2) hs ?_ ?_ ?_ <;>
  · intro u v a b c d
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intro x <;> simp only [triMoment_bil, Matrix.cons_val] <;> ring

theorem triMoment_mean_cr {s : Fin 3 → Fin 4 → ℝ} (hs : ∀ i a, 0 ≤ s i a) (θ : Fin 3 → Fin 3 → ℝ) :
    mean3 s (triMoment_cr θ) = triMoment_cr θ s := by
  refine triMoment_mean3 hs ?_ ?_ ?_ <;>
  · intro u v a b c d
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intro x <;> simp only [triMoment_cr, Matrix.cons_val] <;> ring

/-! ## The entries of the table -/

theorem triMoment_t (T S : Three.Tab) : tmul T S 7 = T 7 * S 14 + T 14 * S 7 ∧ tmul T S 11 = T 11 * S 14 + T 14 * S 11 ∧
    tmul T S 10 = T 10 * S 14 + T 14 * S 10 ∧ tmul T S 12 = T 12 * S 14 + T 14 * S 12 ∧
    tmul T S 6 = T 6 * S 14 + T 7 * S 12 + T 12 * S 7 + T 14 * S 6 ∧
    tmul T S 8 = T 8 * S 14 + T 10 * S 11 + T 11 * S 10 + T 14 * S 8 ∧ tmul T S 14 = T 14 * S 14 := by
  rw [Three.tmul_eq]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem triMoment_L (p : Fin 4 → ℝ) : Lam p 7 = p 0 * p 2 ∧ Lam p 11 = p 0 * p 3 ∧ Lam p 10 = p 1 * p 2 ∧ Lam p 12 = p 1 * p 3 ∧
    Lam p 6 = 0 ∧ Lam p 8 = 0 ∧ Lam p 14 = 1 + tot p := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Rewriting rules for the entries of `triT`. -/
macro "triMoment_entries" : tactic => `(tactic|
  simp only [triT, Pi.add_apply, Pi.smul_apply, smul_eq_mul, (triMoment_t _ _).1, (triMoment_t _ _).2.1, (triMoment_t _ _).2.2.1, (triMoment_t _ _).2.2.2.1,
    (triMoment_t _ _).2.2.2.2.1, (triMoment_t _ _).2.2.2.2.2.1, (triMoment_t _ _).2.2.2.2.2.2, (triMoment_L _).1, (triMoment_L _).2.1, (triMoment_L _).2.2.1,
    (triMoment_L _).2.2.2.1, (triMoment_L _).2.2.2.2.1, (triMoment_L _).2.2.2.2.2.1, (triMoment_L _).2.2.2.2.2.2, tot])

theorem triMoment_t14 (s : Fin 3 → Fin 4 → ℝ) (r : Fin 3 → ℝ) : triT s r 14 = tri14 s r := by
  triMoment_entries; simp only [tri14, tot]; ring

theorem triMoment_t7 (s : Fin 3 → Fin 4 → ℝ) (r : Fin 3 → ℝ) :
    triT s r 7 / tri14 s r = triMoment_bil (triG s r) (tri14 s r) (fun i => s i 0) fun i => s i 2 := by
  simp only [triMoment_bil]; congr 1
  triMoment_entries; simp only [triG, tot, Matrix.cons_val]; ring

theorem triMoment_t11 (s : Fin 3 → Fin 4 → ℝ) (r : Fin 3 → ℝ) :
    triT s r 11 / tri14 s r = triMoment_bil (triG s r) (tri14 s r) (fun i => s i 0) fun i => s i 3 := by
  simp only [triMoment_bil]; congr 1
  triMoment_entries; simp only [triG, tot, Matrix.cons_val]; ring

theorem triMoment_t10 (s : Fin 3 → Fin 4 → ℝ) (r : Fin 3 → ℝ) :
    triT s r 10 / tri14 s r = triMoment_bil (triG s r) (tri14 s r) (fun i => s i 1) fun i => s i 2 := by
  simp only [triMoment_bil]; congr 1
  triMoment_entries; simp only [triG, tot, Matrix.cons_val]; ring

theorem triMoment_t12 (s : Fin 3 → Fin 4 → ℝ) (r : Fin 3 → ℝ) :
    triT s r 12 / tri14 s r = triMoment_bil (triG s r) (tri14 s r) (fun i => s i 1) fun i => s i 3 := by
  simp only [triMoment_bil]; congr 1
  triMoment_entries; simp only [triG, tot, Matrix.cons_val]; ring

/-- The matrix `C` in `triTh`. -/
noncomputable def triMoment_C (s : Fin 3 → Fin 4 → ℝ) (r : Fin 3 → ℝ) : Fin 3 → Fin 3 → ℝ :=
  ![![1 + tot (s 0) + r 2 + r 1, -r 2, -r 1], ![-r 2, 1 + tot (s 1) + r 2 + r 0, -r 0], ![-r 1, -r 0, 1 + tot (s 2) + r 1 + r 0]]

theorem triMoment_t68 (s : Fin 3 → Fin 4 → ℝ) (r : Fin 3 → ℝ) : triT s r 6 - triT s r 8 = triMoment_cr (triMoment_C s r) s := by
  triMoment_entries; simp only [triMoment_cr, triMoment_C, tot, Matrix.cons_val]; ring

/-- Cauchy-Binet: the cofactor part of `triTh` gives the minor of the bilinear form. -/
theorem triMoment_cb (g C : Fin 3 → Fin 3 → ℝ) (t : ℝ) (s : Fin 3 → Fin 4 → ℝ) :
    triMoment_cr (fun i j => (g (i + 1) (j + 1) * g (i + 2) (j + 2) - g (i + 1) (j + 2) * g (i + 2) (j + 1)) / t ^ 2 - C i j / t) s =
      triMoment_bil g t (fun i => s i 0) (fun i => s i 2) * triMoment_bil g t (fun i => s i 1) (fun i => s i 3)
        - triMoment_bil g t (fun i => s i 0) (fun i => s i 3) * triMoment_bil g t (fun i => s i 1) (fun i => s i 2) - triMoment_cr C s / t := by
  simp only [triMoment_cr, triMoment_bil, Fin.isValue, Fin.reduceAdd, div_eq_mul_inv, zero_add]
  ring

theorem tri_moment_pf : tri_moment_st := by
  intro s r hn
  have ht := (tri14_pos hn).ne'
  refine ⟨fun a => ?_, ?_, ?_⟩
  · simp only [triMoment_triR]
    fin_cases a
    · exact (triMoment_mean_bil hn.1 _ _ (by decide)).trans (triMoment_t7 s r).symm
    · exact (triMoment_mean_bil hn.1 _ _ (by decide)).trans (triMoment_t11 s r).symm
    · exact (triMoment_mean_bil hn.1 _ _ (by decide)).trans (triMoment_t10 s r).symm
    · exact (triMoment_mean_bil hn.1 _ _ (by decide)).trans (triMoment_t12 s r).symm
  · simp only [triMoment_triR, det4, Matrix.cons_val, cr]
    rw [triMoment_mean_det hn.1, ← triMoment_t7, ← triMoment_t11, ← triMoment_t10, ← triMoment_t12]
    ring
  · have e : triK s r = triMoment_cr (triTh s r) := funext fun n => triMoment_triK s r n
    rw [e, triMoment_mean_cr hn.1]
    have h := triMoment_cb (triG s r) (triMoment_C s r) (tri14 s r) s
    rw [← triMoment_t7, ← triMoment_t11, ← triMoment_t10, ← triMoment_t12, ← triMoment_t68] at h
    refine Eq.trans ?_ (h.trans ?_)
    · rfl
    · simp only [sg, triMoment_t14]
      field_simp
      ring

end Stars
