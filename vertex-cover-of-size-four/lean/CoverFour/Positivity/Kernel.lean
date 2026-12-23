import CoverFour.Statements

/-!
# The kernel is positive semidefinite

`K` is a sum of squares with nonnegative coefficients once `E3 ≥ 0` (compare Proposition 6.1); and `Z(0) > 0`.
-/

open ForestCorrelations Finset
open scoped Classical

namespace CoverFour
universe u v

namespace KernelForm

/-- The quadratic form of a kernel on two mass vectors. -/
def qf {M : Type*} (k : M → M → ℝ) (m m' : M) (s t : ℝ) : ℝ := s ^ 2 * k m m + 2 * s * t * k m m' + t ^ 2 * k m' m'

theorem qf_sum {M ι : Type*} (S : Finset ι) (k : ι → M → M → ℝ) (m m' : M) (s t : ℝ)
    (h : ∀ i ∈ S, 0 ≤ qf (k i) m m' s t) : 0 ≤ qf (fun a b => ∑ i ∈ S, k i a b) m m' s t := by
  have e : qf (fun a b => ∑ i ∈ S, k i a b) m m' s t = ∑ i ∈ S, qf (k i) m m' s t := by
    simp only [qf, mul_sum, sum_add_distrib]
  rw [e]; exact sum_nonneg h

theorem qf_mul {M : Type*} (c : ℝ) (hc : 0 ≤ c) (k : M → M → ℝ) (m m' : M) (s t : ℝ)
    (h : 0 ≤ qf k m m' s t) : 0 ≤ qf (fun a b => c * k a b) m m' s t := by
  have e : qf (fun a b => c * k a b) m m' s t = c * qf k m m' s t := by simp only [qf]; ring
  rw [e]; exact mul_nonneg hc h

theorem qf_ite {M : Type*} (p : Prop) [Decidable p] (k : M → M → ℝ) (m m' : M) (s t : ℝ)
    (h : 0 ≤ qf k m m' s t) : 0 ≤ qf (fun a b => if p then k a b else 0) m m' s t := by
  by_cases hp : p
  · simpa only [hp, ite_true] using h
  · simp [qf, hp]

theorem qf_Gy {M : Type*} (y : Fin 3 → ℝ) (hy : ∀ i, 0 ≤ y i) (a : M → Fin 3 → ℝ) (m m' : M) (s t : ℝ) :
    0 ≤ qf (fun p q => Gy y (a p) (a q)) m m' s t := by
  have e : qf (fun p q => Gy y (a p) (a q)) m m' s t =
      (∑ j, y j * (s * a m j + t * a m' j)) ^ 2 + ∑ j, y j * (s * a m j + t * a m' j) ^ 2 := by
    simp only [qf, Gy, Fin.sum_univ_three]; ring
  rw [e]
  exact add_nonneg (sq_nonneg _) (sum_nonneg fun j _ => mul_nonneg (hy j) (sq_nonneg _))

theorem co_nonneg (x : Fin 4 → ℝ) (hx : ∀ i, 0 ≤ x i) (s : Ix) : 0 ≤ co x s := by
  rcases s with i | ⟨i, j⟩
  · exact hx i
  · simp only [co]; split_ifs
    · exact mul_nonneg (hx i) (hx j)
    · exact le_rfl

section
variable {N : ℕ} (x : Fin N → Fin 4 → ℝ) (y : Fin 3 → ℝ) (hx : ∀ u i, 0 ≤ x u i) (hy : ∀ i, 0 ≤ y i)
  (m m' : Fin N → ℝ) (s t : ℝ)
include hy

theorem qf_K0 : 0 ≤ qf (K0 x y) m m' s t :=
  qf_Gy y hy (fun p => fun j => val (rest x ∅ p) (am0 y j)) m m' s t

include hx

theorem qf_K1 : 0 ≤ qf (K1 x y) m m' s t :=
  qf_sum _ (fun u a b => ∑ e, co (x u) e * Gy y (Q1 x y u e a) (Q1 x y u e b)) m m' s t fun u _ =>
    qf_sum _ (fun e a b => co (x u) e * Gy y (Q1 x y u e a) (Q1 x y u e b)) m m' s t fun e _ =>
      qf_mul _ (co_nonneg _ (hx u) e) _ m m' s t (qf_Gy y hy (fun p => Q1 x y u e p) m m' s t)

theorem qf_K2 : 0 ≤ qf (K2 x y) m m' s t := by
  refine qf_sum _ (fun u a b => ∑ v, if u < v then ∑ e, ∑ f, co (x u) e * co (x v) f *
    Gy y (Q2 x y u v e f a) (Q2 x y u v e f b) else 0) m m' s t fun u _ => ?_
  refine qf_sum _ (fun v a b => if u < v then ∑ e, ∑ f, co (x u) e * co (x v) f *
    Gy y (Q2 x y u v e f a) (Q2 x y u v e f b) else 0) m m' s t fun v _ => ?_
  refine qf_ite (u < v) (fun a b => ∑ e, ∑ f, co (x u) e * co (x v) f *
    Gy y (Q2 x y u v e f a) (Q2 x y u v e f b)) m m' s t ?_
  refine qf_sum _ (fun e a b => ∑ f, co (x u) e * co (x v) f *
    Gy y (Q2 x y u v e f a) (Q2 x y u v e f b)) m m' s t fun e _ => ?_
  refine qf_sum _ (fun f a b => co (x u) e * co (x v) f *
    Gy y (Q2 x y u v e f a) (Q2 x y u v e f b)) m m' s t fun f _ => ?_
  exact qf_mul _ (mul_nonneg (co_nonneg _ (hx u) e) (co_nonneg _ (hx v) f)) _ m m' s t
    (qf_Gy y hy (fun p => Q2 x y u v e f p) m m' s t)

theorem qf_K3 (hE : E3_nonneg_st) : 0 ≤ qf (K3 x y) m m' s t := by
  refine qf_sum _ (fun u a b => ∑ v, ∑ w, if u < v ∧ v < w then
    E3 ![x u, x v, x w] y * (ell x {u, v, w} a * ell x {u, v, w} b) else 0) m m' s t fun u _ => ?_
  refine qf_sum _ (fun v a b => ∑ w, if u < v ∧ v < w then
    E3 ![x u, x v, x w] y * (ell x {u, v, w} a * ell x {u, v, w} b) else 0) m m' s t fun v _ => ?_
  refine qf_sum _ (fun w a b => if u < v ∧ v < w then
    E3 ![x u, x v, x w] y * (ell x {u, v, w} a * ell x {u, v, w} b) else 0) m m' s t fun w _ => ?_
  refine qf_ite (u < v ∧ v < w) (fun a b => E3 ![x u, x v, x w] y * (ell x {u, v, w} a * ell x {u, v, w} b)) m m' s t ?_
  refine qf_mul _ (hE _ y (fun i j => ?_) hy) (fun a b => ell x {u, v, w} a * ell x {u, v, w} b) m m' s t ?_
  · fin_cases i
    · exact hx u j
    · exact hx v j
    · exact hx w j
  · have e : qf (fun a b => ell x {u, v, w} a * ell x {u, v, w} b) m m' s t
        = (s * ell x {u, v, w} m + t * ell x {u, v, w} m') ^ 2 := by simp only [qf]; ring
    rw [e]; exact sq_nonneg _

theorem qf_Ker (hE : E3_nonneg_st) : 0 ≤ qf (Ker x y) m m' s t := by
  have e : qf (Ker x y) m m' s t
      = qf (K0 x y) m m' s t + qf (K1 x y) m m' s t + qf (K2 x y) m m' s t + qf (K3 x y) m m' s t := by
    simp only [qf, Ker]; ring
  rw [e]
  have h0 := qf_K0 x y hy m m' s t
  have h1 := qf_K1 x y hx hy m m' s t
  have h2 := qf_K2 x y hx hy m m' s t
  have h3 := qf_K3 x y hx hy m m' s t hE
  linarith
end

/-! ## `Z(0) > 0`: the empty forest -/

theorem joinS_empty (l : Lb) : joinS l ∅ = l := by funext z; simp [joinS]

theorem att_ge (x : Fin 5 → ℝ) (hx : ∀ i, 0 ≤ x i) (F : Lb → ℝ) (hF : ∀ l, 0 ≤ F l) (l : Lb) : F l ≤ att x F l := by
  have h : ∀ S ∈ (univ : Finset (Finset (Fin 5))),
      0 ≤ if Trv l S then (∏ i ∈ S, x i) * F (joinS l S) else 0 := by
    intro S _; split_ifs
    · exact mul_nonneg (prod_nonneg fun i _ => hx i) (hF _)
    · exact le_rfl
  have := single_le_sum h (mem_univ ∅)
  simpa [joinS_empty, Trv, att] using this

theorem foldr_ge (X : List (Fin 5 → ℝ)) (hX : ∀ x ∈ X, ∀ i, 0 ≤ x i) (F : Lb → ℝ) (hF : ∀ l, 0 ≤ F l) :
    ∀ l, 0 ≤ X.foldr att F l ∧ F l ≤ X.foldr att F l := by
  induction X with
  | nil => exact fun l => ⟨hF l, le_rfl⟩
  | cons x X ih =>
    have ih' := ih fun z hz => hX z (List.mem_cons_of_mem _ hz)
    intro l
    have h1 := att_ge x (hX x List.mem_cons_self) (X.foldr att F) (fun l => (ih' l).1) l
    exact ⟨(ih' l).1.trans h1, (ih' l).2.trans h1⟩

theorem cl_nonneg (y : Fin 3 → ℝ) (hy : ∀ i, 0 ≤ y i) (k : Fin 5) (l : Lb) : 0 ≤ cl y k l :=
  sum_nonneg fun S _ => by split_ifs <;> [exact prod_nonneg fun i _ => hy i; exact le_rfl]

theorem cl_zero_id (y : Fin 3 → ℝ) (hy : ∀ i, 0 ≤ y i) : 1 ≤ cl y 0 id := by
  have h : ∀ S ∈ (univ : Finset (Finset (Fin 3))),
      0 ≤ if (∀ i ∈ S, ∀ j ∈ S, (id : Lb) (zz i) = id (zz j) → i = j) ∧ kind id S = 0 then ∏ j ∈ S, y j else 0 := by
    intro S _; split_ifs <;> [exact prod_nonneg fun i _ => hy i; exact le_rfl]
  have := single_le_sum h (mem_univ ∅)
  have k : kind (id : Lb) ∅ = 0 := by decide
  simpa [k, cl] using this

theorem Zf_pos {N : ℕ} (x : Fin N → Fin 4 → ℝ) (y : Fin 3 → ℝ) (hx : ∀ u i, 0 ≤ x u i) (hy : ∀ i, 0 ≤ y i) :
    0 < Zf (PS x y 0) := by
  have hX : ∀ z ∈ rest x ∅ (0 : Fin N → ℝ), ∀ i, 0 ≤ z i := by
    intro z hz i
    simp only [rest, List.mem_map] at hz
    obtain ⟨u, _, rfl⟩ := hz
    refine Fin.lastCases ?_ (fun j => ?_) i
    · change (0 : ℝ) ≤ Fin.snoc (α := fun _ => ℝ) (x u) ((0 : Fin N → ℝ) u) (Fin.last 4)
      rw [Fin.snoc_last]; exact le_rfl
    · simpa using hx u j
  have h := fun k => foldr_ge _ hX (cl y k) (cl_nonneg y hy k) id
  have h0 := (h 0).2.trans' (cl_zero_id y hy)
  have e : ∀ k, PS x y 0 k = (rest x ∅ (0 : Fin N → ℝ)).foldr att (cl y k) id := fun k => rfl
  simp only [Zf, e]
  linarith [(h 1).1, (h 2).1, (h 3).1, (h 4).1]

end KernelForm

theorem psd_pf : psd_st := fun hE _ x y hx hy =>
  ⟨KernelForm.Zf_pos x y hx hy, fun m m' s t => KernelForm.qf_Ker x y hx hy m m' s t hE⟩

end CoverFour
