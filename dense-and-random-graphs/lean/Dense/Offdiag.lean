import ForestCorrelations.Edge.Incident
import ForestCorrelations.Forest.Positive
import ForestCorrelations.Terminal.GraphSpoke
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# The forest polynomial at a diagonal matrix with one off-diagonal pair of entries

For a forest `F` whose components separate `a` and `b`, the entries `u` at `(a, b)` and `(b, a)` lower the determinant by a multiple of `u ^ 2`;
if `F` joins `a` and `b`, they raise it by a multiple of `2 u`. Neither multiple depends on the loads at `a` and `b`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

open Finset Matrix ForestCorrelations
open scoped Classical

namespace Dense
universe u v

section det
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The matrix with entries 1 at `(a, b)` and at `(b, a)`; the entry is 2 if `a = b`. -/
def offd (a b : n) : Matrix n n ℝ := fun i j => (if i = a ∧ j = b then 1 else 0) + if i = b ∧ j = a then 1 else 0

theorem det_offd_same (q : n → ℝ) (a : n) (u : ℝ) :
    (diagonal q + u • offd a a).det = ∏ i, q i + 2 * u * ∏ i ∈ univ.erase a, q i := by
  have h : diagonal q + u • offd a a = diagonal (Function.update q a (q a + 2 * u)) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      by_cases hi : i = a
      · subst hi; simp [offd]; ring
      · simp [offd, hi]
    · have : ¬ (i = a ∧ j = a) := fun h => hij (h.1.trans h.2.symm)
      simp [offd, this, diagonal, hij]
  rw [h, det_diagonal, ← Finset.mul_prod_erase univ _ (mem_univ a), ← Finset.mul_prod_erase univ q (mem_univ a), Function.update_self,
    Finset.prod_congr rfl fun i hi => Function.update_of_ne (Finset.ne_of_mem_erase hi) _ q]
  ring

theorem det_offd_ne (q : n → ℝ) (hq : ∀ i, 0 < q i) {a b : n} (hab : a ≠ b) (u : ℝ) :
    (diagonal q + u • offd a b).det = ∏ i, q i - u ^ 2 * ∏ i ∈ (univ.erase a).erase b, q i := by
  let U : Matrix n (Fin 2) ℝ := fun i k => if k = 0 then (if i = a then u / q a else 0) else if i = b then u / q b else 0
  let W : Matrix (Fin 2) n ℝ := fun k j => if k = 0 then (if j = b then 1 else 0) else if j = a then 1 else 0
  have h : diagonal q + u • offd a b = diagonal q * (1 + U * W) := by
    ext i j
    rw [diagonal_mul]
    have ha := (hq a).ne'; have hb := (hq b).ne'
    have e : (U * W) i j = (if i = a then u / q a else 0) * (if j = b then 1 else 0) + (if i = b then u / q b else 0) * if j = a then 1 else 0 := by
      rw [Matrix.mul_apply, Fin.sum_univ_two]; simp [U, W]
    rw [Matrix.add_apply, Matrix.add_apply, e, Matrix.smul_apply, smul_eq_mul]
    have h1 : diagonal q i j = q i * (1 : Matrix n n ℝ) i j := by
      by_cases hij : i = j
      · subst hij; simp
      · simp [diagonal, hij]
    rw [h1, mul_add]
    congr 1
    unfold offd
    by_cases i1 : i = a
    · subst i1; by_cases j1 : j = b
      · subst j1; simp [hab, hab.symm]; field_simp
      · simp [hab, j1]
    · by_cases i2 : i = b
      · subst i2; by_cases j1 : j = a
        · subst j1; simp [i1]; field_simp
        · simp [i1, j1]
      · simp [i1, i2]
  have h2 : (1 + U * W).det = 1 - u ^ 2 / (q a * q b) := by
    have e : W * U = !![0, u / q b; u / q a, 0] := by
      ext k l
      rw [Matrix.mul_apply]
      fin_cases k <;> fin_cases l <;> simp [U, W, hab, hab.symm]
    rw [det_one_add_mul_comm, e, det_fin_two]
    simp
    have ha := (hq a).ne'; have hb := (hq b).ne'
    field_simp
  rw [h, det_mul, det_diagonal, h2, ← Finset.mul_prod_erase univ q (mem_univ a),
    ← Finset.mul_prod_erase (univ.erase a) q (Finset.mem_erase.2 ⟨hab.symm, mem_univ b⟩)]
  have ha := (hq a).ne'; have hb := (hq b).ne'
  field_simp

end det

section
variable {V : Type u} {E : Type v} [Fintype V] [DecidableEq V] (G : Network V E)

theorem compression_offd (F : Finset E) (a b : V) :
    componentCompression G F (offd a b) = offd (componentOf G F a) (componentOf G F b) := by
  ext C D
  have e : ∀ x y : V, ∑ j, (∑ i, (if componentOf G F i = C then 1 else 0) * (if i = x ∧ j = y then (1 : ℝ) else 0)) * (if componentOf G F j = D then 1 else 0) =
      if C = componentOf G F x ∧ D = componentOf G F y then 1 else 0 := by
    intro x y
    rw [Finset.sum_eq_single y, Finset.sum_eq_single x]
    · by_cases h1 : componentOf G F x = C <;> by_cases h2 : componentOf G F y = D
      · simp [h1, h2]
      · simp [h1, h2, Ne.symm h2]
      · simp [h1, h2, Ne.symm h1]
      · simp [h1, h2, Ne.symm h1]
    · intro i _ hi; simp [hi]
    · simp
    · intro j _ hj
      rw [Finset.sum_eq_zero, zero_mul]
      intro i _; simp [hj]
    · simp
  simp only [componentCompression, Matrix.mul_apply, Matrix.transpose_apply, componentIndicator, Matrix.of_apply, offd, mul_add, Finset.sum_add_distrib, add_mul]
  rw [e a b, e b a]

/-- The product of the loaded factors of the components without `a` and `b`. -/
noncomputable def prod2 (F : Finset E) (m : V → ℝ) (a b : V) : ℝ :=
  ∏ C ∈ ((univ : Finset (Component G F)).erase (componentOf G F a)).erase (componentOf G F b), (1 + componentLoad G F m C)

/-- The sum over the forests that separate `a` and `b`. -/
noncomputable def Rsep (L : Finset E) (w : E → ℝ) (m : V → ℝ) (a b : V) : ℝ :=
  ∑ F ∈ L.powerset.filter (IsForest G), if Conn G F a b then 0 else (∏ e ∈ F, w e) * prod2 G F m a b

theorem load_nonneg (F : Finset E) {m : V → ℝ} (hm : ∀ i, 0 ≤ m i) (C : Component G F) : 0 ≤ componentLoad G F m C :=
  Finset.sum_nonneg fun i _ => by split_ifs; exacts [hm i, le_rfl]

theorem forestPolynomial_offd (L : Finset E) (w : E → ℝ) {m : V → ℝ} (hm : ∀ i, 0 ≤ m i) (a b : V) (u : ℝ) :
    forestPolynomial G L w (diagonal m + u • offd a b) =
      forestPolynomial G L w (diagonal m) + 2 * u * S G L w m a b - u ^ 2 * Rsep G L w m a b := by
  rw [forestPolynomial_diagonal, forestPolynomial_eq_components, S, Rsep, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro F _
  have h1 : (1 : Matrix (Component G F) (Component G F) ℝ) + componentCompression G F (diagonal m + u • offd a b) =
      diagonal (fun C => 1 + componentLoad G F m C) + u • offd (componentOf G F a) (componentOf G F b) := by
    have h2 : componentCompression G F (diagonal m + u • offd a b) =
        componentCompression G F (diagonal m) + u • componentCompression G F (offd a b) := by
      simp only [componentCompression, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
    rw [h2, componentCompression_diagonal, compression_offd, ← add_assoc]
    congr 1
    ext C D
    by_cases h : C = D <;> simp [diagonal, h]
  rw [h1]
  by_cases hc : Conn G F a b
  · rw [if_pos hc, if_pos hc, (componentOf_eq_iff G F).2 hc |>.symm, det_offd_same]
    unfold componentProductWithout
    ring
  · rw [if_neg hc, if_neg hc, det_offd_ne _ (fun C => by linarith [load_nonneg G F hm C]) (fun h => hc ((componentOf_eq_iff G F).1 h))]
    unfold prod2
    ring

/-- The load of a component without `a` and `b` does not depend on the loads at `a` and `b`. -/
theorem load_congr (F : Finset E) {m m' : V → ℝ} {a b : V} (h : ∀ i, i ≠ a → i ≠ b → m i = m' i) {C : Component G F}
    (ha : C ≠ componentOf G F a) (hb : C ≠ componentOf G F b) : componentLoad G F m C = componentLoad G F m' C := by
  apply Finset.sum_congr rfl
  intro i _
  split_ifs with hi
  · exact h i (fun h => ha (by rw [← hi, h])) (fun h => hb (by rw [← hi, h]))
  · rfl

theorem S_congr (L : Finset E) (w : E → ℝ) {m m' : V → ℝ} {a b : V} (h : ∀ i, i ≠ a → i ≠ b → m i = m' i) :
    S G L w m a b = S G L w m' a b := by
  apply Finset.sum_congr rfl
  intro F _
  split_ifs with hc
  · congr 1
    apply Finset.prod_congr rfl
    intro C hC
    have h1 := Finset.ne_of_mem_erase hC
    rw [load_congr G F h h1 (by rwa [← (componentOf_eq_iff G F).2 hc])]
  · rfl

theorem Rsep_congr (L : Finset E) (w : E → ℝ) {m m' : V → ℝ} {a b : V} (h : ∀ i, i ≠ a → i ≠ b → m i = m' i) :
    Rsep G L w m a b = Rsep G L w m' a b := by
  apply Finset.sum_congr rfl
  intro F _
  split_ifs with hc
  · rfl
  · congr 1
    apply Finset.prod_congr rfl
    intro C hC
    rw [load_congr G F h (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hC)) (Finset.ne_of_mem_erase hC)]

theorem Rsep_nonneg (L : Finset E) {w : E → ℝ} (hw : ∀ e, 0 ≤ w e) {m : V → ℝ} (hm : ∀ i, 0 ≤ m i) (a b : V) : 0 ≤ Rsep G L w m a b := by
  apply Finset.sum_nonneg
  intro F _
  split_ifs
  · exact le_rfl
  · exact mul_nonneg (Finset.prod_nonneg fun e _ => hw e) (Finset.prod_nonneg fun C _ => by linarith [load_nonneg G F hm C])

/-- A path with positive weights from `a` to `b` makes the connected sum positive. -/
theorem S_pos (L : Finset E) {w : E → ℝ} (hw : ∀ e, 0 ≤ w e) {m : V → ℝ} (hm : ∀ i, 0 ≤ m i) {a b : V}
    (h : ∃ P ⊆ L, (∀ e ∈ P, 0 < w e) ∧ Conn G P a b) : 0 < S G L w m a b := by
  obtain ⟨P, hPL, hP, hc⟩ := h
  obtain ⟨F, hFP, hF, hconn⟩ := exists_spanning_forest G P
  have nn : ∀ K ∈ L.powerset.filter (IsForest G), 0 ≤ if Conn G K a b then (∏ e ∈ K, w e) * componentProductWithout G K m a else 0 := by
    intro K _
    split_ifs
    · exact mul_nonneg (Finset.prod_nonneg fun e _ => hw e) (Finset.prod_nonneg fun C _ => by linarith [load_nonneg G K hm C])
    · exact le_rfl
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum nn (Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (hFP.trans hPL), hF⟩))
  rw [if_pos ((hconn a b).2 hc)]
  exact mul_pos (Finset.prod_pos fun e he => hP e (hFP he)) (Finset.prod_pos fun C _ => by linarith [load_nonneg G F hm C])

end
end Dense
