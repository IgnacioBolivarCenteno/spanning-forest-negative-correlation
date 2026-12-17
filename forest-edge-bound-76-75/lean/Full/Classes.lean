import Mathlib
import ForestCorrelations.Statements
import ForestCorrelations.Edge.Disjoint
import ForestCorrelations.Edge.Incident
import ForestCorrelations.Terminal.ThreeMasses
import USF.PWCore

/-!
# Class weights of the forest law on four terminals

For terminals `T : Fin 4 → V` and a forest `F`, `bitsF G T F ⊆ Fin 6` is the set of terminal
pairs (`ab, cd, ac, ad, bc, bd`, as in `USF.gp4`) that `F` connects, and `Wm G w T S` is the mass
of the forests with `bitsF = S`. These are the class weights `W` of the `USF` modules,
defined with the forest law `mass` of forest-correlations. A non-transitive `S` has weight `0`,
and every event that depends only on the connections between terminals is a sum of the fifteen
partition weights (`mass_bits_classes`).
-/

open Finset Function ForestCorrelations USF
open scoped Classical

namespace Full

universe u v
variable {V : Type u} {E : Type v} (G : Network V E)

/-- The terminal pairs connected by `F`. -/
noncomputable def bitsF (T : Fin 4 → V) (F : Finset E) : Finset (Fin 6) :=
  univ.filter (fun k => Conn G F (T (gp4 k).1) (T (gp4 k).2))

theorem mem_bitsF (T : Fin 4 → V) (F : Finset E) (k : Fin 6) :
    k ∈ bitsF G T F ↔ Conn G F (T (gp4 k).1) (T (gp4 k).2) := by
  simp [bitsF]

/-- Class weight: the mass of the forests connecting exactly the terminal pairs `S`. -/
noncomputable def Wm [Fintype E] (w : E → ℝ) (T : Fin 4 → V) (S : Finset (Fin 6)) : ℝ :=
  mass G w (fun F => bitsF G T F = S)

theorem conn_comm' {F : Finset E} {x y : V} : Conn G F x y ↔ Conn G F y x :=
  ⟨conn_symm G, conn_symm G⟩

theorem mkR_bitsF (T : Fin 4 → V) (F : Finset E) (i j : Fin 4) :
    mkR (bitsF G T F) i j = true ↔ Conn G F (T i) (T j) := by
  simp only [mkR, Bool.or_eq_true, decide_eq_true_eq, mem_bitsF]
  fin_cases i <;> fin_cases j <;>
    simp [Fin.exists_fin_succ, gp4, conn_refl, conn_comm' G (x := T 1) (y := T 0),
      conn_comm' G (x := T 2) (y := T 0), conn_comm' G (x := T 3) (y := T 0),
      conn_comm' G (x := T 2) (y := T 1), conn_comm' G (x := T 3) (y := T 1),
      conn_comm' G (x := T 3) (y := T 2)]

theorem transB_bitsF (T : Fin 4 → V) (F : Finset E) : transB (mkR (bitsF G T F)) = true := by
  simp only [transB, decide_eq_true_eq]
  intro i j k h1 h2
  rw [mkR_bitsF] at h1 h2 ⊢
  exact conn_trans G h1 h2

theorem mass_false [Fintype E] (w : E → ℝ) : mass G w (fun _ => False) = 0 := by
  simp [mass]

theorem Wm_zero [Fintype E] (w : E → ℝ) (T : Fin 4 → V) (S : Finset (Fin 6))
    (h : transB (mkR S) = false) : Wm G w T S = 0 := by
  rw [Wm, ← mass_false G w]
  apply mass_congr
  intro F _
  simp only [iff_false]
  intro hF
  have := transB_bitsF G T F
  rw [hF, h] at this
  exact absurd this (by simp)

theorem Wm_nonneg [Fintype E] (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) (T : Fin 4 → V)
    (S : Finset (Fin 6)) : 0 ≤ Wm G w T S :=
  mass_nonneg G w hw _

/-- The empty forest separates distinct terminals, so the all-separated weight is at least `1`. -/
theorem one_le_Wm_empty [Fintype E] (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) (T : Fin 4 → V)
    (hT : Injective T) : 1 ≤ Wm G w T ∅ := by
  apply one_le_mass G w hw
  ext k
  simp only [mem_bitsF, conn_empty_iff, Finset.notMem_empty, iff_false]
  intro h
  have := hT h
  fin_cases k <;> simp [gp4] at this

/-- Splitting a mass by the class of the forest. -/
theorem mass_split_bits [Fintype E] (w : E → ℝ) (T : Fin 4 → V) (P : Finset E → Prop) :
    mass G w P = ∑ S : Finset (Fin 6), mass G w (fun F => P F ∧ bitsF G T F = S) := by
  unfold mass
  rw [← Finset.sum_fiberwise (s := (univ : Finset E).powerset.filter (fun F => IsForest G F ∧ P F))
    (g := bitsF G T)]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Finset.filter_filter]
  congr 1
  ext F
  simp [and_assoc]

/-- A mass of an event that depends only on the class. -/
theorem mass_of_bits [Fintype E] (w : E → ℝ) (T : Fin 4 → V) (Q : Finset (Fin 6) → Prop) :
    mass G w (fun F => Q (bitsF G T F)) =
      ∑ S : Finset (Fin 6), if Q S then Wm G w T S else 0 := by
  rw [mass_split_bits G w T]
  refine Finset.sum_congr rfl fun S _ => ?_
  by_cases hQ : Q S
  · rw [if_pos hQ, Wm]
    apply mass_congr
    intro F _
    constructor
    · exact fun h => h.2
    · intro h; exact ⟨h ▸ hQ, h⟩
  · rw [if_neg hQ, ← mass_false G w]
    apply mass_congr
    intro F _
    simp only [iff_false, not_and]
    intro h1 h2
    exact hQ (h2 ▸ h1)

theorem sum_finset6R (f : Finset (Fin 6) → ℝ) :
    ∑ S : Finset (Fin 6), f S =
      ∑ S ∈ (insert 0 (insert 1 (insert 2 (insert 3 (insert 4 (insert 5 ∅))))) :
        Finset (Fin 6)).powerset, f S := by
  rw [← Finset.powerset_univ]
  rfl

theorem nm0 : (0 : Fin 6) ∉ (insert 1 (insert 2 (insert 3 (insert 4 (insert 5 ∅)))) :
    Finset (Fin 6)) := by decide
theorem nm1 : (1 : Fin 6) ∉ (insert 2 (insert 3 (insert 4 (insert 5 ∅))) : Finset (Fin 6)) := by
  decide
theorem nm2 : (2 : Fin 6) ∉ (insert 3 (insert 4 (insert 5 ∅)) : Finset (Fin 6)) := by decide
theorem nm3 : (3 : Fin 6) ∉ (insert 4 (insert 5 ∅) : Finset (Fin 6)) := by decide
theorem nm4 : (4 : Fin 6) ∉ (insert 5 ∅ : Finset (Fin 6)) := by decide
theorem nm5 : (5 : Fin 6) ∉ (∅ : Finset (Fin 6)) := by decide

set_option maxRecDepth 50000 in
/-- A sum over all `S ⊆ Fin 6` of a function vanishing off the fifteen transitive classes. -/
theorem sum_trans (g : Finset (Fin 6) → ℝ) (hz : ∀ S, transB (mkR S) = false → g S = 0) :
    ∑ S : Finset (Fin 6), g S =
      g (insert 0 (insert 1 (insert 2 (insert 3 (insert 4 (insert 5 ∅)))))) +
      g (insert 0 (insert 2 (insert 4 ∅))) +
      g (insert 0 (insert 3 (insert 5 ∅))) +
      g (insert 1 (insert 2 (insert 3 ∅))) +
      g (insert 1 (insert 4 (insert 5 ∅))) +
      g (insert 0 (insert 1 ∅)) +
      g (insert 2 (insert 5 ∅)) +
      g (insert 3 (insert 4 ∅)) +
      g (insert 0 ∅) +
      g (insert 2 ∅) +
      g (insert 3 ∅) +
      g (insert 4 ∅) +
      g (insert 5 ∅) +
      g (insert 1 ∅) +
      g (∅) := by
  rw [sum_finset6R]
  simp only [Finset.sum_powerset_insert nm0, Finset.sum_powerset_insert nm1,
    Finset.sum_powerset_insert nm2, Finset.sum_powerset_insert nm3, Finset.sum_powerset_insert nm4,
    Finset.sum_powerset_insert nm5, Finset.powerset_empty, Finset.sum_singleton]
  rw [hz (insert 0 (insert 2 ∅)) (by decide),
    hz (insert 0 (insert 3 ∅)) (by decide),
    hz (insert 0 (insert 4 ∅)) (by decide),
    hz (insert 0 (insert 5 ∅)) (by decide),
    hz (insert 1 (insert 2 ∅)) (by decide),
    hz (insert 1 (insert 3 ∅)) (by decide),
    hz (insert 1 (insert 4 ∅)) (by decide),
    hz (insert 1 (insert 5 ∅)) (by decide),
    hz (insert 2 (insert 3 ∅)) (by decide),
    hz (insert 2 (insert 4 ∅)) (by decide),
    hz (insert 3 (insert 5 ∅)) (by decide),
    hz (insert 4 (insert 5 ∅)) (by decide),
    hz (insert 0 (insert 1 (insert 2 ∅))) (by decide),
    hz (insert 0 (insert 1 (insert 3 ∅))) (by decide),
    hz (insert 0 (insert 1 (insert 4 ∅))) (by decide),
    hz (insert 0 (insert 1 (insert 5 ∅))) (by decide),
    hz (insert 0 (insert 2 (insert 3 ∅))) (by decide),
    hz (insert 0 (insert 2 (insert 5 ∅))) (by decide),
    hz (insert 0 (insert 3 (insert 4 ∅))) (by decide),
    hz (insert 0 (insert 4 (insert 5 ∅))) (by decide),
    hz (insert 1 (insert 2 (insert 4 ∅))) (by decide),
    hz (insert 1 (insert 2 (insert 5 ∅))) (by decide),
    hz (insert 1 (insert 3 (insert 4 ∅))) (by decide),
    hz (insert 1 (insert 3 (insert 5 ∅))) (by decide),
    hz (insert 2 (insert 3 (insert 4 ∅))) (by decide),
    hz (insert 2 (insert 3 (insert 5 ∅))) (by decide),
    hz (insert 2 (insert 4 (insert 5 ∅))) (by decide),
    hz (insert 3 (insert 4 (insert 5 ∅))) (by decide),
    hz (insert 0 (insert 1 (insert 2 (insert 3 ∅)))) (by decide),
    hz (insert 0 (insert 1 (insert 2 (insert 4 ∅)))) (by decide),
    hz (insert 0 (insert 1 (insert 2 (insert 5 ∅)))) (by decide),
    hz (insert 0 (insert 1 (insert 3 (insert 4 ∅)))) (by decide),
    hz (insert 0 (insert 1 (insert 3 (insert 5 ∅)))) (by decide),
    hz (insert 0 (insert 1 (insert 4 (insert 5 ∅)))) (by decide),
    hz (insert 0 (insert 2 (insert 3 (insert 4 ∅)))) (by decide),
    hz (insert 0 (insert 2 (insert 3 (insert 5 ∅)))) (by decide),
    hz (insert 0 (insert 2 (insert 4 (insert 5 ∅)))) (by decide),
    hz (insert 0 (insert 3 (insert 4 (insert 5 ∅)))) (by decide),
    hz (insert 1 (insert 2 (insert 3 (insert 4 ∅)))) (by decide),
    hz (insert 1 (insert 2 (insert 3 (insert 5 ∅)))) (by decide),
    hz (insert 1 (insert 2 (insert 4 (insert 5 ∅)))) (by decide),
    hz (insert 1 (insert 3 (insert 4 (insert 5 ∅)))) (by decide),
    hz (insert 2 (insert 3 (insert 4 (insert 5 ∅)))) (by decide),
    hz (insert 0 (insert 1 (insert 2 (insert 3 (insert 4 ∅))))) (by decide),
    hz (insert 0 (insert 1 (insert 2 (insert 3 (insert 5 ∅))))) (by decide),
    hz (insert 0 (insert 1 (insert 2 (insert 4 (insert 5 ∅))))) (by decide),
    hz (insert 0 (insert 1 (insert 3 (insert 4 (insert 5 ∅))))) (by decide),
    hz (insert 0 (insert 2 (insert 3 (insert 4 (insert 5 ∅))))) (by decide),
    hz (insert 1 (insert 2 (insert 3 (insert 4 (insert 5 ∅))))) (by decide)]
  ring

/-- Every event depending only on the class is a sum over the fifteen partitions. -/
theorem mass_bits_classes [Fintype E] (w : E → ℝ) (T : Fin 4 → V) (Q : Finset (Fin 6) → Prop) :
    mass G w (fun F => Q (bitsF G T F)) =
      (if Q (insert 0 (insert 1 (insert 2 (insert 3 (insert 4 (insert 5 ∅)))))) then Wm G w T (insert 0 (insert 1 (insert 2 (insert 3 (insert 4 (insert 5 ∅)))))) else 0) +
      (if Q (insert 0 (insert 2 (insert 4 ∅))) then Wm G w T (insert 0 (insert 2 (insert 4 ∅))) else 0) +
      (if Q (insert 0 (insert 3 (insert 5 ∅))) then Wm G w T (insert 0 (insert 3 (insert 5 ∅))) else 0) +
      (if Q (insert 1 (insert 2 (insert 3 ∅))) then Wm G w T (insert 1 (insert 2 (insert 3 ∅))) else 0) +
      (if Q (insert 1 (insert 4 (insert 5 ∅))) then Wm G w T (insert 1 (insert 4 (insert 5 ∅))) else 0) +
      (if Q (insert 0 (insert 1 ∅)) then Wm G w T (insert 0 (insert 1 ∅)) else 0) +
      (if Q (insert 2 (insert 5 ∅)) then Wm G w T (insert 2 (insert 5 ∅)) else 0) +
      (if Q (insert 3 (insert 4 ∅)) then Wm G w T (insert 3 (insert 4 ∅)) else 0) +
      (if Q (insert 0 ∅) then Wm G w T (insert 0 ∅) else 0) +
      (if Q (insert 2 ∅) then Wm G w T (insert 2 ∅) else 0) +
      (if Q (insert 3 ∅) then Wm G w T (insert 3 ∅) else 0) +
      (if Q (insert 4 ∅) then Wm G w T (insert 4 ∅) else 0) +
      (if Q (insert 5 ∅) then Wm G w T (insert 5 ∅) else 0) +
      (if Q (insert 1 ∅) then Wm G w T (insert 1 ∅) else 0) +
      (if Q (∅) then Wm G w T (∅) else 0) := by
  rw [mass_of_bits G w T Q]
  exact sum_trans _ fun S hS => by rw [Wm_zero G w T S hS]; simp

end Full
