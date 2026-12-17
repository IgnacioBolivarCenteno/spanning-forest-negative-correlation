import Mathlib
import Full.Inputs
import ForestCorrelations.Edge.Quotient
import ForestCorrelations.Statements

/-!
# Inequality (1) and the pairing inequality in class weights

Both come from results of Kortchemski et al. proved in forest-correlations: (1) from their
Lemma 4.2 (`disjoint_edge_quotient_identity`, the contraction of an edge `f` with ends `c, d`)
with the nonnegative excess of their Theorem 1.3 (`excess`) on the contracted graph, and the
pairing inequality from their Theorem 3.1 (`terminalBounds`).
-/

open Finset Function ForestCorrelations USF
open scoped Classical

namespace Full

universe u v
variable {V : Type u} {E : Type v} (G : Network V E)

theorem scale1 {D B0 R0 R1 U0 Z0 x : ℝ} (hD : 0 < D)
    (hB : B0 / D = (1 + R0 / D) * (1 + R1 / D) + U0 / D * (Z0 / D) + x) (hx : 0 ≤ x) :
    U0 * Z0 + (D + R0) * (D + R1) ≤ B0 * D := by
  have hx' : x = B0 / D - (1 + R0 / D) * (1 + R1 / D) - U0 / D * (Z0 / D) := by linarith
  have h2 : D ^ 2 * x = B0 * D - (D + R0) * (D + R1) - U0 * Z0 := by
    rw [hx']
    field_simp
  nlinarith [mul_nonneg (sq_nonneg D) hx]

/-- **Inequality (1)**: `B ≥ u z + (1 + r0)(1 + r1)`, homogenised by `D = W ∅`. -/
theorem ineq1_Wm [Fintype V] [Fintype E] (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) (f : E) {a b : V}
    (h : [a, b, G.src f, G.dst f].Nodup) :
    let W := Wm G w ![a, b, G.src f, G.dst f]
    uW W * W (insert 0 ∅) + (W ∅ + (W (insert 2 ∅) + W (insert 3 ∅))) *
      (W ∅ + (W (insert 4 ∅) + W (insert 5 ∅))) ≤ BW W * W ∅ := by
  classical
  intro W
  let q := contractVertex G f
  let _ : DecidableEq (ContractVertex G f) := Classical.decEq _
  let vQ : ContractLabel G f → ℝ := fun g => w g.val
  have hWeak := (excess (contract G f) vQ (fun g => hw g.val) (q a) (q b) (q (G.src f))
    (quotient_triple_nodup G f h)).1
  obtain ⟨_, hBeq, hErr⟩ := disjoint_edge_quotient_identity G f w hw h hWeak
  have hD : 0 < ForestCorrelations.W G w {a, b, G.src f, G.dst f} ∅ ∅ := by
    apply lt_of_lt_of_le zero_lt_one (one_le_mass G w hw ?_)
    intro x _ y _
    simp [conn_empty_iff]
  have key := scale1 hD hBeq hErr
  obtain ⟨e0, eab, -, eac, ead, ebc, ebd, -⟩ := W_four G w h
  have eB : mass G w (fun F => ¬ Conn G F (G.src f) (G.dst f)) = BW W := by
    rw [BW_Wm]; rfl
  have eU : mass G w (fun F => ¬ Conn G F (G.src f) (G.dst f) ∧
      ¬ Conn G (insert f F) a b) = uW W := by
    rw [uW_Wm]
    apply mass_congr
    intro F _
    rw [conn_insert_ends_iff]
    exact Iff.rfl
  rw [e0, eab, eac, ead, ebc, ebd, eB, eU] at key
  exact key

/-- **The pairing inequality** `W(ab|cd) D ≤ W(ab|c|d) W(cd|a|b)` (their Theorem 3.1). -/
theorem pairing_Wm [Fintype V] [Fintype E] (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) {a b c d : V}
    (h : [a, b, c, d].Nodup) :
    let W := Wm G w ![a, b, c, d]
    W (insert 0 (insert 1 ∅)) * W ∅ ≤ W (insert 0 ∅) * W (insert 1 ∅) := by
  intro W
  have hP := ((terminalBounds G w hw {a,b,c,d}).2 a (by simp) b (by simp) c (by simp) d
    (by simp) h).1
  obtain ⟨e0, eab, ecd, -, -, -, -, eabcd⟩ := W_four G w h
  unfold P at hP
  rw [e0, eab, ecd, eabcd] at hP
  linarith

end Full
