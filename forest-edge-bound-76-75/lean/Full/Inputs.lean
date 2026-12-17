import Mathlib
import Full.Classes
import USF.ShiftIneq4

/-!
# The scalar inputs in class weights

For four distinct terminals `a, b, c, d` and `W = Wm G w ![a, b, c, d]`:
* `nW W`, `AW W`, `BW W`, `uW W` are the masses of all forests, of those separating `a, b`, of
  those separating `c, d`, and of those to which both `ab` and `cd` can be added (`nW_Wm` ...);
* their `W G w {a,b,c,d} A B` are our class weights (`W_four`);
* inequality (1) (`ineq1_Wm`) follows from Lemma 4.2 of Kortchemski et al.
  (`disjoint_edge_quotient_identity`) and their Theorem 1.3 (`excess`) on the contraction of an
  edge `f` with ends `c, d`;
* the pairing inequality (`pairing_Wm`) is their Theorem 3.1 (`terminalBounds`).
-/

open Finset Function ForestCorrelations USF
open scoped Classical

namespace Full

universe u v
variable {V : Type u} {E : Type v} (G : Network V E)

theorem bitsF_eq_iff (T : Fin 4 → V) (F : Finset E) (S : Finset (Fin 6)) :
    bitsF G T F = S ↔
      ((Conn G F (T 0) (T 1) ↔ 0 ∈ S) ∧ (Conn G F (T 2) (T 3) ↔ 1 ∈ S) ∧
       (Conn G F (T 0) (T 2) ↔ 2 ∈ S) ∧ (Conn G F (T 0) (T 3) ↔ 3 ∈ S) ∧
       (Conn G F (T 1) (T 2) ↔ 4 ∈ S) ∧ (Conn G F (T 1) (T 3) ↔ 5 ∈ S)) := by
  constructor
  · rintro rfl
    simp [mem_bitsF, gp4]
  · rintro ⟨h0, h1, h2, h3, h4, h5⟩
    ext k
    rw [mem_bitsF]
    fin_cases k
    · simpa [gp4] using h0
    · simpa [gp4] using h1
    · simpa [gp4] using h2
    · simpa [gp4] using h3
    · simpa [gp4] using h4
    · simpa [gp4] using h5

/-- Agreement of a relation with an equivalence on four points reduces to the six pairs
(after `eqv_agree_four` of forest-correlations, `Edge/Quotient.lean`, where it is private; here
`Q` need only be reflexive and symmetric). -/
theorem agree_four {R Q : V → V → Prop} (hR : Equivalence R) (hQr : ∀ x, Q x x)
    (hQs : ∀ x y, Q x y → Q y x) (a b c d : V) :
    (∀ i ∈ ({a,b,c,d} : Finset V), ∀ j ∈ ({a,b,c,d} : Finset V), R i j ↔ Q i j) ↔
      ((R a b ↔ Q a b) ∧ (R a c ↔ Q a c) ∧ (R a d ↔ Q a d) ∧
        (R b c ↔ Q b c) ∧ (R b d ↔ Q b d) ∧ (R c d ↔ Q c d)) := by
  constructor
  · intro h
    exact ⟨h a (by simp) b (by simp), h a (by simp) c (by simp), h a (by simp) d (by simp),
      h b (by simp) c (by simp), h b (by simp) d (by simp), h c (by simp) d (by simp)⟩
  · rintro ⟨hab, hac, had, hbc, hbd, hcd⟩ i hi j hj
    have symR (x y : V) : R x y ↔ R y x := ⟨hR.symm, hR.symm⟩
    have symQ (x y : V) : Q x y ↔ Q y x := ⟨hQs x y, hQs y x⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
    rcases hi with rfl | rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl | rfl
    all_goals first
      | exact iff_of_true (hR.refl _) (hQr _)
      | assumption
      | exact (symR _ _).trans (Iff.trans (by assumption) (symQ _ _))

theorem W_eq_six [Fintype E] (w : E → ℝ) (a b c d : V) (A B : Finset V) :
    W G w {a,b,c,d} A B = mass G w (fun F =>
      let Q := fun x y : V => x = y ∨ (x ∈ A ∧ y ∈ A) ∨ (x ∈ B ∧ y ∈ B)
      (Conn G F a b ↔ Q a b) ∧ (Conn G F a c ↔ Q a c) ∧ (Conn G F a d ↔ Q a d) ∧
        (Conn G F b c ↔ Q b c) ∧ (Conn G F b d ↔ Q b d) ∧ (Conn G F c d ↔ Q c d)) := by
  unfold W
  apply mass_congr
  intro F _
  exact agree_four (conn_equivalence G F) (fun _ => Or.inl rfl)
    (fun x y h => by rcases h with rfl | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> tauto) a b c d

/-- Their exact partition masses on `{a, b, c, d}` are our class weights. -/
theorem W_four [Fintype E] (w : E → ℝ) {a b c d : V} (h : [a,b,c,d].Nodup) :
    let T : Fin 4 → V := ![a, b, c, d]
    W G w {a,b,c,d} ∅ ∅ = Wm G w T ∅ ∧
    W G w {a,b,c,d} {a,b} ∅ = Wm G w T (insert 0 ∅) ∧
    W G w {a,b,c,d} {c,d} ∅ = Wm G w T (insert 1 ∅) ∧
    W G w {a,b,c,d} {a,c} ∅ = Wm G w T (insert 2 ∅) ∧
    W G w {a,b,c,d} {a,d} ∅ = Wm G w T (insert 3 ∅) ∧
    W G w {a,b,c,d} {b,c} ∅ = Wm G w T (insert 4 ∅) ∧
    W G w {a,b,c,d} {b,d} ∅ = Wm G w T (insert 5 ∅) ∧
    W G w {a,b,c,d} {a,b} {c,d} = Wm G w T (insert 0 (insert 1 ∅)) := by
  obtain ⟨hab, hac, had, hbc, hbd, hcd⟩ : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
    simpa [and_assoc] using h
  intro T
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · rw [W_eq_six, Wm]
    apply mass_congr
    intro F _
    rw [bitsF_eq_iff]
    simp [T, hab, hac, had, hbc, hbd, hcd, Ne.symm hab, Ne.symm hac, Ne.symm had,
      Ne.symm hbc, Ne.symm hbd, Ne.symm hcd] <;> tauto

theorem nW_Wm [Fintype E] (w : E → ℝ) (T : Fin 4 → V) :
    nW (Wm G w T) = mass G w (fun _ => True) := by
  have h := mass_bits_classes G w T (fun _ => True)
  simp only [if_true] at h
  rw [h, nW]

theorem AW_Wm [Fintype E] (w : E → ℝ) (T : Fin 4 → V) :
    AW (Wm G w T) = mass G w (fun F => ¬ Conn G F (T 0) (T 1)) := by
  have h := mass_bits_classes G w T (fun S => 0 ∉ S)
  have e : mass G w (fun F => ¬ Conn G F (T 0) (T 1)) =
      mass G w (fun F => (fun S : Finset (Fin 6) => 0 ∉ S) (bitsF G T F)) :=
    mass_congr G w _ _ fun F _ => by simp [mem_bitsF, gp4]
  rw [e, h, AW]
  simp

theorem BW_Wm [Fintype E] (w : E → ℝ) (T : Fin 4 → V) :
    BW (Wm G w T) = mass G w (fun F => ¬ Conn G F (T 2) (T 3)) := by
  have h := mass_bits_classes G w T (fun S => 1 ∉ S)
  have e : mass G w (fun F => ¬ Conn G F (T 2) (T 3)) =
      mass G w (fun F => (fun S : Finset (Fin 6) => 1 ∉ S) (bitsF G T F)) :=
    mass_congr G w _ _ fun F _ => by simp [mem_bitsF, gp4]
  rw [e, h, BW]
  simp

theorem uW_Wm [Fintype E] (w : E → ℝ) (T : Fin 4 → V) :
    uW (Wm G w T) = mass G w (fun F => ¬ Conn G F (T 2) (T 3) ∧
      ¬ (Conn G F (T 0) (T 1) ∨ (Conn G F (T 0) (T 2) ∧ Conn G F (T 1) (T 3)) ∨
        (Conn G F (T 0) (T 3) ∧ Conn G F (T 1) (T 2)))) := by
  have h := mass_bits_classes G w T
    (fun S => 1 ∉ S ∧ ¬ (0 ∈ S ∨ (2 ∈ S ∧ 5 ∈ S) ∨ (3 ∈ S ∧ 4 ∈ S)))
  have e : mass G w (fun F => ¬ Conn G F (T 2) (T 3) ∧
      ¬ (Conn G F (T 0) (T 1) ∨ (Conn G F (T 0) (T 2) ∧ Conn G F (T 1) (T 3)) ∨
        (Conn G F (T 0) (T 3) ∧ Conn G F (T 1) (T 2)))) =
      mass G w (fun F => (fun S : Finset (Fin 6) =>
        1 ∉ S ∧ ¬ (0 ∈ S ∨ (2 ∈ S ∧ 5 ∈ S) ∨ (3 ∈ S ∧ 4 ∈ S))) (bitsF G T F)) :=
    mass_congr G w _ _ fun F _ => by simp [mem_bitsF, gp4]
  rw [e, h, uW]
  simp
  ring

end Full
