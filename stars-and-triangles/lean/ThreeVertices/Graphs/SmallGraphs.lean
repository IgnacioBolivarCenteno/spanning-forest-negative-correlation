import ThreeVertices.CubeStatements
import ThreeVertices.Graphs.Run

/-! # The tables `PT`: symmetry, signs, continuity -/

open KGW KGW.PS Finset

namespace Three
namespace SmallGraphAux

/-! ## Symmetric weights on `Fin 7` -/

/-- The fifteen edges of `PTedges`. -/
def sl : List (Fin 7 × Fin 7) :=
  [(4, 5), (4, 6), (5, 6), (3, 4), (3, 5), (3, 6), (2, 4), (2, 5), (2, 6), (1, 4), (1, 5), (1, 6), (0, 4), (0, 5), (0, 6)]

/-- The weights as a symmetric function of the two ends. -/
def gs (s : Fin 3 → Fin 4 → ℝ) (r : Fin 3 → ℝ) : Fin 7 → Fin 7 → ℝ :=
  ![![0, 0, 0, 0, s 0 0, s 1 0, s 2 0], ![0, 0, 0, 0, s 0 1, s 1 1, s 2 1], ![0, 0, 0, 0, s 0 2, s 1 2, s 2 2],
    ![0, 0, 0, 0, s 0 3, s 1 3, s 2 3], ![s 0 0, s 0 1, s 0 2, s 0 3, 0, r 2, r 1],
    ![s 1 0, s 1 1, s 1 2, s 1 3, r 2, 0, r 0], ![s 2 0, s 2 1, s 2 2, s 2 3, r 1, r 0, 0]]

theorem PTedges_eq (s : Fin 3 → Fin 4 → ℝ) (r : Fin 3 → ℝ) :
    PTedges s r = sl.map fun p => (p.1, p.2, gs s r p.1 p.2) := rfl

theorem gs_symm (s : Fin 3 → Fin 4 → ℝ) (r : Fin 3 → ℝ) (x y : Fin 7) : gs s r x y = gs s r y x := by
  fin_cases x <;> fin_cases y <;> rfl

/-- Smaller end first. -/
def nm (p : Fin 7 × Fin 7) : Fin 7 × Fin 7 := if p.2 < p.1 then (p.2, p.1) else p

theorem run_slots (f : Fin 7 → Fin 7 → ℝ) (hf : ∀ x y, f x y = f y x) (φ : Fin 7 → Fin 7)
    (hφ : ∀ x y, x = y ↔ φ x = φ y) (h : ((sl.map fun p => (φ p.1, φ p.2)).map nm).Perm sl) (t : Fin 4 → Fin 7) :
    run t (sl.map fun p => (p.1, p.2, f (φ p.1) (φ p.2))) (id : Fin 7 → Fin 7) =
      run (φ ∘ t) (sl.map fun p => (p.1, p.2, f p.1 p.2)) (id : Fin 7 → Fin 7) := by
  rw [run_map (D := Set.univ) (φ := φ) (fun _ => trivial) _ (fun _ _ => ⟨trivial, trivial⟩) id id
    (fun x _ y _ => hφ x y), run_flips _ (fun x y => decide (y < x)),
    ← run_perm (φ ∘ t) (h.map fun p => (p.1, p.2, f p.1 p.2))]
  congr 1
  simp only [List.map_map]
  apply List.map_congr_left
  intro p _
  simp only [Function.comp, nm, decide_eq_true_eq]
  split_ifs with h1
  · simp [hf (φ p.1) (φ p.2)]
  · rfl

theorem gs_inl (s : Fin 3 → Fin 4 → ℝ) (r : Fin 3 → ℝ) (a : Fin 4) (i : Fin 3) :
    gs s r (Fin.castAdd 3 a) (Fin.natAdd 4 i) = s i a := by
  fin_cases a <;> fin_cases i <;> rfl

theorem gs_inr (s : Fin 3 → Fin 4 → ℝ) (r : Fin 3 → ℝ) (i j k : Fin 3) (h1 : i ≠ j) (h2 : i ≠ k) (h3 : j ≠ k) :
    gs s r (Fin.natAdd 4 i) (Fin.natAdd 4 j) = r k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> first | rfl | exact absurd rfl h1 | exact absurd rfl h2 | exact absurd rfl h3

/-- Inner vertices permuted. -/
def pI (σ : Equiv.Perm (Fin 3)) : Fin 7 → Fin 7 := Fin.append (fun a : Fin 4 => Fin.castAdd 3 a) (fun i => Fin.natAdd 4 (σ i))
/-- Terminals permuted. -/
def pT (σ : Equiv.Perm (Fin 4)) : Fin 7 → Fin 7 := Fin.append (fun a => Fin.castAdd 3 (σ a)) (fun i : Fin 3 => Fin.natAdd 4 i)

theorem pI_inj : ∀ (σ : Equiv.Perm (Fin 3)) x y, x = y ↔ pI σ x = pI σ y := by decide +kernel
theorem pT_inj : ∀ (σ : Equiv.Perm (Fin 4)) x y, x = y ↔ pT σ x = pT σ y := by decide +kernel
theorem pI_sl : ∀ σ : Equiv.Perm (Fin 3), ((sl.map fun p => (pI σ p.1, pI σ p.2)).map nm).Perm sl := by decide +kernel
theorem pT_sl : ∀ σ : Equiv.Perm (Fin 4), ((sl.map fun p => (pT σ p.1, pT σ p.2)).map nm).Perm sl := by decide +kernel

theorem perm_inner (σ : Equiv.Perm (Fin 3)) (s : Fin 3 → Fin 4 → ℝ) (r : Fin 3 → ℝ) :
    PT (fun i => s (σ i)) (fun k => r (σ k)) = PT s r := by
  have e : PTedges (fun i => s (σ i)) (fun k => r (σ k)) = sl.map fun p => (p.1, p.2, gs s r (pI σ p.1) (pI σ p.2)) := by
    have h1 : ∀ a i, gs s r (pI σ (Fin.castAdd 3 a)) (pI σ (Fin.natAdd 4 i)) = s (σ i) a := by
      intro a i; simp only [pI, Fin.append_left, Fin.append_right, gs_inl]
    have h2 : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → gs s r (pI σ (Fin.natAdd 4 i)) (pI σ (Fin.natAdd 4 j)) = r (σ k) := by
      intro i j k h1 h2 h3; simp only [pI, Fin.append_right]
      exact gs_inr s r _ _ _ (σ.injective.ne h1) (σ.injective.ne h2) (σ.injective.ne h3)
    rw [PTedges_eq]
    apply List.map_congr_left
    intro p hp
    simp only [Prod.mk.injEq, true_and]
    simp only [sl, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (h2 0 1 2 (by decide) (by decide) (by decide)).symm
    · exact (h2 0 2 1 (by decide) (by decide) (by decide)).symm
    · exact (h2 1 2 0 (by decide) (by decide) (by decide)).symm
    · exact (h1 3 0).symm
    · exact (h1 3 1).symm
    · exact (h1 3 2).symm
    · exact (h1 2 0).symm
    · exact (h1 2 1).symm
    · exact (h1 2 2).symm
    · exact (h1 1 0).symm
    · exact (h1 1 1).symm
    · exact (h1 1 2).symm
    · exact (h1 0 0).symm
    · exact (h1 0 1).symm
    · exact (h1 0 2).symm
  unfold PT
  rw [e, run_slots _ (gs_symm s r) _ (pI_inj σ) (pI_sl σ), PTedges_eq]
  congr 1
  funext a; fin_cases a <;> rfl

theorem perm_term (σ : Equiv.Perm (Fin 4)) (s : Fin 3 → Fin 4 → ℝ) (r : Fin 3 → ℝ) :
    PT (fun i a => s i (σ a)) r = permT σ (PT s r) := by
  have e : PTedges (fun i a => s i (σ a)) r = sl.map fun p => (p.1, p.2, gs s r (pT σ p.1) (pT σ p.2)) := by
    have h1 : ∀ a i, gs s r (pT σ (Fin.castAdd 3 a)) (pT σ (Fin.natAdd 4 i)) = s i (σ a) := by
      intro a i; simp only [pT, Fin.append_left, Fin.append_right, gs_inl]
    have h2 : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → gs s r (pT σ (Fin.natAdd 4 i)) (pT σ (Fin.natAdd 4 j)) = r k := by
      intro i j k h1 h2 h3; simp only [pT, Fin.append_right]
      exact gs_inr s r _ _ _ h1 h2 h3
    rw [PTedges_eq]
    apply List.map_congr_left
    intro p hp
    simp only [Prod.mk.injEq, true_and]
    simp only [sl, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (h2 0 1 2 (by decide) (by decide) (by decide)).symm
    · exact (h2 0 2 1 (by decide) (by decide) (by decide)).symm
    · exact (h2 1 2 0 (by decide) (by decide) (by decide)).symm
    · exact (h1 3 0).symm
    · exact (h1 3 1).symm
    · exact (h1 3 2).symm
    · exact (h1 2 0).symm
    · exact (h1 2 1).symm
    · exact (h1 2 2).symm
    · exact (h1 1 0).symm
    · exact (h1 1 1).symm
    · exact (h1 1 2).symm
    · exact (h1 0 0).symm
    · exact (h1 0 1).symm
    · exact (h1 0 2).symm
  unfold PT
  rw [e, run_slots _ (gs_symm s r) _ (pT_inj σ) (pT_sl σ), ← PTedges_eq, ← run_permT]
  congr 1
  funext a
  have : ∀ (σ : Equiv.Perm (Fin 4)) a, (pT σ ∘ ![0, 1, 2, 3]) a = ((![0, 1, 2, 3] : Fin 4 → Fin 7) ∘ σ) a := by decide +kernel
  exact this σ a

/-! ## Signs and continuity -/

theorem PTedges_nn {s : Fin 3 → Fin 4 → ℝ} {r : Fin 3 → ℝ} (h : NnG s r) : ∀ e ∈ PTedges s r, 0 ≤ e.2.2 := by
  simp only [PTedges, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨h.2 _, h.2 _, h.2 _, h.1 _ _, h.1 _ _, h.1 _ _, h.1 _ _, h.1 _ _, h.1 _ _, h.1 _ _, h.1 _ _, h.1 _ _, h.1 _ _,
    h.1 _ _, h.1 _ _⟩

theorem nn (s : Fin 3 → Fin 4 → ℝ) (r : Fin 3 → ℝ) (h : NnG s r) : Nn (PT s r) := by
  refine ⟨fun k => run_nonneg _ _ (PTedges_nn h) _ k, ?_⟩
  refine lt_of_lt_of_le ?_ (run_ge _ _ (PTedges_nn h) _ 14)
  have : patl ![0, 1, 2, 3] (id : Fin 7 → Fin 7) = 14 := by decide
  rw [ite_eq_left this]; exact one_pos

theorem cont : PT_cont_st := by
  have hs : ∀ i a, Continuous fun p : (Fin 3 → Fin 4 → ℝ) × (Fin 3 → ℝ) => p.1 i a := fun i a => by fun_prop
  have hr : ∀ k, Continuous fun p : (Fin 3 → Fin 4 → ℝ) × (Fin 3 → ℝ) => p.2 k := fun k => by fun_prop
  refine run_cont (P := (Fin 3 → Fin 4 → ℝ) × (Fin 3 → ℝ)) ![0, 1, 2, 3]
    [(4, 5, fun p => p.2 2), (4, 6, fun p => p.2 1), (5, 6, fun p => p.2 0), (3, 4, fun p => p.1 0 3), (3, 5, fun p => p.1 1 3),
     (3, 6, fun p => p.1 2 3), (2, 4, fun p => p.1 0 2), (2, 5, fun p => p.1 1 2), (2, 6, fun p => p.1 2 2),
     (1, 4, fun p => p.1 0 1), (1, 5, fun p => p.1 1 1), (1, 6, fun p => p.1 2 1),
     (0, 4, fun p => p.1 0 0), (0, 5, fun p => p.1 1 0), (0, 6, fun p => p.1 2 0)] ?_ (id : Fin 7 → Fin 7)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨hr _, hr _, hr _, hs _ _, hs _ _, hs _ _, hs _ _, hs _ _, hs _ _, hs _ _, hs _ _, hs _ _, hs _ _, hs _ _, hs _ _⟩

end SmallGraphAux
end Three
