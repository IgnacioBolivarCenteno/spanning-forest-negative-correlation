import CoverFour.Statements
import ThreeVertices.Correlation.NegativeCorrelation

/-!
# The graph with ghost, for masses at two vertices `a` and `b`

A forest of the graph with ghost is a forest of `G` with a set of ghost edges. With masses at `a` and `b` only there are four
such sets, so every partition sum is a polynomial of degree at most one in each of the two masses.
-/

open ForestCorrelations Finset
open scoped Classical

namespace CoverFour.TwoMasses
universe u v

/- The label sets of the general lemmas use the classical decision of equality, also for the labels `E ⊕ V`. -/
attribute [-instance] instDecidableEqSum

variable {V : Type u} {E : Type v} (G : Network V E)

/-- The labels of `G` among those of the graph with ghost. -/
noncomputable def lft (F : Finset E) : Finset (E ⊕ V) := F.image Sum.inl

theorem mem_lft {F : Finset E} {e : E} : (Sum.inl e : E ⊕ V) ∈ lft F ↔ e ∈ F := by simp [lft]
theorem inr_lft {F : Finset E} {v : V} : (Sum.inr v : E ⊕ V) ∉ lft F := by simp [lft]

theorem conn_lft_aux {F : Finset E} {p q : Option V} (h : Conn (ghost G) (lft F) p q) :
    (p = none ∧ q = none) ∨ ∃ x y, p = some x ∧ q = some y ∧ Conn G F x y := by
  induction h with
  | rel p q h =>
      obtain ⟨g, hg, hl⟩ := h
      rcases g with e | v
      · right
        rcases hl with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨_, _, h1.symm, h2.symm, conn_of_mem G (mem_lft.1 hg)⟩
        · exact ⟨_, _, h2.symm, h1.symm, conn_symm G (conn_of_mem G (mem_lft.1 hg))⟩
      · exact absurd hg inr_lft
  | refl p =>
      rcases p with _ | x
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨x, x, rfl, rfl, conn_refl G F x⟩
  | symm p q _ ih =>
      rcases ih with ⟨h1, h2⟩ | ⟨x, y, h1, h2, h3⟩
      · exact Or.inl ⟨h2, h1⟩
      · exact Or.inr ⟨y, x, h2, h1, conn_symm G h3⟩
  | trans p q r _ _ ih1 ih2 =>
      rcases ih1 with ⟨h1, h2⟩ | ⟨x, y, h1, h2, h3⟩ <;> rcases ih2 with ⟨h4, h5⟩ | ⟨x', y', h4, h5, h6⟩
      · exact Or.inl ⟨h1, h5⟩
      · rw [h2] at h4; cases h4
      · rw [h2] at h4; cases h4
      · rw [h2] at h4; cases h4
        exact Or.inr ⟨x, y', h1, h5, conn_trans G h3 h6⟩

theorem conn_lft (F : Finset E) (x y : V) : Conn (ghost G) (lft F) (some x) (some y) ↔ Conn G F x y := by
  constructor
  · intro h
    rcases conn_lft_aux G h with ⟨h1, _⟩ | ⟨x', y', h1, h2, h3⟩
    · cases h1
    · cases h1; cases h2; exact h3
  · intro h
    induction h with
    | rel a b h =>
        obtain ⟨e, he, hl⟩ := h
        refine Relation.EqvGen.rel _ _ ⟨Sum.inl e, mem_lft.2 he, ?_⟩
        rcases hl with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨congrArg some h1, congrArg some h2⟩
        · exact Or.inr ⟨congrArg some h1, congrArg some h2⟩
    | refl a => exact conn_refl _ _ _
    | symm _ _ _ ih => exact conn_symm _ ih
    | trans _ _ _ _ _ ih1 ih2 => exact conn_trans _ ih1 ih2

theorem conn_lft_none (F : Finset E) (x : V) : ¬ Conn (ghost G) (lft F) (some x) none := by
  intro h
  rcases conn_lft_aux G h with ⟨h1, _⟩ | ⟨x', y', h1, h2, h3⟩
  · cases h1
  · cases h2

theorem conn_none_lft (F : Finset E) (x : V) : ¬ Conn (ghost G) (lft F) none (some x) :=
  fun h => conn_lft_none G F x (conn_symm _ h)

theorem isForest_lft (F : Finset E) : IsForest (ghost G) (lft F) ↔ IsForest G F := by
  have he : ∀ e, (lft F : Finset (E ⊕ V)).erase (Sum.inl e) = lft (F.erase e) := by
    intro e; ext g; rcases g with g | g <;> simp [lft]
  constructor
  · intro h e hm hc
    refine h (Sum.inl e) (mem_lft.2 hm) ?_
    rw [he]; exact (conn_lft G _ _ _).2 hc
  · intro h g hg hc
    rcases g with e | v
    · rw [he] at hc
      exact h e (mem_lft.1 hg) ((conn_lft G _ _ _).1 hc)
    · exact inr_lft hg

theorem massOn_lft (w : E → ℝ) (m : V → ℝ) (L : Finset E) (A : Finset (E ⊕ V) → Prop) :
    massOn (ghost G) (Sum.elim w m) (lft L) A = massOn G w L (fun F => A (lft F)) := by
  unfold massOn
  symm
  refine Finset.sum_bij (fun F _ => lft F) ?_ ?_ ?_ ?_
  · intro F hF
    exact Finset.mem_powerset.2 (Finset.image_subset_image (Finset.mem_powerset.1 hF))
  · intro F _ F' _ h
    exact Finset.image_injective Sum.inl_injective h
  · intro S hS
    obtain ⟨F, hF, rfl⟩ := Finset.subset_image_iff.1 (Finset.mem_powerset.1 hS)
    exact ⟨F, Finset.mem_powerset.2 hF, rfl⟩
  · intro F _
    have : ∏ g ∈ (lft F : Finset (E ⊕ V)), Sum.elim w m g = ∏ e ∈ F, w e := by
      unfold lft
      rw [Finset.prod_image fun x _ y _ h => Sum.inl_injective h]
      rfl
    rw [this]
    simp only [isForest_lft]

/-- The type of a partition of `{c, d, g}` from the three relations. -/
def evQ (cd cg dg : Prop) (k : Fin 5) : Prop :=
  match k with
  | 0 => ¬ cd ∧ ¬ cg ∧ ¬ dg
  | 1 => cd ∧ ¬ cg
  | 2 => cg ∧ ¬ cd
  | 3 => dg ∧ ¬ cd
  | 4 => cd ∧ cg

theorem evt_eq (c d : V) (k : Fin 5) (F : Finset (E ⊕ V)) : evt G c d k F =
    evQ (Conn (ghost G) F (some c) (some d)) (Conn (ghost G) F (some c) none) (Conn (ghost G) F (some d) none) k := rfl

/-- Masses `α` at `a` and `β` at `b`. -/
noncomputable def two (a b : V) (α β : ℝ) : V → ℝ := fun v => if v = a then α else if v = b then β else 0

section
variable (F : Finset E) (a b x y : V)

theorem conn_a : Conn (ghost G) (insert (Sum.inr a) (lft F)) (some x) (some y) ↔ Conn G F x y := by
  rw [conn_insert, InsertionConn, conn_lft]
  change _ ∨ (Conn (ghost G) (lft F) (some x) (some a) ∧ Conn (ghost G) (lft F) none (some y)) ∨
    (Conn (ghost G) (lft F) (some x) none ∧ Conn (ghost G) (lft F) (some a) (some y)) ↔ _
  simp [conn_lft_none, conn_none_lft]

theorem conn_a_none : Conn (ghost G) (insert (Sum.inr a) (lft F)) (some x) none ↔ Conn G F x a := by
  rw [conn_insert, InsertionConn]
  change _ ∨ (Conn (ghost G) (lft F) (some x) (some a) ∧ Conn (ghost G) (lft F) none none) ∨
    (Conn (ghost G) (lft F) (some x) none ∧ Conn (ghost G) (lft F) (some a) none) ↔ _
  simp [conn_lft_none, conn_lft, conn_refl]

theorem conn_ab : Conn (ghost G) (insert (Sum.inr b) (insert (Sum.inr a) (lft F))) (some x) (some y) ↔
    Conn G F x y ∨ (Conn G F x b ∧ Conn G F y a) ∨ (Conn G F x a ∧ Conn G F y b) := by
  rw [conn_insert, InsertionConn]
  change _ ∨ (Conn (ghost G) (insert (Sum.inr a) (lft F)) (some x) (some b) ∧
      Conn (ghost G) (insert (Sum.inr a) (lft F)) none (some y)) ∨
    (Conn (ghost G) (insert (Sum.inr a) (lft F)) (some x) none ∧
      Conn (ghost G) (insert (Sum.inr a) (lft F)) (some b) (some y)) ↔ _
  have h1 : Conn (ghost G) (insert (Sum.inr a) (lft F)) none (some y) ↔ Conn G F y a :=
    ⟨fun h => (conn_a_none G F a y).1 (conn_symm _ h), fun h => conn_symm _ ((conn_a_none G F a y).2 h)⟩
  have h2 : Conn G F b y ↔ Conn G F y b := ⟨conn_symm G, conn_symm G⟩
  rw [conn_a, conn_a, conn_a, conn_a_none, h1, h2]

theorem conn_ab_none : Conn (ghost G) (insert (Sum.inr b) (insert (Sum.inr a) (lft F))) (some x) none ↔
    Conn G F x a ∨ Conn G F x b := by
  rw [conn_insert, InsertionConn]
  change _ ∨ (Conn (ghost G) (insert (Sum.inr a) (lft F)) (some x) (some b) ∧
      Conn (ghost G) (insert (Sum.inr a) (lft F)) none none) ∨
    (Conn (ghost G) (insert (Sum.inr a) (lft F)) (some x) none ∧
      Conn (ghost G) (insert (Sum.inr a) (lft F)) (some b) none) ↔ _
  rw [conn_a, conn_a_none, conn_a_none]
  have := conn_refl (ghost G) (insert (Sum.inr a) (lft F)) none
  tauto
end

variable [Fintype V] [Fintype E]

theorem PG_two (w : E → ℝ) (a b c d : V) (hab : a ≠ b) (α β : ℝ) (k : Fin 5) : PG G w c d (two a b α β) k =
    massOn G w univ (fun F => evQ (Conn G F c d) False False k)
    + α * massOn G w univ (fun F => evQ (Conn G F c d) (Conn G F c a) (Conn G F d a) k)
    + β * (massOn G w univ (fun F => evQ (Conn G F c d) (Conn G F c b) (Conn G F d b) k)
      + α * massOn G w univ (fun F => ¬ Conn G F a b ∧
          evQ (Conn G F c d ∨ (Conn G F c b ∧ Conn G F d a) ∨ (Conn G F c a ∧ Conn G F d b))
            (Conn G F c a ∨ Conn G F c b) (Conn G F d a ∨ Conn G F d b) k)) := by
  unfold PG
  have h0 : ∀ g ∉ insert (Sum.inr b) (insert (Sum.inr a) (lft (univ : Finset E))),
      (Sum.elim w (two a b α β) : E ⊕ V → ℝ) g = 0 := by
    intro g hg
    rcases g with e | v
    · exact absurd (by simp [lft]) hg
    · have h1 : v ≠ b ∧ v ≠ a := by
        constructor <;> rintro rfl <;> simp at hg
      simp [two, h1.1, h1.2]
  rw [← massOn_eq_mass_of_zero_outside (ghost G) _ _ _ h0, massOn_insert, massOn_insert, massOn_insert]
  rotate_left
  · exact inr_lft
  · exact inr_lft
  · simp [inr_lft, Ne.symm hab]
  have wa : (Sum.elim w (two a b α β) : E ⊕ V → ℝ) (Sum.inr a) = α := by simp [two]
  have wb : (Sum.elim w (two a b α β) : E ⊕ V → ℝ) (Sum.inr b) = β := by simp [two, Ne.symm hab]
  rw [wa, wb]
  simp only [massOn_lft]
  have cn : ∀ (S : Finset (E ⊕ V)) (v : V), Conn (ghost G) S ((ghost G).src (Sum.inr v)) ((ghost G).dst (Sum.inr v)) ↔
      Conn (ghost G) S (some v) none := fun _ _ => Iff.rfl
  have ba : ∀ F, Conn G F b a ↔ Conn G F a b := fun F => ⟨conn_symm G, conn_symm G⟩
  simp only [cn, evt_eq, conn_lft, conn_a, conn_a_none, conn_ab, conn_ab_none, ba,
    iff_false_intro (conn_lft_none G _ _), not_false_eq_true, true_and]

omit [Fintype V] in
theorem two_zero (a b : V) : two a b 0 0 = 0 := by
  funext v; unfold two; split_ifs <;> rfl

end CoverFour.TwoMasses
