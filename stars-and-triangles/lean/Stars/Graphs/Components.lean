import Stars.Statements

/-!
# A component without two disjoint edges

Every vertex of a component with an edge lies on an edge of the component. If no vertex lies on all edges, there are three
edges `ab`, `bc`, `ac`, and an edge that meets all three has both ends in `{a, b, c}`.
-/

open ForestCorrelations Finset
open scoped Classical

namespace Stars
open Three
universe u v
variable {V : Type u} {E : Type v}

/-- One step from `i` to `j` outside `S`, as in `Reach`. -/
def Step (G : Network V E) (w : E → ℝ) (S : Finset V) (i j : V) : Prop := i ∉ S ∧ j ∉ S ∧ ∃ e, 0 < w e ∧ Link G e i j

/-- `y` is an end of an edge inside the component. -/
def OnEdge (G : Network V E) (w : E → ℝ) (S : Finset V) (x y : V) : Prop :=
  ∃ g, Inside G w S x g ∧ (G.src g = y ∨ G.dst g = y)

/-- Along a path outside `S` one stays in the component, and a path with different ends has both ends on edges. -/
theorem path_onEdge (G : Network V E) (w : E → ℝ) (S : Finset V) (x : V) {a b : V}
    (h : Relation.EqvGen (Step G w S) a b) :
    (a ∈ component G w S x ↔ b ∈ component G w S x) ∧
      (a ∈ component G w S x → a = b ∨ (OnEdge G w S x a ∧ OnEdge G w S x b)) := by
  induction h with
  | rel a b h =>
    have hiff : a ∈ component G w S x ↔ b ∈ component G w S x :=
      ⟨fun h1 => ⟨h1.1, h.2.1, h1.2.2.trans _ _ _ (.rel _ _ h)⟩,
        fun h1 => ⟨h1.1, h.1, h1.2.2.trans _ _ _ (.symm _ _ (.rel _ _ h))⟩⟩
    refine ⟨hiff, fun ha => Or.inr ?_⟩
    have hb := hiff.1 ha
    obtain ⟨-, -, e, he, hl⟩ := h
    rcases hl with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hi : Inside G w S x e := ⟨he, h1 ▸ ha, h2 ▸ hb⟩
      exact ⟨⟨e, hi, Or.inl h1⟩, ⟨e, hi, Or.inr h2⟩⟩
    · have hi : Inside G w S x e := ⟨he, h1 ▸ hb, h2 ▸ ha⟩
      exact ⟨⟨e, hi, Or.inr h2⟩, ⟨e, hi, Or.inl h1⟩⟩
  | refl a => exact ⟨Iff.rfl, fun _ => Or.inl rfl⟩
  | symm a b _ ih =>
    refine ⟨ih.1.symm, fun hb => ?_⟩
    rcases ih.2 (ih.1.2 hb) with h | h
    · exact Or.inl h.symm
    · exact Or.inr h.symm
  | trans a b c _ _ ih1 ih2 =>
    refine ⟨ih1.1.trans ih2.1, fun ha => ?_⟩
    rcases ih1.2 ha with h | h
    · subst h; exact ih2.2 ha
    · rcases ih2.2 (ih1.1.1 ha) with h' | h'
      · subst h'; exact Or.inr h
      · exact Or.inr ⟨h.1, h'.2⟩

/-- An edge that meets the edge `uv` has an end `u` or `v`. -/
theorem meet_link {G : Network V E} {g g' : E} {a b : V} (h : Meet G g g') (hl : Link G g' a b) :
    G.src g = a ∨ G.src g = b ∨ G.dst g = a ∨ G.dst g = b := by
  unfold Meet at h
  rcases hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto

/-- An edge that meets `ab` and avoids `a` is an edge `bc`. -/
theorem link_of_meet {G : Network V E} {g g' : E} {a b : V} (h : Meet G g g') (hl : Link G g' a b)
    (h1 : G.src g ≠ a) (h2 : G.dst g ≠ a) : ∃ c, c ≠ a ∧ c ≠ b ∧ Link G g b c := by
  have hne := G.loopless g
  rcases meet_link h hl with h3 | h3 | h3 | h3
  · exact absurd h3 h1
  · exact ⟨G.dst g, h2, fun h4 => hne (h3.trans h4.symm), Or.inl ⟨h3, rfl⟩⟩
  · exact absurd h3 h2
  · exact ⟨G.src g, h1, fun h4 => hne (h4.trans h3.symm), Or.inr ⟨rfl, h3⟩⟩

theorem or_comm4 {P Q R S : Prop} (h : P ∨ Q ∨ R ∨ S) : R ∨ S ∨ P ∨ Q := by tauto

/-- An edge `pq` that meets `ab` and `bc` and avoids `b` is `ac`. -/
theorem ends_ac {p q a b c : V} (hca : c ≠ a) (hp : p ≠ b) (hq : q ≠ b) (n0 : p = a ∨ p = b ∨ q = a ∨ q = b)
    (n1 : p = b ∨ p = c ∨ q = b ∨ q = c) : (p = a ∧ q = c) ∨ (p = c ∧ q = a) := by
  rcases n0 with h | h | h | h
  · rcases n1 with h' | h' | h' | h'
    exacts [absurd h' hp, absurd (h'.symm.trans h) hca, absurd h' hq, Or.inl ⟨h, h'⟩]
  · exact absurd h hp
  · rcases n1 with h' | h' | h' | h'
    exacts [absurd h' hp, Or.inr ⟨h', h⟩, absurd h' hq, absurd (h'.symm.trans h) hca]
  · exact absurd h hq

/-- An edge `pq` that meets `ab`, `bc` and `ac` has its end `p` in the triangle. -/
theorem mem_abc {p q a b c : V} (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b) (m0 : p = a ∨ p = b ∨ q = a ∨ q = b)
    (m1 : p = b ∨ p = c ∨ q = b ∨ q = c) (m3 : p = a ∨ p = c ∨ q = a ∨ q = c) : p = a ∨ p = b ∨ p = c := by
  by_contra hp
  simp only [not_or] at hp
  obtain ⟨p1, p2, p3⟩ := hp
  have k0 : q = a ∨ q = b := (m0.resolve_left p1).resolve_left p2
  have k1 : q = b ∨ q = c := (m1.resolve_left p2).resolve_left p3
  have k3 : q = a ∨ q = c := (m3.resolve_left p1).resolve_left p3
  rcases k0 with h | h
  · rcases k1 with h' | h'
    exacts [hab (h.symm.trans h'), hca (h'.symm.trans h)]
  · rcases k3 with h' | h'
    exacts [hab (h'.symm.trans h), hcb (h'.symm.trans h)]

/-- A component in which any two edges meet has at most three vertices, or a vertex that lies on all its edges. -/
theorem shape_pf : shape_st.{u, v} := by
  intro V E _ G w S x hx hm
  by_cases hc : ∃ c ∈ component G w S x, ∀ g, Inside G w S x g → G.src g = c ∨ G.dst g = c
  · exact Or.inr hc
  left
  have hav : ∀ c ∈ component G w S x, ∃ g, Inside G w S x g ∧ G.src g ≠ c ∧ G.dst g ≠ c := by
    intro c hcC
    by_contra hno
    refine hc ⟨c, hcC, fun g hg => ?_⟩
    by_contra hg'
    exact hno ⟨g, hg, not_or.1 hg'⟩
  have hxC : x ∈ component G w S x := ⟨hx, hx, .refl _⟩
  -- the three edges
  obtain ⟨g₀, hg₀, -, -⟩ := hav x hxC
  obtain ⟨a, b, ha, hb, hab, hl₀⟩ : ∃ a b, a ∈ component G w S x ∧ b ∈ component G w S x ∧ a ≠ b ∧ Link G g₀ a b :=
    ⟨_, _, hg₀.2.1, hg₀.2.2, G.loopless g₀, Or.inl ⟨rfl, rfl⟩⟩
  obtain ⟨g₁, hg₁, h1a, h1a'⟩ := hav a ha
  obtain ⟨c, hca, hcb, hl₁⟩ := link_of_meet (hm g₁ g₀ hg₁ hg₀) hl₀ h1a h1a'
  obtain ⟨g₂, hg₂, h2b, h2b'⟩ := hav b hb
  have hon : ∀ g, Inside G w S x g → (G.src g = a ∨ G.src g = b ∨ G.src g = c) ∧ (G.dst g = a ∨ G.dst g = b ∨ G.dst g = c) := by
    intro g hg
    have m0 := meet_link (hm g g₀ hg hg₀) hl₀
    have m1 := meet_link (hm g g₁ hg hg₁) hl₁
    have n0 := meet_link (hm g₂ g₀ hg₂ hg₀) hl₀
    have n1 := meet_link (hm g₂ g₁ hg₂ hg₁) hl₁
    have hl₂ : Link G g₂ a c := ends_ac hca h2b h2b' n0 n1
    have m3 := meet_link (hm g g₂ hg hg₂) hl₂
    exact ⟨mem_abc hab hca hcb m0 m1 m3, mem_abc hab hca hcb (or_comm4 m0) (or_comm4 m1) (or_comm4 m3)⟩
  have hon' : ∀ y, OnEdge G w S x y → y = a ∨ y = b ∨ y = c := by
    rintro y ⟨g, hg, rfl | rfl⟩
    · exact (hon g hg).1
    · exact (hon g hg).2
  have hx' : x = a ∨ x = b ∨ x = c := by
    rcases (path_onEdge G w S x ha.2.2).2 hxC with h | h
    · exact Or.inl h
    · exact hon' x h.1
  have hsub : component G w S x ⊆ (({a, b, c} : Finset V) : Set V) := by
    intro y hy
    simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
    rcases (path_onEdge G w S x hy.2.2).2 hxC with h | h
    · exact h ▸ hx'
    · exact hon' y h.2
  have h1 := Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [Set.ncard_coe_finset] at h1
  exact h1.trans card_le_three

end Stars
