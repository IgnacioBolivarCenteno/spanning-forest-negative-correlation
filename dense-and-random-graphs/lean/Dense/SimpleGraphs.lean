import Dense.StrictTheorems

/-!
# Mathlib's words for the definitions of `Network`

For a `SimpleGraph` of Mathlib, `IsForest` is `IsAcyclic`, `deg` is `degree`, and `SNC` is an inequality between sums over the acyclic sets of edges.
In particular `DenseStrict` becomes an inequality between numbers of forests, `MathlibForm.dense_strict`.
-/

open Finset ForestCorrelations Dense
open scoped Classical
set_option linter.deprecated false

namespace MathlibForm
universe u
variable {V : Type u}

/-- the forests of `Γ`: sets of edges of `Γ` without a cycle -/
noncomputable def forests [Fintype V] (Γ : SimpleGraph V) : Finset (Finset (Sym2 V)) :=
  Γ.edgeFinset.powerset.filter fun F => (SimpleGraph.fromEdgeSet (F : Set (Sym2 V))).IsAcyclic

theorem pr_ex (e : Sym2 V) : ∃ p : V × V, s(p.1, p.2) = e := by
  induction e using Sym2.ind with
  | _ x y => exact ⟨(x, y), rfl⟩
noncomputable def pr (e : Sym2 V) : V × V := Classical.choose (pr_ex e)
theorem pr_spec (e : Sym2 V) : s((pr e).1, (pr e).2) = e := Classical.choose_spec (pr_ex e)

noncomputable def net (Γ : SimpleGraph V) : Network V Γ.edgeSet where
  src g := (pr g.1).1
  dst g := (pr g.1).2
  loopless g h := by
    have h1 := g.2
    rw [← pr_spec g.1, SimpleGraph.mem_edgeSet] at h1
    exact h1.ne h

variable (Γ : SimpleGraph V)

theorem link_iff (g : Γ.edgeSet) (x y : V) : Link (net Γ) g x y ↔ g.1 = s(x, y) := by
  rw [← pr_spec g.1, Sym2.eq_iff]; rfl

theorem simple_net : Simple (net Γ) := fun e f h => Subtype.ext (by
  rw [link_iff] at h; rw [h]; exact pr_spec f.1)

/-- the edge set in `V` of a set of labels -/
def up (F : Finset Γ.edgeSet) : Finset (Sym2 V) := F.map (Function.Embedding.subtype _)

theorem mem_up (F : Finset Γ.edgeSet) (e : Sym2 V) : e ∈ up Γ F ↔ ∃ g ∈ F, g.1 = e := by simp [up]

theorem conn_iff (F : Finset Γ.edgeSet) (x y : V) : Conn (net Γ) F x y ↔ (SimpleGraph.fromEdgeSet (up Γ F : Set (Sym2 V))).Reachable x y := by
  constructor
  · intro h
    induction h with
    | rel a b h =>
      obtain ⟨g, hg, hl⟩ := h
      have h2 := (link_iff Γ g a b).1 hl
      refine SimpleGraph.Adj.reachable ((SimpleGraph.fromEdgeSet_adj _).2 ⟨?_, ?_⟩)
      · exact Finset.mem_coe.2 ((mem_up Γ F _).2 ⟨g, hg, h2⟩)
      · have h3 := g.2; rw [h2, SimpleGraph.mem_edgeSet] at h3; exact h3.ne
    | refl a => exact SimpleGraph.Reachable.refl a
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih1 ih2 => exact ih1.trans ih2
  · rw [SimpleGraph.reachable_iff_reflTransGen]
    intro h
    induction h with
    | refl => exact Relation.EqvGen.refl _
    | tail _ h ih =>
      obtain ⟨g, hg, h2⟩ := (mem_up Γ F _).1 (Finset.mem_coe.1 ((SimpleGraph.fromEdgeSet_adj _).1 h).1)
      exact ih.trans _ _ _ (Relation.EqvGen.rel _ _ ⟨g, hg, (link_iff Γ g _ _).2 h2⟩)

theorem del_eq (F : Finset Γ.edgeSet) (g : Γ.edgeSet) :
    (SimpleGraph.fromEdgeSet (up Γ F : Set (Sym2 V))).deleteEdges {g.1} = SimpleGraph.fromEdgeSet (up Γ (F.erase g) : Set (Sym2 V)) := by
  ext x y
  simp only [SimpleGraph.deleteEdges_adj, SimpleGraph.fromEdgeSet_adj, Finset.mem_coe, mem_up, Set.mem_singleton_iff, Finset.mem_erase]
  constructor
  · rintro ⟨⟨⟨h, hh, he⟩, hn⟩, hne⟩
    exact ⟨⟨h, ⟨fun h1 => hne (by rw [← he, h1]), hh⟩, he⟩, hn⟩
  · rintro ⟨⟨h, ⟨h1, hh⟩, he⟩, hn⟩
    exact ⟨⟨⟨h, hh, he⟩, hn⟩, fun h2 => h1 (Subtype.ext (he.trans h2))⟩

/-- `IsForest` is Mathlib's `IsAcyclic` -/
theorem forest_iff (F : Finset Γ.edgeSet) : IsForest (net Γ) F ↔ (SimpleGraph.fromEdgeSet (up Γ F : Set (Sym2 V))).IsAcyclic := by
  rw [SimpleGraph.isAcyclic_iff_forall_isBridge]
  have key : ∀ g : Γ.edgeSet, (SimpleGraph.fromEdgeSet (up Γ F : Set (Sym2 V))).IsBridge g.1 ↔ ¬ Conn (net Γ) (F.erase g) ((net Γ).src g) ((net Γ).dst g) := by
    intro g
    rw [conn_iff, ← del_eq]
    conv_lhs => rw [← pr_spec g.1]
    rw [SimpleGraph.isBridge_iff, pr_spec]; rfl
  constructor
  · intro h e he
    rw [SimpleGraph.edgeSet_fromEdgeSet] at he
    obtain ⟨g, hg, rfl⟩ := (mem_up Γ F _).1 (Finset.mem_coe.1 he.1)
    refine (key g).2 ?_
    convert h g hg
  · intro h g hg
    have h5 : g.1 ∈ (SimpleGraph.fromEdgeSet (up Γ F : Set (Sym2 V))).edgeSet := ?_
    · have h6 := (key g).1 (h h5)
      convert h6
    rw [SimpleGraph.edgeSet_fromEdgeSet]
    refine ⟨Finset.mem_coe.2 ((mem_up Γ F _).2 ⟨g, hg, rfl⟩), fun hd => ?_⟩
    exact Γ.not_isDiag_of_mem_edgeSet g.2 hd

variable [Fintype V]

theorem mass_eq (w : Sym2 V → ℝ) (P : Finset (Sym2 V) → Prop) :
    mass (net Γ) (fun g => w g.1) (fun F => P (up Γ F)) = ∑ F ∈ (forests Γ).filter P, ∏ e ∈ F, w e := by
  unfold mass
  refine Finset.sum_bij (fun F _ => up Γ F) ?_ ?_ ?_ ?_
  · intro F hF
    simp only [mem_filter, mem_powerset, subset_univ, true_and] at hF
    simp only [forests, mem_filter, mem_powerset]
    refine ⟨⟨fun e he => ?_, (forest_iff Γ F).1 hF.1⟩, hF.2⟩
    obtain ⟨g, -, rfl⟩ := (mem_up Γ F _).1 he
    exact SimpleGraph.mem_edgeFinset.2 g.2
  · intro F _ F' _ h; exact Finset.map_injective _ h
  · intro F hF
    simp only [forests, mem_filter, mem_powerset] at hF
    have h : up Γ (F.subtype (· ∈ Γ.edgeSet)) = F := by
      ext e
      rw [mem_up]
      constructor
      · rintro ⟨g, hg, rfl⟩; exact Finset.mem_subtype.1 hg
      · intro he; exact ⟨⟨e, SimpleGraph.mem_edgeFinset.1 (hF.1.1 he)⟩, Finset.mem_subtype.2 he, rfl⟩
    refine ⟨F.subtype (· ∈ Γ.edgeSet), ?_, h⟩
    simp only [mem_filter, mem_powerset, subset_univ, true_and]
    rw [forest_iff, h]; exact ⟨hF.1.2, hF.2⟩
  · intro F _
    unfold up; rw [Finset.prod_map]; rfl

/-- the empty forest gives a positive total mass, so `prob` is a true quotient -/
theorem total_pos (w : Sym2 V → ℝ) (hw : ∀ e ∈ Γ.edgeSet, 0 ≤ w e) : 0 < ∑ F ∈ forests Γ, ∏ e ∈ F, w e := by
  have h0 : ∅ ∈ forests Γ := by simp [forests]
  refine lt_of_lt_of_le zero_lt_one ((Finset.single_le_sum (f := fun F => ∏ e ∈ F, w e) (fun F hF => ?_) h0).trans' (by simp))
  simp only [forests, mem_filter, mem_powerset] at hF
  exact Finset.prod_nonneg fun e he => hw e (SimpleGraph.mem_edgeFinset.1 (hF.1 he))

theorem snc_iff (w : Sym2 V → ℝ) (hw : ∀ e ∈ Γ.edgeSet, 0 ≤ w e) (e f : Γ.edgeSet) : SNC (net Γ) (fun g => w g.1) e f ↔
    (∑ F ∈ (forests Γ).filter (fun F => e.1 ∈ F ∧ f.1 ∈ F), ∏ e ∈ F, w e) * (∑ F ∈ forests Γ, ∏ e ∈ F, w e) <
      (∑ F ∈ (forests Γ).filter (fun F => e.1 ∈ F), ∏ e ∈ F, w e) * ∑ F ∈ (forests Γ).filter (fun F => f.1 ∈ F), ∏ e ∈ F, w e := by
  have hm : ∀ (F : Finset Γ.edgeSet) (g : Γ.edgeSet), g ∈ F ↔ g.1 ∈ up Γ F := fun F g => by
    rw [mem_up]; exact ⟨fun h => ⟨g, h, rfl⟩, fun ⟨h, hh, he⟩ => Subtype.ext he ▸ hh⟩
  unfold SNC prob
  simp only [hm]
  rw [mass_eq Γ w (fun F => e.1 ∈ F ∧ f.1 ∈ F), mass_eq Γ w (fun F => e.1 ∈ F), mass_eq Γ w (fun F => f.1 ∈ F), mass_eq Γ w (fun _ => True)]
  have t : ∀ i : DecidablePred fun _ : Finset (Sym2 V) => True, @Finset.filter _ (fun _ => True) i (forests Γ) = forests Γ := by
    intro i; ext F; simp
  rw [t]
  have hZ := total_pos Γ w hw
  rw [div_mul_div_comm, div_lt_div_iff₀ hZ (mul_pos hZ hZ), ← mul_assoc]
  constructor
  · intro h; have h2 := lt_of_mul_lt_mul_right h hZ.le; convert h2
  · intro h; refine mul_lt_mul_of_pos_right ?_ hZ; convert h

theorem deg_eq (x : V) : deg (net Γ) x = Γ.degree x := by
  rw [← SimpleGraph.card_incidenceFinset_eq_degree]
  unfold deg
  have h : ∀ g : Γ.edgeSet, ((net Γ).src g = x ∨ (net Γ).dst g = x) ↔ x ∈ g.1 := by
    intro g
    conv_rhs => rw [← pr_spec g.1, Sym2.mem_iff]
    exact ⟨fun h => h.imp Eq.symm Eq.symm, fun h => h.imp Eq.symm Eq.symm⟩
  refine Finset.card_bij (fun g _ => g.1) ?_ ?_ ?_
  · intro g hg
    rw [SimpleGraph.mem_incidenceFinset]
    exact ⟨g.2, (h g).1 (by simpa using hg)⟩
  · intro g _ g' _ hh; exact Subtype.ext hh
  · intro e he
    rw [SimpleGraph.mem_incidenceFinset] at he
    exact ⟨⟨e, he.1⟩, by simpa using (h ⟨e, he.1⟩).2 he.2, rfl⟩

/-- **The dense theorem in Mathlib's words, as an inequality between numbers of forests.** -/
theorem dense_strict (δ : ℝ) (hδ : 0 < δ) : ∃ n₀ : ℕ, ∀ (V : Type u) [Fintype V] (Γ : SimpleGraph V), n₀ ≤ Fintype.card V →
    (∀ x, (1 / 2 + δ) * (Fintype.card V : ℝ) ≤ (Γ.degree x : ℝ)) → ∀ e ∈ Γ.edgeFinset, ∀ f ∈ Γ.edgeFinset, e ≠ f →
      ((forests Γ).filter fun F => e ∈ F ∧ f ∈ F).card * (forests Γ).card <
        ((forests Γ).filter fun F => e ∈ F).card * ((forests Γ).filter fun F => f ∈ F).card := by
  obtain ⟨n₀, h⟩ := Dense.dense_strict.{u, u} δ hδ
  refine ⟨n₀, fun V _ Γ hn hd e he f hf hef => ?_⟩
  have := h (net Γ) (simple_net Γ) hn (fun x => by rw [deg_eq]; exact hd x) ⟨e, SimpleGraph.mem_edgeFinset.1 he⟩ ⟨f, SimpleGraph.mem_edgeFinset.1 hf⟩
    (fun h => hef (congrArg Subtype.val h))
  have := (snc_iff Γ (fun _ => 1) (fun _ _ => zero_le_one) _ _).1 this
  simp only [Finset.prod_const_one, Finset.sum_const, nsmul_eq_mul, mul_one] at this
  exact_mod_cast this

/-- for every `δ < 1/2` the degree hypothesis holds for the complete graphs with many vertices -/
theorem top_ok (δ : ℝ) (hδ : δ < 1 / 2) : ∃ N : ℕ, ∀ n, N ≤ n → ∀ x : Fin n, (1 / 2 + δ) * (Fintype.card (Fin n) : ℝ) ≤ ((⊤ : SimpleGraph (Fin n)).degree x : ℝ) := by
  refine ⟨⌈1 / (1 / 2 - δ)⌉₊ + 1, fun n hn x => ?_⟩
  have h0 : 0 < 1 / 2 - δ := by linarith
  have h1 := Nat.le_ceil (1 / (1 / 2 - δ))
  have h2 : ((⌈1 / (1 / 2 - δ)⌉₊ : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast hn
  have h3 : 1 / (1 / 2 - δ) ≤ n := by linarith
  rw [div_le_iff₀ h0] at h3
  have h4 : (⊤ : SimpleGraph (Fin n)).degree x + 1 = n := by
    have : 1 ≤ n := by omega
    simp; omega
  have h5 : ((⊤ : SimpleGraph (Fin n)).degree x : ℝ) + 1 = n := by exact_mod_cast h4
  rw [Fintype.card_fin]; nlinarith

/-- for `δ ≥ 1/2` no graph satisfies it: only `0 < δ < 1/2` has content -/
theorem vac (δ : ℝ) (hδ : 1 / 2 ≤ δ) [Nonempty V] (Γ : SimpleGraph V) : ¬ ∀ x, (1 / 2 + δ) * (Fintype.card V : ℝ) ≤ (Γ.degree x : ℝ) := by
  intro h
  obtain ⟨x⟩ := ‹Nonempty V›
  have h1 : (Γ.degree x : ℝ) < Fintype.card V := by exact_mod_cast Γ.degree_lt_card_verts x
  have h2 := h x
  have h3 : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
  nlinarith
end MathlibForm
