import ThreeVertices.GoodTables

/-!
# Induction over the components (step 21 of `README.md`)

Theorem 1.2 from the statements of the steps: the table of the graph without `e` and `f` is the product of the tables of the
pieces, one for each component of the graph without the four ends, and of the edges between the ends.
-/

open KGW KGW.PS ForestCorrelations ForestCorrelations.Components Finset
open scoped Classical

namespace Three
universe u v
variable {V : Type u} {E : Type v}

theorem massOn_nonneg' (G : Network V E) {w : E → ℝ} (hw : ∀ g, 0 ≤ w g) (L : Finset E)
    (A : Finset E → Prop) : 0 ≤ massOn G w L A := by
  unfold massOn
  refine sum_nonneg fun F _ => ?_
  split_ifs
  · exact prod_nonneg fun e _ => hw e
  · exact le_refl _

theorem tabOn_nn (G : Network V E) {w : E → ℝ} (hw : ∀ g, 0 ≤ w g) (L : Finset E) {t : Fin 4 → V}
    (ht : Function.Injective t) : Nn (tabOn G w L t) := by
  constructor
  · intro i
    fin_cases i <;> exact massOn_nonneg' G hw L _
  · have h : tabOn G w L t 14 = massOn G w L (fun F => Full.bitsF G t F = ∅) := rfl
    rw [h]
    have he : Full.bitsF G t ∅ = ∅ := by
      ext k
      simp only [Full.mem_bitsF, conn_empty_iff, notMem_empty, iff_false]
      intro h
      have := ht h
      fin_cases k <;> simp [USF.gp4] at this
    unfold massOn
    refine sum_pos' (fun F _ => ?_) ⟨∅, empty_mem_powerset _, ?_⟩
    · split_ifs
      · exact prod_nonneg fun e _ => hw e
      · exact le_refl _
    · rw [if_pos ⟨isForest_empty G, he⟩]; simp

/-- Labels of weight 0 can be dropped. -/
theorem tabOn_filter (G : Network V E) {w : E → ℝ} (hw : ∀ g, 0 ≤ w g) (L : Finset E) (t : Fin 4 → V) :
    tabOn G w L t = tabOn G w (L.filter fun g => 0 < w g) t := by
  have key : ∀ A, massOn G w L A = massOn G w (L.filter fun g => 0 < w g) A := by
    intro A
    unfold massOn
    symm
    refine sum_subset (powerset_mono.2 (filter_subset _ _)) fun F hF hF' => ?_
    have : ∃ e ∈ F, ¬ 0 < w e := by
      by_contra! h
      exact hF' (mem_powerset.2 fun e he => mem_filter.2 ⟨mem_powerset.1 hF he, h e he⟩)
    obtain ⟨e, he, h0⟩ := this
    have h0 : w e = 0 := le_antisymm (not_lt.1 h0) (hw e)
    simp [prod_eq_zero he h0]
  unfold tabOn
  simp only [key]

theorem tabOn_empty (G : Network V E) (w : E → ℝ) {t : Fin 4 → V} (ht : Function.Injective t) :
    tabOn G w ∅ t = one := by
  have he : Full.bitsF G t ∅ = ∅ := by
    ext k
    simp only [Full.mem_bitsF, conn_empty_iff, notMem_empty, iff_false]
    intro h
    have := ht h
    fin_cases k <;> simp [USF.gp4] at this
  have key : ∀ S, massOn G w ∅ (fun F => Full.bitsF G t F = S) = if S = ∅ then 1 else 0 := by
    intro S
    simp only [massOn, powerset_empty, sum_singleton, he, isForest_empty G, true_and, prod_empty, eq_comm]
  funext k
  simp only [tabOn, key, one]
  fin_cases k <;> simp

section Comp
variable [Fintype V] [Fintype E] (G : Network V E) (w : E → ℝ)

/-- The piece of one component is good. -/
theorem good_piece (hpc : tabOn_piece_st.{u, v}) (hp : pieces_st) (hi : isolated_st.{u, v}) (hw : ∀ g, 0 ≤ w g)
    {t : Fin 4 → V} (ht : Function.Injective t) (T : Finset V) (hT : T = univ.image t)
    (hc : ∀ x ∉ T, (∀ a ∈ T, AdjacentTo G w T x a) → (component G w T x).ncard ≤ 3)
    (C : Component G (positiveLabels G w T)) : Good (tabOn G w (pieceLabels G w T C) t) := by
  by_cases hne : pieceLabels G w T C = ∅
  · rw [hne, tabOn_empty G w ht]; exact good_one
  obtain ⟨e₀, he₀⟩ := nonempty_iff_ne_empty.2 hne
  obtain ⟨hw₀, hn₀, hC₀⟩ := mem_pieceLabels.1 he₀
  set x := interiorEndpoint G T e₀ with hx
  have hxT : x ∉ T := interiorEndpoint_not_mem hn₀
  have hxC : componentOf G (positiveLabels G w T) x = C := hC₀
  -- the vertices of the component
  let I : Finset V := univ.filter fun y => y ∉ T ∧ componentOf G (positiveLabels G w T) y = C
  have hI : (I : Set V) = component G w T x := by
    ext y
    simp only [I, component, coe_filter, mem_univ, true_and, Set.mem_setOf_eq, reach_iff_conn_positiveLabels,
      ← hxC, componentOf_eq_iff]
    exact ⟨fun h => ⟨hxT, h.1, conn_symm G h.2⟩, fun h => ⟨h.2.1, conn_symm G h.2.2⟩⟩
  have hends : ∀ g ∈ pieceLabels G w T C, ∀ y, Glue.Endpoint G g y → y ∉ T → y ∈ I := by
    intro g hg y hy hyT
    obtain ⟨hgw, hgn, hgC⟩ := mem_pieceLabels.1 hg
    refine mem_filter.2 ⟨mem_univ _, hyT, ?_⟩
    unfold Glue.Endpoint at hy
    rcases hy with h | h
    · rw [← hgC, ← h]; exact (labelComponent_eq_src_of_src_not_mem (h ▸ hyT)).symm
    · rw [← hgC, ← h]; exact (labelComponent_eq_dst_of_dst_not_mem hgw (h ▸ hyT)).symm
  have hsrc : ∀ g, Glue.Endpoint G g (G.src g) := fun g => by unfold Glue.Endpoint; exact Or.inl rfl
  have hdst : ∀ g, Glue.Endpoint G g (G.dst g) := fun g => by unfold Glue.Endpoint; exact Or.inr rfl
  by_cases hall : ∀ i, ∃ g ∈ pieceLabels G w T C, Glue.Endpoint G g (t i)
  · have hcard : I.card ≤ 3 := by
      have := hc x hxT ?_
      · rwa [← hI, Set.ncard_coe_finset] at this
      · intro a ha
        rw [hT] at ha
        obtain ⟨i, _, rfl⟩ := mem_image.1 ha
        obtain ⟨g, hg, hgi⟩ := hall i
        obtain ⟨hgw, hgn, hgC⟩ := mem_pieceLabels.1 hg
        have hiT : t i ∈ T := hT ▸ mem_image_of_mem _ (mem_univ _)
        unfold Glue.Endpoint at hgi
        rcases hgi with h | h
        · have hd : G.dst g ∉ T := hgn.resolve_left (by simpa [h] using hiT)
          exact ⟨G.dst g, hI ▸ mem_coe.2 (hends g hg _ (hdst g) hd), g, hgw, Or.inr ⟨h, rfl⟩⟩
        · have hd : G.src g ∉ T := hgn.resolve_right (by simpa [h] using hiT)
          exact ⟨G.src g, hI ▸ mem_coe.2 (hends g hg _ (hsrc g) hd), g, hgw, Or.inl ⟨rfl, h⟩⟩
    obtain ⟨s, r, hn, he⟩ := hpc G w t ht hw (pieceLabels G w T C) I hcard
      (disjoint_left.2 fun y hy hy' => (mem_filter.1 hy).2.1 (hT ▸ hy')) (by
        intro g hg
        obtain ⟨hgw, hgn, hgC⟩ := mem_pieceLabels.1 hg
        have h1 : ∀ y, Glue.Endpoint G g y → y ∈ I ∪ univ.image t := by
          intro y hy
          by_cases hyT : y ∈ T
          · exact mem_union_right _ (hT ▸ hyT)
          · exact mem_union_left _ (hends g hg y hy hyT)
        exact ⟨hgn.imp (hends g hg _ (hsrc g)) (hends g hg _ (hdst g)), h1 _ (hsrc g), h1 _ (hdst g)⟩)
    rw [he]; exact hp s r hn
  · push Not at hall
    obtain ⟨i, hi'⟩ := hall
    refine hi G w t ht hw _ i fun g hg => ?_
    have := hi' g hg
    unfold Glue.Endpoint at this
    exact not_or.1 this

/-- The labels between terminals can be added. -/
theorem good_insert_terminal (hins : tabOn_insert_st.{u, v}) (hw : ∀ g, 0 ≤ w g) {t : Fin 4 → V}
    (ht : Function.Injective t) (L : Finset E) (hL : Good (tabOn G w L t)) (M : Finset E) :
    Disjoint L M → (∀ g ∈ M, G.src g ∈ univ.image t ∧ G.dst g ∈ univ.image t) → Good (tabOn G w (M ∪ L) t) := by
  induction M using Finset.induction_on with
  | empty => intro _ _; simpa using hL
  | @insert e M he ih =>
    intro hd hM
    rw [insert_union]
    have hd' := disjoint_insert_right.1 hd
    obtain ⟨v, hv, h⟩ := hins G w t ht hw (M ∪ L) e (by simp [he, hd'.1])
      (hM e (mem_insert_self _ _)).1 (hM e (mem_insert_self _ _)).2
    rw [h]
    exact (ih hd'.2 fun g hg => hM g (mem_insert_of_mem hg)).add_edges hv

/-- The table of the rest is good. -/
theorem good_rest (hun : tabOn_union_st.{u, v}) (hins : tabOn_insert_st.{u, v}) (hpc : tabOn_piece_st.{u, v})
    (hp : pieces_st) (hi : isolated_st.{u, v}) (hgl : glue_st) (hw : ∀ g, 0 ≤ w g)
    {t : Fin 4 → V} (ht : Function.Injective t) (T : Finset V) (hT : T = univ.image t)
    (hc : ∀ x ∉ T, (∀ a ∈ T, AdjacentTo G w T x a) → (component G w T x).ncard ≤ 3)
    (L : Finset E) (hL : ∀ g ∉ L, G.src g ∈ T ∧ G.dst g ∈ T) : Good (tabOn G w L t) := by
  have hcomp : ∀ s : Finset (Component G (positiveLabels G w T)),
      Good (tabOn G w (componentLabelsUnion G w T s) t) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have : componentLabelsUnion G w T ∅ = ∅ := by simp [componentLabelsUnion]
      rw [this, tabOn_empty G w ht]; exact good_one
    | @insert C s hC ih =>
      have : componentLabelsUnion G w T (insert C s) = pieceLabels G w T C ∪ componentLabelsUnion G w T s := by
        simp [componentLabelsUnion, Finset.biUnion_insert]
      rw [this, hun G w t ht _ _ (disjoint_pieceLabels_componentLabelsUnion G w T hC)
        (hT ▸ sharedEndpointsIn_pieceLabels_componentLabelsUnion G w T hC)]
      exact hgl _ _ (tabOn_nn G hw _ ht) (tabOn_nn G hw _ ht) (good_piece G w hpc hp hi hw ht T hT hc C) ih
  rw [tabOn_filter G hw]
  let M := (L.filter fun g => 0 < w g).filter fun g => G.src g ∈ T ∧ G.dst g ∈ T
  have hsplit : (L.filter fun g => 0 < w g) = M ∪ componentLabelsUnion G w T univ := by
    ext g
    simp only [M, componentLabelsUnion, mem_union, mem_filter, mem_biUnion, mem_univ, true_and, mem_pieceLabels]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases h : G.src g ∈ T ∧ G.dst g ∈ T
      · exact Or.inl ⟨⟨h1, h2⟩, h⟩
      · exact Or.inr ⟨_, h2, not_and_or.1 h, rfl⟩
    · rintro (h | ⟨C, h2, h3, _⟩)
      · exact h.1
      · refine ⟨?_, h2⟩
        by_contra h
        exact h3.elim (fun k => k (hL g h).1) (fun k => k (hL g h).2)
  rw [hsplit]
  refine good_insert_terminal G w hins hw ht _ (hcomp univ) M ?_ fun g hg => hT ▸ (mem_filter.1 hg).2
  refine disjoint_left.2 fun g hg hg' => ?_
  obtain ⟨C, _, h⟩ := mem_biUnion.1 hg
  have h3 := (mem_pieceLabels.1 h).2.1
  exact h3.elim (fun k => k (mem_filter.1 hg').2.1) (fun k => k (mem_filter.1 hg').2.2)

end Comp

/-- Theorem 1.2 from the statements of the steps. -/
theorem theorem2_of (hun : tabOn_union_st.{u, v}) (hins : tabOn_insert_st.{u, v}) (hpc : tabOn_piece_st.{u, v})
    (hp : pieces_st) (hi : isolated_st.{u, v}) (hgl : glue_st) (hnc : nc_of_good_st.{u, v}) :
    Theorem2.{u, v} := by
  intro V E _ _ G w hw e f hn hc
  refine hnc G w hw e f hn ?_
  have ht : Function.Injective ![G.src e, G.dst e, G.src f, G.dst f] := by
    rw [← List.nodup_ofFn]; simpa using hn
  have hT : ends G e f = univ.image ![G.src e, G.dst e, G.src f, G.dst f] := by
    ext y; simp [ends, Fin.exists_fin_succ, eq_comm]
  refine good_rest G w hun hins hpc hp hi hgl hw ht (ends G e f) hT hc _ fun g hg => ?_
  simp only [mem_erase, mem_univ, and_true, not_and, not_not] at hg
  by_cases h : g = f
  · subst h; simp [ends]
  · have := hg h; subst this; simp [ends]

end Three
