import Stars.Statements
import ThreeVertices.GraphInduction

/-!
# From the steps to the theorem on graphs

The table of the graph without `e` and `f` is the product of the tables of the pieces, one for each component of the graph
without the four ends, and of the edges between the ends. Every factor has a certificate, so the product has one.
-/

open KGW ForestCorrelations ForestCorrelations.Components Finset
open scoped Classical

namespace Stars
open Three
universe u v
variable {V : Type u} {E : Type v}

/-- The table without edges: one point, `R = 0`, `L = 0`. -/
theorem cert_one : Cert one := by
  refine ⟨by simp [one], Unit, inferInstance, fun _ => 1, fun _ => 0, fun _ => 0, by simp, by simp,
    fun _ => Matrix.PosSemidef.zero, ?_, ?_, ?_, ?_⟩
  · intro a; fin_cases a <;> simp [cr, one]
  · simp [det4, cr, one]
  · simp [sg, one]
  · intro E
    simp [sd, sdet, QE, det4, one]
    apply le_of_eq; ring

/-- A certificate gives a nonnegative gap. -/
theorem Cert.gap (hs : sd_nonneg_st) {T : Tab} (h : Cert T) : 0 ≤ QE 0 T := by
  obtain ⟨-, ι, _, q, R, L, hq, -, hL, -, -, -, hE⟩ := h
  exact (mul_nonneg (sq_nonneg _) (sum_nonneg fun i _ => mul_nonneg (hq i) (hs _ _ (hL i)))).trans (hE 0)

section Comp
variable [Fintype V] [Fintype E] (G : Network V E) (w : E → ℝ)

/-- The piece of one component has a certificate. -/
theorem cert_piece (hpc : tabOn_piece_st.{u, v}) (hsh : shape_st.{u, v}) (hst : star_table_st.{u, v}) (hi : isolated_st.{u, v})
    (h3 : ∀ s r, NnG s r → Cert (PT s r))
    (hs : ∀ (l : List ((Fin 4 → ℝ) × ℝ)) (q : Fin 4 → ℝ), (∀ x ∈ l, (∀ i, 0 ≤ x.1 i) ∧ 0 ≤ x.2) → (∀ i, 0 ≤ q i) → Cert (starT l q))
    (hw : ∀ g, 0 ≤ w g)
    {t : Fin 4 → V} (ht : Function.Injective t) (T : Finset V) (hT : T = univ.image t)
    (hc : ∀ x ∉ T, (∀ a ∈ T, AdjacentTo G w T x a) → ∀ g g', Inside G w T x g → Inside G w T x g' → Meet G g g')
    (C : Component G (positiveLabels G w T)) : Cert (tabOn G w (pieceLabels G w T C) t) := by
  by_cases hne : pieceLabels G w T C = ∅
  · rw [hne, tabOn_empty G w ht]; exact cert_one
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
  have hdisj : Disjoint I (univ.image t) := disjoint_left.2 fun y hy hy' => (mem_filter.1 hy).2.1 (hT ▸ hy')
  have hlab : ∀ g ∈ pieceLabels G w T C, (G.src g ∈ I ∨ G.dst g ∈ I) ∧ G.src g ∈ I ∪ univ.image t ∧
      G.dst g ∈ I ∪ univ.image t := by
    intro g hg
    obtain ⟨hgw, hgn, hgC⟩ := mem_pieceLabels.1 hg
    have h1 : ∀ y, Glue.Endpoint G g y → y ∈ I ∪ univ.image t := by
      intro y hy
      by_cases hyT : y ∈ T
      · exact mem_union_right _ (hT ▸ hyT)
      · exact mem_union_left _ (hends g hg y hy hyT)
    exact ⟨hgn.imp (hends g hg _ (hsrc g)) (hends g hg _ (hdst g)), h1 _ (hsrc g), h1 _ (hdst g)⟩
  by_cases hall : ∀ i, ∃ g ∈ pieceLabels G w T C, Glue.Endpoint G g (t i)
  · have hadj : ∀ a ∈ T, AdjacentTo G w T x a := by
      intro a ha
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
    rcases hsh G w T x hxT (hc x hxT hadj) with hcard | ⟨c, hcC, hstar⟩
    · have hcard : I.card ≤ 3 := by rwa [← hI, Set.ncard_coe_finset] at hcard
      obtain ⟨s, r, hn, he⟩ := hpc G w t ht hw (pieceLabels G w T C) I hcard hdisj hlab
      rw [he]; exact h3 s r hn
    · obtain ⟨l, q, hl, hq, he⟩ := hst G w t ht hw (pieceLabels G w T C) I c (by rw [← mem_coe, hI]; exact hcC) hdisj hlab
        (fun g hg h1 h2 => hstar g ⟨(mem_pieceLabels.1 hg).1, by rw [← hI]; exact mem_coe.2 h1, by rw [← hI]; exact mem_coe.2 h2⟩)
      rw [he]; exact hs l q hl hq
  · push Not at hall
    obtain ⟨i, hi'⟩ := hall
    refine hi G w t ht hw _ i fun g hg => ?_
    have := hi' g hg
    unfold Glue.Endpoint at this
    exact not_or.1 this

/-- The labels between terminals can be added one by one: each of them misses two terminals. -/
theorem cert_insert_terminal (hun : tabOn_union_st.{u, v}) (hi : isolated_st.{u, v}) (hgl : glue_st) (hw : ∀ g, 0 ≤ w g)
    {t : Fin 4 → V} (ht : Function.Injective t) (L : Finset E) (hL : Cert (tabOn G w L t)) (M : Finset E) :
    Disjoint L M → (∀ g ∈ M, G.src g ∈ univ.image t ∧ G.dst g ∈ univ.image t) → Cert (tabOn G w (M ∪ L) t) := by
  induction M using Finset.induction_on with
  | empty => intro _ _; simpa using hL
  | @insert e M he ih =>
    intro hd hM
    have hd' := disjoint_insert_right.1 hd
    have hs : insert e M ∪ L = {e} ∪ (M ∪ L) := by rw [insert_union]; rfl
    have he2 : e ∉ M ∪ L := by simp [he, hd'.1]
    obtain ⟨h1, h2⟩ := hM e (mem_insert_self _ _)
    rw [hs, hun G w t ht {e} (M ∪ L) (disjoint_singleton_left.2 he2) ?_]
    · refine hgl _ _ ?_ (ih hd'.2 fun g hg => hM g (mem_insert_of_mem hg))
      obtain ⟨i, _, hi1⟩ := mem_image.1 h1
      obtain ⟨j, _, hj1⟩ := mem_image.1 h2
      obtain ⟨k, hk1, hk2⟩ : ∃ k : Fin 4, k ≠ i ∧ k ≠ j := by
        have : ∀ i j : Fin 4, ∃ k : Fin 4, k ≠ i ∧ k ≠ j := by decide
        exact this i j
      refine hi G w t ht hw _ k fun g hg => ?_
      rw [mem_singleton.1 hg, ← hi1, ← hj1]
      exact ⟨fun h => hk1 (ht h).symm, fun h => hk2 (ht h).symm⟩
    · intro g hg g' _ y hy _
      rw [mem_singleton.1 hg] at hy
      unfold Glue.Endpoint at hy
      rcases hy with h | h
      · exact h ▸ h1
      · exact h ▸ h2

/-- The table of the rest has a certificate. -/
theorem cert_rest (hun : tabOn_union_st.{u, v}) (hpc : tabOn_piece_st.{u, v}) (hsh : shape_st.{u, v})
    (hst : star_table_st.{u, v}) (hi : isolated_st.{u, v}) (h3 : ∀ s r, NnG s r → Cert (PT s r))
    (hs : ∀ (l : List ((Fin 4 → ℝ) × ℝ)) (q : Fin 4 → ℝ), (∀ x ∈ l, (∀ i, 0 ≤ x.1 i) ∧ 0 ≤ x.2) → (∀ i, 0 ≤ q i) → Cert (starT l q))
    (hgl : glue_st) (hw : ∀ g, 0 ≤ w g) {t : Fin 4 → V} (ht : Function.Injective t) (T : Finset V) (hT : T = univ.image t)
    (hc : ∀ x ∉ T, (∀ a ∈ T, AdjacentTo G w T x a) → ∀ g g', Inside G w T x g → Inside G w T x g' → Meet G g g')
    (L : Finset E) (hL : ∀ g ∉ L, G.src g ∈ T ∧ G.dst g ∈ T) : Cert (tabOn G w L t) := by
  have hcomp : ∀ s : Finset (Component G (positiveLabels G w T)),
      Cert (tabOn G w (componentLabelsUnion G w T s) t) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have : componentLabelsUnion G w T ∅ = ∅ := by simp [componentLabelsUnion]
      rw [this, tabOn_empty G w ht]; exact cert_one
    | @insert C s hC ih =>
      have : componentLabelsUnion G w T (insert C s) = pieceLabels G w T C ∪ componentLabelsUnion G w T s := by
        simp [componentLabelsUnion, Finset.biUnion_insert]
      rw [this, hun G w t ht _ _ (disjoint_pieceLabels_componentLabelsUnion G w T hC)
        (hT ▸ sharedEndpointsIn_pieceLabels_componentLabelsUnion G w T hC)]
      exact hgl _ _ (cert_piece G w hpc hsh hst hi h3 hs hw ht T hT hc C) ih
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
  refine cert_insert_terminal G w hun hi hgl hw ht _ (hcomp univ) M ?_ fun g hg => hT ▸ (mem_filter.1 hg).2
  refine disjoint_left.2 fun g hg hg' => ?_
  obtain ⟨C, _, h⟩ := mem_biUnion.1 hg
  have h3 := (mem_pieceLabels.1 h).2.1
  exact h3.elim (fun k => k (mem_filter.1 hg').2.1) (fun k => k (mem_filter.1 hg').2.2)

end Comp

/-- The base identities for any number of leaves. -/
theorem base_all (h0 : base0_st) (h1 : base1_st) (h2 : base2_st) (h3 : base3_st) (h4 : base4_st) :
    ∀ ps : List (Fin 4 → ℝ), (∀ p ∈ ps, ∀ i, 0 ≤ p i) → BaseAt ps
  | [], _ => h0
  | [p], h => h1 p (h p (by simp))
  | [p₁, p₂], h => h2 p₁ p₂ (h _ (by simp)) (h _ (by simp))
  | [p₁, p₂, p₃], h => h3 p₁ p₂ p₃ (h _ (by simp)) (h _ (by simp)) (h _ (by simp))
  | p₁ :: p₂ :: p₃ :: p₄ :: ps, h => h4 _ (by simp) h

/-- **The star theorem from the steps.** The hypotheses `hun`, `hpc` are proved in `ThreeVertices/Graphs`. -/
theorem main_of
    -- tables of unions and of pieces with at most three inner vertices
    (hun : tabOn_union_st.{u, v}) (hpc : tabOn_piece_st.{u, v})
    -- graphs
    (hsh : shape_st.{u, v}) (hst : star_table_st.{u, v}) (hi : isolated_st.{u, v}) (hnc : nc_st.{u, v})
    -- certificates
    (hsd : sd_nonneg_st) (hgl : glue_st) (hlo : lower_st)
    -- the star formula
    (hv : vertex_st) (hq : quad_st) (hh : hub_add_st) (h0 : base0_st) (h1 : base1_st) (h2 : base2_st) (h3 : base3_st)
    (h4 : base4_st) (hind : induction_st)
    -- pieces
    (hsc : star_cert_st) (htc : three_cert_st) : StarTheorem.{u, v} := by
  have hf : formula_st := hind hv hq hh (base_all h0 h1 h2 h3 h4)
  intro V E _ _ G w hw e f hn hc
  have ht : Function.Injective ![G.src e, G.dst e, G.src f, G.dst f] := by
    rw [← List.nodup_ofFn]; simpa using hn
  have hT : ends G e f = univ.image ![G.src e, G.dst e, G.src f, G.dst f] := by
    ext y; simp [ends, Fin.exists_fin_succ, eq_comm]
  refine hnc G w hw e f hn (Cert.gap hsd ?_)
  refine cert_rest G w hun hpc hsh hst hi (htc hf) (hsc hf hlo) hgl hw ht (ends G e f) hT hc _ fun g hg => ?_
  simp only [mem_erase, mem_univ, and_true, not_and, not_not] at hg
  by_cases h : g = f
  · subst h; simp [ends]
  · have := hg h; subst this; simp [ends]

end Stars
