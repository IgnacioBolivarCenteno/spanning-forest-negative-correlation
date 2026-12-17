import Mathlib

/-!
# Negative correlation of edges in the weighted random spanning forest

Conjecture (Grimmett-Winkler, Kahn, Pemantle, Semple-Welsh; Conjecture 1.1 of Purbhoo,
arXiv:2612.21051). For a finite simple graph `G` with edge weights `w ≥ 0`, let
`Z(w) = ∑_{K forest} ∏_{g ∈ K} w g`. For distinct edges `e, f`,
`(∂_e Z) (∂_f Z) ≥ Z · ∂_e ∂_f Z` at every `w ≥ 0`.

`Z` is multi-affine, so its partial derivatives are again sums over forests:
`∂_S Z = ∑_{K forest, S ⊆ K} ∏_{g ∈ K \ S} w g`. This file uses that closed form, `Zd G w S`,
so no polynomial ring or calculus is needed.
-/

open Finset

namespace USF

variable {V : Type} [Fintype V] [DecidableEq V]

set_option linter.unusedSectionVars false

/-- `K` is a forest of `G`: a set of edges of `G` whose graph (on all of `V`) has no cycle. -/
def IsForest (G : SimpleGraph V) [DecidableRel G.Adj] (K : Finset (Sym2 V)) : Prop :=
  K ⊆ G.edgeFinset ∧ (SimpleGraph.fromEdgeSet (K : Set (Sym2 V))).IsAcyclic

/-- The finite set of all spanning forests of `G`, each given by its edge set. -/
noncomputable def forests (G : SimpleGraph V) [DecidableRel G.Adj] : Finset (Finset (Sym2 V)) := by
  classical
  exact G.edgeFinset.powerset.filter (fun K => (SimpleGraph.fromEdgeSet (K : Set (Sym2 V))).IsAcyclic)

theorem mem_forests (G : SimpleGraph V) [DecidableRel G.Adj] (K : Finset (Sym2 V)) :
    K ∈ forests G ↔ IsForest G K := by
  classical
  unfold forests IsForest
  simp [Finset.mem_filter, Finset.mem_powerset]

/-- `Zd G w S = ∂_S Z`: the partial derivative of the forest polynomial in the variables of the
edge set `S`, evaluated at the weights `w`. `Zd G w ∅ = Z`. -/
noncomputable def Zd (G : SimpleGraph V) [DecidableRel G.Adj] (w : Sym2 V → ℝ)
    (S : Finset (Sym2 V)) : ℝ := by
  classical
  exact ∑ K ∈ (forests G).filter (fun K => S ⊆ K), ∏ g ∈ K \ S, w g

/-- `Zw G w S = ∑_{K forest, S ⊆ K} ∏_{g ∈ K} w g`: the unnormalised probability that the
random forest contains every edge of `S`. `Zw G w ∅ = Z`. -/
noncomputable def Zw (G : SimpleGraph V) [DecidableRel G.Adj] (w : Sym2 V → ℝ)
    (S : Finset (Sym2 V)) : ℝ := by
  classical
  exact ∑ K ∈ (forests G).filter (fun K => S ⊆ K), ∏ g ∈ K, w g

/-- The conjecture, for all finite simple graphs, all nonnegative real weights and all pairs of
distinct edges: the Rayleigh difference `∂_e Z ∂_f Z - Z ∂_e ∂_f Z` is nonnegative. -/
def Conjecture : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : Sym2 V → ℝ), (∀ g, 0 ≤ w g) →
    ∀ e f : Sym2 V, e ∈ G.edgeFinset → f ∈ G.edgeFinset → e ≠ f →
      Zd G w ∅ * Zd G w {e, f} ≤ Zd G w {e} * Zd G w {f}

/-- Probabilistic form: `P(e ∈ K, f ∈ K) ≤ P(e ∈ K) P(f ∈ K)`, written without division
(`P(S ⊆ K) = Zw G w S / Zw G w ∅`). -/
def ConjectureProb : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : Sym2 V → ℝ), (∀ g, 0 ≤ w g) →
    ∀ e f : Sym2 V, e ∈ G.edgeFinset → f ∈ G.edgeFinset → e ≠ f →
      Zw G w ∅ * Zw G w {e, f} ≤ Zw G w {e} * Zw G w {f}

/-! ## Sanity lemmas -/

section sanity

variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem empty_mem_forests : (∅ : Finset (Sym2 V)) ∈ forests G := by
  rw [mem_forests]
  refine ⟨Finset.empty_subset _, ?_⟩
  simp

theorem Zd_empty_eq_Zw (w : Sym2 V → ℝ) : Zd G w ∅ = Zw G w ∅ := by
  classical
  unfold Zd Zw
  simp

/-- The partition function is at least 1 (the empty forest contributes 1). -/
theorem one_le_Z (w : Sym2 V → ℝ) (hw : ∀ g, 0 ≤ w g) : 1 ≤ Zd G w ∅ := by
  classical
  unfold Zd
  simp only [Finset.empty_subset, Finset.filter_true_of_mem, implies_true, Finset.sdiff_empty]
  have h0 := empty_mem_forests G
  rw [← Finset.add_sum_erase _ _ h0]
  simp only [Finset.prod_empty, le_add_iff_nonneg_right]
  exact Finset.sum_nonneg fun K _ => Finset.prod_nonneg fun g _ => hw g

theorem Zd_nonneg (w : Sym2 V → ℝ) (hw : ∀ g, 0 ≤ w g) (S : Finset (Sym2 V)) :
    0 ≤ Zd G w S := by
  classical
  unfold Zd
  exact Finset.sum_nonneg fun K _ => Finset.prod_nonneg fun g _ => hw g

/-- A forest only uses edges of `G`, so `∂_S Z = 0` when `S` contains a non-edge. -/
theorem Zd_eq_zero_of_not_subset (w : Sym2 V → ℝ) (S : Finset (Sym2 V))
    (hS : ¬ S ⊆ G.edgeFinset) : Zd G w S = 0 := by
  classical
  unfold Zd
  apply Finset.sum_eq_zero
  intro K hK
  exfalso
  rw [Finset.mem_filter, mem_forests] at hK
  exact hS (hK.2.trans hK.1.1)

/-- `∏_{K} w = (∏_S w) (∏_{K \ S} w)`, hence `Zw G w S = (∏_{g ∈ S} w g) · ∂_S Z`. -/
theorem Zw_eq_prod_mul_Zd (w : Sym2 V → ℝ) (S : Finset (Sym2 V)) :
    Zw G w S = (∏ g ∈ S, w g) * Zd G w S := by
  classical
  unfold Zw Zd
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun K hK => ?_
  rw [Finset.mem_filter] at hK
  rw [← Finset.prod_sdiff hK.2, mul_comm]

/-- The Rayleigh form implies the probabilistic form. -/
theorem conjectureProb_of_conjecture (h : Conjecture) : ConjectureProb := by
  intro V _ _ G _ w hw e f he hf hef
  have key := h V G w hw e f he hf hef
  rw [Zw_eq_prod_mul_Zd G w ∅, Zw_eq_prod_mul_Zd G w {e, f}, Zw_eq_prod_mul_Zd G w {e},
    Zw_eq_prod_mul_Zd G w {f}]
  rw [Finset.prod_pair hef]
  simp only [Finset.prod_empty, Finset.prod_singleton, one_mul]
  have hwe := hw e
  have hwf := hw f
  have : w e * w f * (Zd G w ∅ * Zd G w {e, f}) ≤ w e * w f * (Zd G w {e} * Zd G w {f}) :=
    mul_le_mul_of_nonneg_left key (mul_nonneg hwe hwf)
  linarith [this]

end sanity

/-! ## Refutation interface -/

/-- One finite weighted graph violating the inequality refutes the conjecture. -/
theorem not_conjecture_of_counterexample {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : Sym2 V → ℝ) (hw : ∀ g, 0 ≤ w g)
    (e f : Sym2 V) (he : e ∈ G.edgeFinset) (hf : f ∈ G.edgeFinset) (hef : e ≠ f)
    (hbad : Zd G w {e} * Zd G w {f} < Zd G w ∅ * Zd G w {e, f}) : ¬ Conjecture := by
  intro h
  have := h V G w hw e f he hf hef
  linarith

/-! ## Sanity: the inequality is an equality on a graph that is itself a forest

Then every edge subset is a forest, `Z = ∏ (1 + w g)`, and the Rayleigh difference vanishes
identically (two events in a product measure). This checks that `Zd` really is the derivative. -/

section acyclic

variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem forests_eq_powerset_of_isAcyclic (hG : G.IsAcyclic) :
    forests G = G.edgeFinset.powerset := by
  ext K
  rw [mem_forests, Finset.mem_powerset]
  refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
  have hle : SimpleGraph.fromEdgeSet (K : Set (Sym2 V)) ≤ G := by
    have : SimpleGraph.fromEdgeSet (K : Set (Sym2 V)) ≤ SimpleGraph.fromEdgeSet G.edgeSet :=
      SimpleGraph.fromEdgeSet_mono (by
        intro x hx
        have := h hx
        simpa using this)
    simpa [SimpleGraph.fromEdgeSet_edgeSet] using this
  exact hG.anti hle

theorem Zd_of_isAcyclic (hG : G.IsAcyclic) (w : Sym2 V → ℝ) (S : Finset (Sym2 V))
    (hS : S ⊆ G.edgeFinset) : Zd G w S = ∏ g ∈ G.edgeFinset \ S, (1 + w g) := by
  classical
  unfold Zd
  rw [forests_eq_powerset_of_isAcyclic G hG, Finset.prod_one_add]
  refine Finset.sum_nbij' (fun K => K \ S) (fun T => T ∪ S) ?_ ?_ ?_ ?_ ?_
  · intro K hK
    simp only [Finset.mem_filter, Finset.mem_powerset] at hK
    simp only [Finset.mem_powerset]
    exact Finset.sdiff_subset_sdiff hK.1 le_rfl
  · intro T hT
    simp only [Finset.mem_powerset] at hT
    simp only [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨Finset.union_subset (hT.trans Finset.sdiff_subset) hS, Finset.subset_union_right⟩
  · intro K hK
    simp only [Finset.mem_filter, Finset.mem_powerset] at hK
    exact Finset.sdiff_union_of_subset hK.2
  · intro T hT
    simp only [Finset.mem_powerset] at hT
    have hdisj : Disjoint T S := Finset.disjoint_of_subset_left hT Finset.sdiff_disjoint
    exact Finset.union_sdiff_cancel_right hdisj
  · intro K _
    rfl

/-- On a forest `G` the conjectured inequality holds with equality. -/
theorem rayleigh_eq_of_isAcyclic (hG : G.IsAcyclic) (w : Sym2 V → ℝ) (e f : Sym2 V)
    (he : e ∈ G.edgeFinset) (hf : f ∈ G.edgeFinset) (hef : e ≠ f) :
    Zd G w ∅ * Zd G w {e, f} = Zd G w {e} * Zd G w {f} := by
  classical
  have hS2 : ({e, f} : Finset (Sym2 V)) ⊆ G.edgeFinset := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  rw [Zd_of_isAcyclic G hG w ∅ (Finset.empty_subset _), Zd_of_isAcyclic G hG w _ hS2,
    Zd_of_isAcyclic G hG w {e} (Finset.singleton_subset_iff.2 he),
    Zd_of_isAcyclic G hG w {f} (Finset.singleton_subset_iff.2 hf)]
  set R := G.edgeFinset \ {e, f} with hR
  have heR : e ∉ R := by simp [hR]
  have hfR : f ∉ R := by simp [hR]
  have h1 : G.edgeFinset \ ∅ = insert e (insert f R) := by
    ext x
    simp only [Finset.sdiff_empty, Finset.mem_insert, hR, Finset.mem_sdiff,
      Finset.mem_singleton]
    constructor
    · intro hx
      by_cases h1 : x = e
      · exact Or.inl h1
      · by_cases h2 : x = f
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr ⟨hx, by tauto⟩)
    · rintro (rfl | rfl | ⟨hx, _⟩) <;> assumption
  have h2 : G.edgeFinset \ {e} = insert f R := by
    ext x
    simp only [Finset.mem_insert, hR, Finset.mem_sdiff, Finset.mem_singleton]
    constructor
    · rintro ⟨hx, hxe⟩
      by_cases h2 : x = f
      · exact Or.inl h2
      · exact Or.inr ⟨hx, by tauto⟩
    · rintro (rfl | ⟨hx, hx2⟩)
      · exact ⟨hf, fun h => hef h.symm⟩
      · exact ⟨hx, fun h => hx2 (Or.inl h)⟩
  have h3 : G.edgeFinset \ {f} = insert e R := by
    ext x
    simp only [Finset.mem_insert, hR, Finset.mem_sdiff, Finset.mem_singleton]
    constructor
    · rintro ⟨hx, hxf⟩
      by_cases h2 : x = e
      · exact Or.inl h2
      · exact Or.inr ⟨hx, by tauto⟩
    · rintro (rfl | ⟨hx, hx2⟩)
      · exact ⟨he, hef⟩
      · exact ⟨hx, fun h => hx2 (Or.inr h)⟩
  have hfe : f ∉ insert e R := by
    simp only [Finset.mem_insert, not_or]
    exact ⟨fun h => hef h.symm, hfR⟩
  rw [h1, h2, h3, Finset.prod_insert (by simp [heR, hef]), Finset.prod_insert hfR,
    Finset.prod_insert heR]
  ring

end acyclic

/-! ## Sanity: acyclicity really bites (the triangle is not a forest) -/

theorem triangle_not_forest :
    ¬ IsForest (⊤ : SimpleGraph (Fin 3)) (⊤ : SimpleGraph (Fin 3)).edgeFinset := by
  rintro ⟨-, h⟩
  have hG : SimpleGraph.fromEdgeSet
      (((⊤ : SimpleGraph (Fin 3)).edgeFinset : Finset (Sym2 (Fin 3))) : Set (Sym2 (Fin 3))) =
      (⊤ : SimpleGraph (Fin 3)) := by
    rw [SimpleGraph.coe_edgeFinset, SimpleGraph.fromEdgeSet_edgeSet]
  rw [hG] at h
  obtain ⟨v, c, hc⟩ := SimpleGraph.exists_isCycle_of_card_le (G := (⊤ : SimpleGraph (Fin 3)))
    (by
      rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset,
        SimpleGraph.card_edgeFinset_top_eq_card_choose_two]
      simp)
  exact SimpleGraph.isAcyclic_iff_forall_not_isCycle.mp h c hc

/-! ## Certificates: computing `Zd` from an explicit list of forests -/

/-- Adding an edge between two vertices in different trees keeps a forest. Repeated use proves
`IsForest` for any explicit edge set, edge by edge. -/
theorem isForest_insert (G : SimpleGraph V) [DecidableRel G.Adj] {K : Finset (Sym2 V)} {u v : V}
    (hK : IsForest G K) (huv : G.Adj u v)
    (hnr : ¬ (SimpleGraph.fromEdgeSet (K : Set (Sym2 V))).Reachable u v) :
    IsForest G (insert s(u, v) K) := by
  refine ⟨?_, ?_⟩
  · intro x hx
    rw [Finset.mem_insert] at hx
    rcases hx with rfl | hx
    · simpa using huv
    · exact hK.1 hx
  · have : SimpleGraph.fromEdgeSet ((insert s(u, v) K : Finset (Sym2 V)) : Set (Sym2 V)) =
        SimpleGraph.fromEdgeSet (K : Set (Sym2 V)) ⊔ SimpleGraph.edge u v := by
      rw [SimpleGraph.edge, ← SimpleGraph.fromEdgeSet_union, Finset.coe_insert, Set.insert_eq,
        Set.union_comm]
    rw [this]
    exact hK.2.sup_edge_of_not_reachable hnr

/-- If an explicit finite family `L` is exactly the set of forests of `G`, then `Zd` is the
corresponding finite sum over `L` (which `norm_num`/`decide` can then evaluate). -/
theorem Zd_eq_of_certificate (G : SimpleGraph V) [DecidableRel G.Adj]
    (L : Finset (Finset (Sym2 V))) (hL : ∀ K, K ∈ L ↔ IsForest G K) (w : Sym2 V → ℝ)
    (S : Finset (Sym2 V)) :
    Zd G w S = ∑ K ∈ L.filter (fun K => S ⊆ K), ∏ g ∈ K \ S, w g := by
  classical
  have : forests G = L := by
    ext K
    rw [mem_forests, hL]
  unfold Zd
  rw [this]

/-- Refutation from a certificate: a finite weighted graph, an exact list of its forests, and a
violated inequality between the four finite sums over that list. -/
theorem not_conjecture_of_certificate (G : SimpleGraph V) [DecidableRel G.Adj]
    (L : Finset (Finset (Sym2 V))) (hL : ∀ K, K ∈ L ↔ IsForest G K)
    (w : Sym2 V → ℝ) (hw : ∀ g, 0 ≤ w g)
    (e f : Sym2 V) (he : e ∈ G.edgeFinset) (hf : f ∈ G.edgeFinset) (hef : e ≠ f)
    (hbad : (∑ K ∈ L.filter (fun K => {e} ⊆ K), ∏ g ∈ K \ {e}, w g) *
            (∑ K ∈ L.filter (fun K => {f} ⊆ K), ∏ g ∈ K \ {f}, w g) <
            (∑ K ∈ L.filter (fun K => (∅ : Finset (Sym2 V)) ⊆ K), ∏ g ∈ K \ ∅, w g) *
            (∑ K ∈ L.filter (fun K => {e, f} ⊆ K), ∏ g ∈ K \ {e, f}, w g)) :
    ¬ Conjecture := by
  apply not_conjecture_of_counterexample G w hw e f he hf hef
  simpa only [Zd_eq_of_certificate G L hL w] using hbad

end USF

#print axioms USF.mem_forests
#print axioms USF.one_le_Z
#print axioms USF.Zd_nonneg
#print axioms USF.Zd_eq_zero_of_not_subset
#print axioms USF.Zw_eq_prod_mul_Zd
#print axioms USF.conjectureProb_of_conjecture
#print axioms USF.not_conjecture_of_counterexample
#print axioms USF.forests_eq_powerset_of_isAcyclic
#print axioms USF.Zd_of_isAcyclic
#print axioms USF.rayleigh_eq_of_isAcyclic
#print axioms USF.triangle_not_forest
#print axioms USF.isForest_insert
#print axioms USF.Zd_eq_of_certificate
#print axioms USF.not_conjecture_of_certificate
