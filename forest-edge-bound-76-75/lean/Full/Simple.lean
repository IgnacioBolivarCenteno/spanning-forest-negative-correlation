import Mathlib
import Statement
import Full.Bound7675

/-!
# The 76/75 bound for `Zd` of `Statement.lean` (simple graphs, unconditional)

A finite simple graph `G` becomes a network of forest-correlations whose labels are the edges of
`G` (`toNet G`, ends chosen by `Quot.out`). Its forests are exactly the acyclic edge sets of `G`
(`isForest_iff`), so `Zw` of `Statement.lean` is the forest mass (`Zw_eq_mass`) and the
probability bound `edge_bound_7675` gives `Zw ∅ Zw {e,f} ≤ (76/75) Zw {e} Zw {f}`. Dividing by
`w e w f` gives the `Zd` form when both weights are positive; the zero-weight cases follow by
continuity, all four `Zd` being polynomials in the weights.
-/

open Finset Function ForestCorrelations

namespace Full

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

set_option linter.unusedSectionVars false

/-- The edges of `G`, used as labels. -/
abbrev EL := {g : Sym2 V // g ∈ G.edgeFinset}

theorem out_mk (g : Sym2 V) : s((Quot.out g).1, (Quot.out g).2) = g := by
  conv_rhs => rw [← Quot.out_eq g]

/-- `G` as a network: each edge with its ends in the order chosen by `Quot.out`. -/
noncomputable def toNet : Network V (EL G) where
  src g := (Quot.out g.val).1
  dst g := (Quot.out g.val).2
  loopless g := by
    intro h
    have hg := G.not_isDiag_of_mem_edgeSet (SimpleGraph.mem_edgeFinset.1 g.2)
    apply hg
    rw [← out_mk g.val, h]
    exact Sym2.mk_isDiag_iff.2 rfl

theorem link_iff (g : EL G) (x y : V) : Link (toNet G) g x y ↔ g.val = s(x, y) := by
  rw [← out_mk g.val]
  simp only [Link, toNet, Sym2.eq_iff]

/-- The edge set of a set of labels. -/
def emb (F : Finset (EL G)) : Finset (Sym2 V) := F.map (Embedding.subtype _)

theorem mem_emb (F : Finset (EL G)) (x : Sym2 V) : x ∈ emb G F ↔ ∃ h : x ∈ G.edgeFinset, ⟨x, h⟩ ∈ F := by
  simp [emb]

theorem conn_iff (F : Finset (EL G)) (x y : V) :
    Conn (toNet G) F x y ↔ (SimpleGraph.fromEdgeSet (emb G F : Set (Sym2 V))).Reachable x y := by
  constructor
  · intro h
    induction h with
    | rel a b hab =>
      obtain ⟨g, hg, hl⟩ := hab
      by_cases hne : a = b
      · subst hne; exact SimpleGraph.Reachable.refl _
      · apply SimpleGraph.Adj.reachable
        rw [SimpleGraph.fromEdgeSet_adj]
        refine ⟨?_, hne⟩
        rw [Finset.mem_coe, mem_emb]
        rw [link_iff] at hl
        exact ⟨hl ▸ g.2, by simpa [← hl] using hg⟩
    | refl a => exact SimpleGraph.Reachable.refl _
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih1 ih2 => exact ih1.trans ih2
  · intro h
    rw [SimpleGraph.reachable_iff_reflTransGen] at h
    induction h with
    | refl => exact Relation.EqvGen.refl _
    | tail _ hbc ih =>
      apply ih.trans _ _ _ (Relation.EqvGen.rel _ _ _)
      rw [SimpleGraph.fromEdgeSet_adj, Finset.mem_coe, mem_emb] at hbc
      obtain ⟨⟨hmem, hF⟩, _⟩ := hbc
      exact ⟨_, hF, (link_iff G _ _ _).2 rfl⟩

theorem emb_erase [DecidableEq (EL G)] (F : Finset (EL G)) (g : EL G) :
    ((emb G (F.erase g) : Finset (Sym2 V)) : Set (Sym2 V)) =
      (emb G F : Set (Sym2 V)) \ {g.val} := by
  ext x
  simp only [Finset.mem_coe, mem_emb, Finset.mem_erase, Set.mem_diff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨h, hne, hF⟩
    exact ⟨⟨h, hF⟩, fun hx => hne (Subtype.ext hx)⟩
  · rintro ⟨⟨h, hF⟩, hne⟩
    exact ⟨h, fun hx => hne (congrArg Subtype.val hx), hF⟩

theorem deleteEdges_emb [DecidableEq (EL G)] (F : Finset (EL G)) (g : EL G) :
    (SimpleGraph.fromEdgeSet (emb G F : Set (Sym2 V))).deleteEdges {g.val} =
      SimpleGraph.fromEdgeSet (emb G (F.erase g) : Set (Sym2 V)) := by
  rw [emb_erase, SimpleGraph.fromEdgeSet_sdiff, SimpleGraph.deleteEdges]

/-- The forests of the network are the acyclic edge sets. -/
theorem isForest_iff (F : Finset (EL G)) :
    IsForest (toNet G) F ↔ (SimpleGraph.fromEdgeSet (emb G F : Set (Sym2 V))).IsAcyclic := by
  rw [SimpleGraph.isAcyclic_iff_forall_isBridge]
  constructor
  · intro hF e he
    rw [SimpleGraph.edgeSet_fromEdgeSet] at he
    obtain ⟨heK, _⟩ := he
    rw [Finset.mem_coe, mem_emb] at heK
    obtain ⟨hmem, hgF⟩ := heK
    have hb := hF ⟨e, hmem⟩ hgF
    rw [conn_iff] at hb
    have he' : e = s((toNet G).src ⟨e, hmem⟩, (toNet G).dst ⟨e, hmem⟩) := (out_mk e).symm
    rw [he', SimpleGraph.isBridge_iff, ← he']
    have hd := deleteEdges_emb G F ⟨e, hmem⟩
    simp only at hd
    rw [hd]
    convert hb
  · intro h g hg
    rw [conn_iff, ← deleteEdges_emb]
    have hmem : g.val ∈ (SimpleGraph.fromEdgeSet (emb G F : Set (Sym2 V))).edgeSet := by
      rw [SimpleGraph.edgeSet_fromEdgeSet]
      refine ⟨?_, G.not_isDiag_of_mem_edgeSet (SimpleGraph.mem_edgeFinset.1 g.2)⟩
      rw [Finset.mem_coe, mem_emb]
      exact ⟨g.2, hg⟩
    have hbr := h hmem
    have he' : g.val = s((toNet G).src g, (toNet G).dst g) := (out_mk g.val).symm
    rw [he', SimpleGraph.isBridge_iff, ← he'] at hbr
    exact hbr

/-- `Zw` of `Statement.lean` is the forest mass of the network. -/
theorem Zw_eq_mass (w : Sym2 V → ℝ) (S : Finset (Sym2 V)) :
    USF.Zw G w S = mass (toNet G) (fun g => w g.val) (fun F => S ⊆ emb G F) := by
  classical
  unfold USF.Zw mass
  symm
  apply Finset.sum_nbij' (emb G) (fun K : Finset (Sym2 V) => K.subtype (· ∈ G.edgeFinset))
  · intro F hF
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and] at hF
    rw [Finset.mem_filter, USF.mem_forests]
    refine ⟨⟨?_, (isForest_iff G F).1 hF.1⟩, hF.2⟩
    intro x hx
    obtain ⟨h, _⟩ := (mem_emb G F x).1 hx
    exact h
  · intro K hK
    rw [Finset.mem_filter, USF.mem_forests] at hK
    have hKe : emb G (K.subtype (· ∈ G.edgeFinset)) = K :=
      Finset.subtype_map_of_mem fun x hx => hK.1.1 hx
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and]
    rw [isForest_iff, hKe]
    exact ⟨hK.1.2, hK.2⟩
  · intro F _
    ext x
    simp [emb]
  · intro K hK
    rw [Finset.mem_filter, USF.mem_forests] at hK
    exact Finset.subtype_map_of_mem fun x hx => hK.1.1 hx
  · intro F _
    exact (Finset.prod_map F (Embedding.subtype _) w).symm

theorem mem_emb_iff (F : Finset (EL G)) {e : Sym2 V} (he : e ∈ G.edgeFinset) :
    e ∈ emb G F ↔ (⟨e, he⟩ : EL G) ∈ F := by
  rw [mem_emb]
  exact ⟨fun ⟨_, hF⟩ => hF, fun h => ⟨he, h⟩⟩

/-- The probability bound in `Zw` form. -/
theorem Zw_bound (w : Sym2 V → ℝ) (hw : ∀ g, 0 ≤ w g) (e f : Sym2 V)
    (he : e ∈ G.edgeFinset) (hf : f ∈ G.edgeFinset) (hef : e ≠ f) :
    USF.Zw G w ∅ * USF.Zw G w {e, f} ≤ (76 / 75 : ℝ) * (USF.Zw G w {e} * USF.Zw G w {f}) := by
  set w' : EL G → ℝ := fun g => w g.val
  have hne : (⟨e, he⟩ : EL G) ≠ ⟨f, hf⟩ := fun h => hef (congrArg Subtype.val h)
  have h := edge_bound_7675 (toNet G) w' (fun g => hw g.val) ⟨e, he⟩ ⟨f, hf⟩ hne
  have e0 : USF.Zw G w ∅ = mass (toNet G) w' (fun _ => True) := by
    rw [Zw_eq_mass]
    exact mass_congr _ _ _ _ fun F _ => by simp
  have e1 : USF.Zw G w {e} = mass (toNet G) w' (fun F => (⟨e, he⟩ : EL G) ∈ F) := by
    rw [Zw_eq_mass]
    exact mass_congr _ _ _ _ fun F _ => by rw [Finset.singleton_subset_iff, mem_emb_iff G F he]
  have e2 : USF.Zw G w {f} = mass (toNet G) w' (fun F => (⟨f, hf⟩ : EL G) ∈ F) := by
    rw [Zw_eq_mass]
    exact mass_congr _ _ _ _ fun F _ => by rw [Finset.singleton_subset_iff, mem_emb_iff G F hf]
  have e12 : USF.Zw G w {e, f} =
      mass (toNet G) w' (fun F => (⟨e, he⟩ : EL G) ∈ F ∧ (⟨f, hf⟩ : EL G) ∈ F) := by
    rw [Zw_eq_mass]
    exact mass_congr _ _ _ _ fun F _ => by
      rw [Finset.insert_subset_iff, Finset.singleton_subset_iff, mem_emb_iff G F he,
        mem_emb_iff G F hf]
  unfold prob at h
  rw [← e0, ← e1, ← e2, ← e12] at h
  have hZ : 0 < USF.Zw G w ∅ := by
    rw [← USF.Zd_empty_eq_Zw]
    linarith [USF.one_le_Z G w hw]
  rw [div_le_iff₀ hZ] at h
  calc USF.Zw G w ∅ * USF.Zw G w {e, f}
      ≤ USF.Zw G w ∅ * (76 / 75 * (USF.Zw G w {e} / USF.Zw G w ∅) *
          (USF.Zw G w {f} / USF.Zw G w ∅) * USF.Zw G w ∅) :=
        mul_le_mul_of_nonneg_left h hZ.le
    _ = (76 / 75 : ℝ) * (USF.Zw G w {e} * USF.Zw G w {f}) := by
        field_simp

/-- The `Zd` form when both weights are positive. -/
theorem Zd_bound_pos (w : Sym2 V → ℝ) (hw : ∀ g, 0 ≤ w g) (e f : Sym2 V)
    (he : e ∈ G.edgeFinset) (hf : f ∈ G.edgeFinset) (hef : e ≠ f)
    (hpe : 0 < w e) (hpf : 0 < w f) :
    USF.Zd G w ∅ * USF.Zd G w {e, f} ≤ (76 / 75 : ℝ) * (USF.Zd G w {e} * USF.Zd G w {f}) := by
  have h := Zw_bound G w hw e f he hf hef
  rw [USF.Zw_eq_prod_mul_Zd G w ∅, USF.Zw_eq_prod_mul_Zd G w {e, f},
    USF.Zw_eq_prod_mul_Zd G w {e}, USF.Zw_eq_prod_mul_Zd G w {f}, Finset.prod_pair hef] at h
  simp only [Finset.prod_empty, Finset.prod_singleton, one_mul] at h
  have hp : 0 < w e * w f := mul_pos hpe hpf
  have key : w e * w f * (USF.Zd G w ∅ * USF.Zd G w {e, f}) ≤
      w e * w f * ((76 / 75 : ℝ) * (USF.Zd G w {e} * USF.Zd G w {f})) := by
    calc _ = USF.Zd G w ∅ * (w e * w f * USF.Zd G w {e, f}) := by ring
      _ ≤ _ := h
      _ = _ := by ring
  exact le_of_mul_le_mul_left key hp

/-- Weights moved up by `t` on `e` and `f`. -/
noncomputable def wt (w : Sym2 V → ℝ) (e f : Sym2 V) (t : ℝ) : Sym2 V → ℝ :=
  Function.update (Function.update w e (w e + t)) f (w f + t)

theorem continuous_wt (w : Sym2 V → ℝ) (e f g : Sym2 V) : Continuous fun t => wt w e f t g := by
  simp only [wt, Function.update_apply]
  split_ifs <;> fun_prop

theorem continuous_Zd_wt (w : Sym2 V → ℝ) (e f : Sym2 V) (S : Finset (Sym2 V)) :
    Continuous fun t => USF.Zd G (wt w e f t) S := by
  unfold USF.Zd
  exact continuous_finsetSum _ fun K _ => continuous_finsetProd _ fun g _ => continuous_wt w e f g

/-- **The 76/75 bound for `Zd` of `Statement.lean`**, for every finite simple graph, all
nonnegative weights and all pairs of distinct edges, with no further hypothesis. -/
theorem bound_7675_simple (w : Sym2 V → ℝ) (hw : ∀ g, 0 ≤ w g) (e f : Sym2 V)
    (he : e ∈ G.edgeFinset) (hf : f ∈ G.edgeFinset) (hef : e ≠ f) :
    USF.Zd G w ∅ * USF.Zd G w {e, f} ≤ (76 / 75 : ℝ) * (USF.Zd G w {e} * USF.Zd G w {f}) := by
  have hnn : ∀ t, 0 ≤ t → ∀ g, 0 ≤ wt w e f t g := by
    intro t ht g
    simp only [wt, Function.update_apply]
    split_ifs <;> linarith [hw e, hw f, hw g]
  have hte : ∀ t, wt w e f t e = w e + t := by
    intro t
    simp [wt, hef]
  have htf : ∀ t, wt w e f t f = w f + t := by
    intro t
    simp [wt]
  have h0 : wt w e f 0 = w := by
    funext g
    simp only [wt, add_zero, Function.update_eq_self]
  have hpos : ∀ t ∈ Set.Ioi (0 : ℝ),
      0 ≤ (76 / 75 : ℝ) * (USF.Zd G (wt w e f t) {e} * USF.Zd G (wt w e f t) {f}) -
        USF.Zd G (wt w e f t) ∅ * USF.Zd G (wt w e f t) {e, f} := by
    intro t ht
    have ht' : 0 < t := ht
    exact sub_nonneg.2 (Zd_bound_pos G (wt w e f t) (hnn t ht'.le) e f he hf hef
      (by rw [hte]; linarith [hw e]) (by rw [htf]; linarith [hw f]))
  have hc : Continuous fun t => (76 / 75 : ℝ) *
      (USF.Zd G (wt w e f t) {e} * USF.Zd G (wt w e f t) {f}) -
        USF.Zd G (wt w e f t) ∅ * USF.Zd G (wt w e f t) {e, f} :=
    (continuous_const.mul ((continuous_Zd_wt G w e f _).mul (continuous_Zd_wt G w e f _))).sub
      ((continuous_Zd_wt G w e f _).mul (continuous_Zd_wt G w e f _))
  have ht := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have hlim := ge_of_tendsto ht (eventually_nhdsWithin_of_forall hpos)
  rw [h0] at hlim
  linarith

end Full

#print axioms Full.bound_7675_simple
