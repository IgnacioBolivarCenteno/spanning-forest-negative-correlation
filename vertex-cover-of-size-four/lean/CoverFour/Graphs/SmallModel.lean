import CoverFour.Graphs.Labellings

/-!
# The partition sums of a graph are those of the small model
-/

open ForestCorrelations Finset
open scoped Classical

namespace CoverFour
universe u v

namespace GraphModel

theorem wt_append {ι : Type*} (es es' : List (ι × ℝ)) (i : ι) : wt (es ++ es') i = wt es i + wt es' i := by
  simp [wt]
theorem wt_nonneg {ι : Type*} (es : List (ι × ℝ)) (h : ∀ e ∈ es, 0 ≤ e.2) (i : ι) : 0 ≤ wt es i := by
  refine List.sum_nonneg fun a ha => ?_
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 ha
  split_ifs
  exacts [h e he, le_rfl]
theorem wt_castSucc (es : List (Fin 4 × ℝ)) (i : Fin 4) :
    wt (es.map fun e => (e.1.castSucc, e.2)) i.castSucc = wt es i := by
  unfold wt
  rw [List.map_map]
  congr 1
  refine List.map_congr_left fun e _ => ?_
  by_cases h : e.1 = i <;> simp [h]
theorem wt_last (es : List (Fin 4 × ℝ)) : wt (es.map fun e => (e.1.castSucc, e.2)) (4 : Fin 5) = 0 := by
  refine List.sum_eq_zero fun a ha => ?_
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 ha
  obtain ⟨f, hf, rfl⟩ := List.mem_map.1 he
  exact ite_eq_right (Fin.castSucc_lt_last f.1).ne

section
variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] (w : E → ℝ) (t : Fin 4 → V) (d : V) (cov oth : E → V)

/-- The place of a cover vertex. -/
noncomputable def ix (v : V) : Fin 4 := Function.invFun t v
/-- The place among `z₁, z₂, z₃`. -/
def pr (i : Fin 4) : Fin 3 := if h : i = 0 then 0 else i.pred h
theorem zz_pr : ∀ i : Fin 4, i ≠ 0 → zz (pr i) = i.castSucc := by decide

/-- The edges inside the cover, those at the outside vertex `v`, and those at `d`. -/
noncomputable def S1 : Finset E := univ.filter fun e => (∃ i, t i = cov e) ∧ ∃ i, t i = oth e
noncomputable def Sv (v : V) : Finset E := univ.filter fun e => (∃ i, t i = cov e) ∧ oth e = v
noncomputable def SD : Finset E := univ.filter fun e => (∃ i, t i = cov e) ∧ oth e = d ∧ cov e ≠ t 0
/-- The outside vertices. -/
noncomputable def outs : List V := (univ.filter fun v => (∀ i, t i ≠ v) ∧ v ≠ d).toList

noncomputable def esG : List (Fin 4 × Fin 4 × ℝ) := (S1 t cov oth).toList.map fun e => (ix t (oth e), ix t (cov e), w e)
noncomputable def xl (v : V) : List (Fin 4 × ℝ) := (Sv t cov oth v).toList.map fun e => (ix t (cov e), w e)
noncomputable def yl : List (Fin 3 × ℝ) := (SD t d cov oth).toList.map fun e => (pr (ix t (cov e)), w e)

/-- All labels that can have a nonzero weight, in the order of the small model. -/
noncomputable def ls : List (E ⊕ V) :=
  ((S1 t cov oth).toList.map Sum.inl ++ [Sum.inr (t 1), Sum.inr (t 2), Sum.inr (t 3)]) ++
    (((outs t d).flatMap fun v => (Sv t cov oth v).toList.map Sum.inl ++ [Sum.inr v]) ++
      (SD t d cov oth).toList.map Sum.inl)

variable {t d}

omit [Fintype V] in
theorem ix_eq (ht : Function.Injective t) {v : V} (h : ∃ i, t i = v) : t (ix t v) = v := by
  obtain ⟨i, rfl⟩ := h
  rw [ix, Function.leftInverse_invFun ht i]

theorem mem_outs (v : V) : v ∈ outs t d ↔ (∀ i, t i ≠ v) ∧ v ≠ d := by simp [outs]

theorem ls_nodup (ht : Function.Injective t) (hd : ∀ i, t i ≠ d) : (ls t d cov oth).Nodup := by
  have hinl : ∀ S : Finset E, (S.toList.map (Sum.inl : E → E ⊕ V)).Nodup := fun S =>
    S.nodup_toList.map Sum.inl_injective
  unfold ls
  rw [List.nodup_append, List.nodup_append, List.nodup_append, List.nodup_flatMap]
  refine ⟨⟨hinl _, ?_, ?_⟩, ⟨⟨fun v _ => ?_, ?_⟩, hinl _, ?_⟩, ?_⟩
  · simp [ht.eq_iff]
  · intro a ha b hb; simp at ha hb; grind
  · rw [List.nodup_append]
    refine ⟨hinl _, by simp, ?_⟩
    intro a ha b hb; simp at ha hb; grind
  · refine (Finset.nodup_toList _).imp fun {a b} hab => ?_
    intro x h1 h2
    simp [Sv] at h1 h2
    grind
  · intro a ha b hb
    simp only [List.mem_flatMap, List.mem_append, List.mem_map, List.mem_singleton, Finset.mem_toList, mem_outs, Sv, SD,
      mem_filter, mem_univ, true_and] at ha hb
    grind
  · intro a ha b hb
    simp only [List.mem_flatMap, List.mem_append, List.mem_map, Finset.mem_toList, mem_outs, Sv, SD, S1,
      mem_filter, mem_univ, true_and, List.mem_cons, List.not_mem_nil, or_false] at ha hb
    grind

variable (G : Network V E)

theorem ls_zero (hC : ∀ e, (¬ ∃ i, t i = cov e) → w e = 0) (h0 : ∀ e, cov e = t 0 → oth e = d → w e = 0)
    (m : V → ℝ) (m0 : m (t 0) = 0) (md : m d = 0) : ∀ x ∉ ls t d cov oth, Sum.elim w m x = 0 := by
  intro x hx
  simp only [ls, List.mem_flatMap, List.mem_append, List.mem_map, Finset.mem_toList, mem_outs, Sv, SD, S1,
      mem_filter, mem_univ, true_and, List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
  rcases x with e | v
  · simp only [Sum.elim_inl]
    by_cases h1 : ∃ i, t i = cov e
    · by_cases h2 : ∃ i, t i = oth e
      · exact absurd ⟨e, ⟨h1, h2⟩, rfl⟩ hx.1.1
      · by_cases h3 : oth e = d
        · by_cases h4 : cov e = t 0
          · exact h0 e h4 h3
          · exact absurd ⟨e, ⟨h1, h3, h4⟩, rfl⟩ hx.2.2
        · exact absurd ⟨oth e, ⟨fun i h => h2 ⟨i, h⟩, h3⟩, Or.inl ⟨e, ⟨h1, rfl⟩, rfl⟩⟩ hx.2.1
    · exact hC e h1
  · simp only [Sum.elim_inr]
    by_cases h1 : ∃ i, t i = v
    · obtain ⟨i, rfl⟩ := h1
      fin_cases i
      · exact m0
      · exact absurd rfl hx.1.2.1
      · exact absurd rfl hx.1.2.2.1
      · exact absurd rfl hx.1.2.2.2
    · by_cases h3 : v = d
      · rw [h3, md]
      · exact absurd ⟨v, ⟨fun i h => h1 ⟨i, h⟩, h3⟩, Or.inr rfl⟩ hx.2.1

/-- The terminals `c, z₁, z₂, z₃, g` in the graph with ghost. -/
def ter (t : Fin 4 → V) : Fin 5 → Option V := Fin.snoc (α := fun _ => Option V) (fun i => some (t i)) none
omit [Fintype V] in
theorem ter_c (i : Fin 4) : ter t i.castSucc = some (t i) := Fin.snoc_castSucc (α := fun _ => Option V) _ _ _
omit [Fintype V] in
theorem ter_g : ter t 4 = none := Fin.snoc_last (α := fun _ => Option V) _ _
omit [Fintype V] in
theorem ter_inj (ht : Function.Injective t) : Function.Injective (ter t) := by
  intro a b
  refine Fin.lastCases ?_ (fun a => ?_) a <;> refine Fin.lastCases ?_ (fun b => ?_) b
  · exact fun _ => rfl
  · intro h; rw [ter_c] at h; exact absurd (ter_g.symm.trans h) (by simp)
  · intro h; rw [ter_c] at h; exact absurd (h.trans ter_g) (by simp)
  · intro h; rw [ter_c, ter_c, Option.some_inj] at h; rw [ht h]

/-- The star of an outside vertex, with its mass. -/
noncomputable def XG (m : V → ℝ) (u : Option V) : List (Fin 5 × ℝ) :=
  u.elim [] fun v => ((xl w t cov oth v).map fun e => (e.1.castSucc, e.2)) ++ [(4, m v)]

theorem ls_map (ht : Function.Injective t) (m : V → ℝ) :
    (ls t d cov oth).map (fun x => ((Sum.elim (fun e => some (oth e)) some x : Option V),
        (Sum.elim (fun e => some (cov e)) (fun _ => none) x : Option V), Sum.elim w m x)) =
    ((inner (esG w t cov oth) fun j => m (t j.succ)).map fun e => (ter t e.1, ter t e.2.1, e.2.2)) ++
      ((((outs t d).map some).flatMap fun u => (XG w cov oth (t := t) m u).map fun e => (u, ter t e.1, e.2)) ++
        (yl w t d cov oth).map fun e => (some d, ter t (zz e.1), e.2)) := by
  have hS : ∀ {e}, (∃ i, t i = cov e) → t (ix t (cov e)) = cov e := fun h => ix_eq ht h
  unfold ls
  rw [List.map_append, List.map_append, List.map_append]
  congr 1
  · unfold inner esG
    rw [List.map_append]
    congr 1
    · rw [List.map_map, List.map_map, List.map_map]
      refine List.map_congr_left fun e he => ?_
      simp only [S1, Finset.mem_toList, mem_filter, mem_univ, true_and] at he
      simp only [Function.comp, Sum.elim_inl, ter_c, ix_eq ht he.1, ix_eq ht he.2]
  congr 1
  · rw [List.map_flatMap, List.flatMap_map]
    refine List.flatMap_congr fun v _ => ?_
    simp only [XG, xl, Option.elim_some, List.map_append, List.map_map]
    congr 1
    · refine List.map_congr_left fun e he => ?_
      simp only [Sv, Finset.mem_toList, mem_filter, mem_univ, true_and] at he
      simp only [Function.comp, Sum.elim_inl, ter_c, ix_eq ht he.1, he.2]
  · unfold yl
    rw [List.map_map, List.map_map]
    refine List.map_congr_left fun e he => ?_
    simp only [SD, Finset.mem_toList, mem_filter, mem_univ, true_and] at he
    have hne : ix t (cov e) ≠ 0 := fun h => he.2.2 (by rw [← ix_eq ht he.1, h])
    simp only [Function.comp, Sum.elim_inl, zz_pr _ hne, ter_c, ix_eq ht he.1, he.2.1]

/-- The weights of the small model. -/
noncomputable def xG (u : Fin (outs t d).length) : Fin 4 → ℝ := wt (xl w t cov oth ((outs t d).get u))

theorem rest_eq (m : V → ℝ) : rest (xG w (t := t) (d := d) cov oth) ∅ (fun u => m ((outs t d).get u)) =
    ((outs t d).map some).map fun u => wt (XG w cov oth (t := t) m u) := by
  have h : ∀ v, (Fin.snoc (wt (xl w t cov oth v)) (m v) : Fin 5 → ℝ) = wt (XG w cov oth (t := t) m (some v)) := by
    intro v
    funext i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · rw [Fin.snoc_last]
      change _ = wt _ (4 : Fin 5)
      simp only [XG, Option.elim_some]
      rw [wt_append, wt_last]; simp [wt]
    · rw [Fin.snoc_castSucc]
      simp only [XG, Option.elim_some]
      rw [wt_append, wt_castSucc]
      have : (4 : Fin 5) ≠ i.castSucc := (Fin.castSucc_lt_last i).ne'
      simp [wt, this]
  have h2 : (List.finRange (outs t d).length).map (outs t d).get = outs t d := by simp
  unfold rest
  simp only [notMem_empty, not_false_eq_true, decide_true, List.filter_true]
  conv_rhs => rw [← h2]
  rw [List.map_map, List.map_map]
  exact List.map_congr_left fun u _ => h _

omit [Fintype V] [Fintype E] in
theorem evt_pk (c : V) (k : Fin 5) (F : Finset (E ⊕ V)) : evt G c d k F = pk k (Conn (ghost G) F (some c) (some d))
    (Conn (ghost G) F (some c) none) (Conn (ghost G) F (some d) none) := by
  fin_cases k <;> rfl

theorem model_core (ht : Function.Injective t) (hd : ∀ i, t i ≠ d) (hL : ∀ e, Link G e (oth e) (cov e))
    (hC : ∀ e, (¬ ∃ i, t i = cov e) → w e = 0) (h0 : ∀ e, cov e = t 0 → oth e = d → w e = 0)
    (m : V → ℝ) (m0 : m (t 0) = 0) (md : m d = 0) :
    PG G w (t 0) d m = PE (esG w t cov oth) (xG w (t := t) (d := d) cov oth) (wt (yl w t d cov oth))
      (fun j => m (t j.succ)) (fun u => m ((outs t d).get u)) := by
  funext k
  have hc : ter t 0 = some (t 0) := ter_c 0
  unfold PG
  rw [mass_run (ghost G) (Sum.elim w m) (evt G (t 0) d k)
    (fun l : Option V → Option V => pk k (l (ter t 0) = l (some d)) (l (ter t 0) = l (ter t 4)) (l (some d) = l (ter t 4)))
    (fun F l h => by rw [evt_pk, h, h, h, hc, ter_g])
    (Sum.elim (fun e => some (oth e)) some) (Sum.elim (fun e => some (cov e)) (fun _ => none)) (ls t d cov oth)
    (ls_nodup cov oth ht hd) ?_ (ls_zero w cov oth hC h0 m m0 md) id Function.injective_id]
  · rw [ls_map w cov oth ht m]
    refine (sim_all (ter_inj ht) ?_ k _ _ ?_ ?_ ?_ _ _ id Function.injective_id).trans ?_
    · intro i
      refine Fin.lastCases ?_ (fun i => ?_) i
      · intro h; exact absurd (ter_g.symm.trans h) (by simp)
      · rw [ter_c]; simpa using hd i
    · exact (Finset.nodup_toList _).map (Option.some_injective _)
    · intro h; simp [mem_outs] at h
    · intro i
      refine Fin.lastCases ?_ (fun i => ?_) i
      · intro h
        obtain ⟨v, _, hv⟩ := List.mem_map.1 h
        exact absurd (hv.trans ter_g) (by simp)
      · rw [ter_c]; simp [mem_outs]
    · rw [PE, rest_eq]
  · rintro (e | v) _
    · rcases hL e with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; simp [ghost, h1, h2]
      · right; simp [ghost, h1, h2]
    · left; simp [ghost]
end
end GraphModel

theorem model_pf : model_st.{u, v} := by
  intro V E _ _ G w hw t ht d hd hcov h0
  obtain ⟨cov, oth, hL, hC⟩ : ∃ cov oth : E → V, (∀ e, Link G e (oth e) (cov e)) ∧
      ∀ e, (¬ ∃ i, t i = cov e) → w e = 0 := by
    refine ⟨fun e => if ∃ i, t i = G.src e then G.src e else G.dst e,
      fun e => if ∃ i, t i = G.src e then G.dst e else G.src e, fun e => ?_, fun e he => ?_⟩
    · dsimp only
      split_ifs
      · exact Or.inr ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
    · dsimp only at he
      by_contra hne
      have hpos : 0 < w e := lt_of_le_of_ne (hw e) (Ne.symm hne)
      by_cases h : ∃ i, t i = G.src e
      · rw [ite_eq_left h] at he; exact he h
      · rw [ite_eq_right h] at he; exact (hcov e hpos).elim h he
  have h0' : ∀ e, cov e = t 0 → oth e = d → w e = 0 := by
    intro e h1 h2
    have := hL e
    rw [h1, h2] at this
    exact h0 e this.symm
  have hpos : ∀ {ι : Type} (S : Finset E) (f : E → ι), ∀ i, 0 ≤ GraphModel.wt (S.toList.map fun e => (f e, w e)) i := by
    intro ι S f i
    refine GraphModel.wt_nonneg _ (fun e he => ?_) i
    obtain ⟨g, _, rfl⟩ := List.mem_map.1 he
    exact hw g
  refine ⟨GraphModel.esG w t cov oth, _, GraphModel.xG w (t := t) (d := d) cov oth, GraphModel.wt (GraphModel.yl w t d cov oth), ?_, ?_, ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨g, _, rfl⟩ := List.mem_map.1 he
    exact hw g
  · exact fun u i => hpos _ _ i
  · exact fun i => hpos _ _ i
  · exact GraphModel.model_core w cov oth G ht hd hL hC h0' 0 rfl rfl
  · exact fun m m0 md => ⟨_, _, GraphModel.model_core w cov oth G ht hd hL hC h0' m m0 md⟩

end CoverFour
