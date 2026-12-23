import CoverFour.Graphs.ForestRecursion

/-!
# The labelling of a graph against the labelling of the five terminals
-/

open ForestCorrelations Finset
open scoped Classical

namespace CoverFour
namespace GraphModel
universe u v

section
variable {U L : Type*} [DecidableEq L]

/-- `l'` is the partition of the terminals `τ` induced by `l`. -/
def Rel (τ : Fin 5 → U) (l : U → L) (l' : Lb) : Prop := ∀ i j, l (τ i) = l (τ j) ↔ l' i = l' j
/-- The vertices of `us` are alone in their classes. -/
def Iso (us : List U) (l : U → L) : Prop := ∀ u ∈ us, ∀ z, l z = l u → z = u

theorem fold_mem : ∀ T : Finset (Fin 5), T.Nonempty → T.fold min 4 id ∈ T := by decide +kernel

theorem joinS_eq_iff (l : Lb) (S : Finset (Fin 5)) (z w : Fin 5) : joinS l S z = joinS l S w ↔
    l z = l w ∨ ((∃ i ∈ S, l i = l z) ∧ ∃ i ∈ S, l i = l w) := by
  have key : ∀ z, (¬ ∃ i ∈ S, l i = l z) → S.Nonempty → (S.image l).fold min 4 id ≠ l z := by
    intro z hz hS h
    obtain ⟨i, hi, h2⟩ := mem_image.1 (fold_mem _ (hS.image l))
    exact hz ⟨i, hi, h2.trans h⟩
  unfold joinS
  by_cases h1 : ∃ i ∈ S, l i = l z <;> by_cases h2 : ∃ i ∈ S, l i = l w
  · rw [ite_eq_left h1, ite_eq_left h2]; exact iff_of_true rfl (Or.inr ⟨h1, h2⟩)
  · rw [ite_eq_left h1, ite_eq_right h2]
    refine iff_of_false (key w h2 ⟨_, h1.choose_spec.1⟩) ?_
    rintro (h | h)
    · exact h2 (h ▸ h1)
    · exact h2 h.2
  · rw [ite_eq_right h1, ite_eq_left h2]
    refine iff_of_false (fun h => key z h1 ⟨_, h2.choose_spec.1⟩ h.symm) ?_
    rintro (h | h)
    · exact h1 (h ▸ h2)
    · exact h1 h.1
  · rw [ite_eq_right h1, ite_eq_right h2]; exact ⟨Or.inl, fun h => h.resolve_right fun h => h1 h.1⟩

theorem rel_mg {τ : Fin 5 → U} {l : U → L} {l' : Lb} (h : Rel τ l l') (i j : Fin 5) :
    Rel τ (mg l (τ i) (τ j)) (joinS l' {i, j}) := by
  intro a b
  rw [mg_eq_iff, joinS_eq_iff, h, h, h, h, h]
  simp only [mem_insert, mem_singleton, exists_eq_or_imp, exists_eq_left]
  grind

theorem iso_mg {us : List U} {l : U → L} (h : Iso us l) {x y : U} (hx : x ∉ us) (hy : y ∉ us) : Iso us (mg l x y) := by
  intro u hu z hz
  rw [mg_eq_iff] at hz
  rcases hz with hz | ⟨_, hz⟩ | ⟨_, hz⟩
  · exact h u hu z hz
  · exact absurd (h u hu y hz ▸ hu) hy
  · exact absurd (h u hu x hz ▸ hu) hx

/-- Edges between terminals. -/
theorem sim_edges {τ : Fin 5 → U} {us : List U} (hτ : ∀ i, τ i ∉ us) {K : (U → L) → ℝ} {K' : Lb → ℝ}
    (hK : ∀ l l', Rel τ l l' → Iso us l → K l = K' l') : ∀ (es : List (Fin 5 × Fin 5 × ℝ)) (l : U → L) (l' : Lb),
    Rel τ l l' → Iso us l → runG (es.map fun e => (τ e.1, τ e.2.1, e.2.2)) K l =
      es.foldr (fun e => edg e.1 e.2.1 e.2.2) K' l'
  | [], l, l', h, hi => hK l l' h hi
  | (i, j, q) :: es, l, l', h, hi => by
      simp only [List.map_cons, runG, List.foldr_cons, edg]
      rw [sim_edges hτ hK es l l' h hi, sim_edges hτ hK es _ _ (rel_mg h i j) (iso_mg hi (hτ i) (hτ j))]
      simp only [h i j]

theorem jU_eq_iff (l : U → L) (u : U) {ι : Type*} (τ : ι → U) (S : Finset ι) {z w : U}
    (hz : l z ≠ l u) (hw : l w ≠ l u) : jU l u τ S z = jU l u τ S w ↔
      l z = l w ∨ ((∃ i ∈ S, l (τ i) = l z) ∧ ∃ i ∈ S, l (τ i) = l w) := by
  unfold jU
  by_cases h1 : ∃ i ∈ S, l (τ i) = l z <;> by_cases h2 : ∃ i ∈ S, l (τ i) = l w
  · rw [ite_eq_left h1, ite_eq_left h2]; exact iff_of_true rfl (Or.inr ⟨h1, h2⟩)
  · rw [ite_eq_left h1, ite_eq_right h2]
    refine iff_of_false hw.symm ?_
    rintro (h | h)
    · exact h2 (h ▸ h1)
    · exact h2 h.2
  · rw [ite_eq_right h1, ite_eq_left h2]
    refine iff_of_false hz ?_
    rintro (h | h)
    · exact h1 (h ▸ h2)
    · exact h1 h.1
  · rw [ite_eq_right h1, ite_eq_right h2]; exact ⟨Or.inl, fun h => h.resolve_right fun h => h1 h.1⟩

theorem jU_hub (l : U → L) (u : U) {ι : Type*} (τ : ι → U) (S : Finset ι) : jU l u τ S u = l u := ite_self _

theorem iso_jU {us : List U} {l : U → L} {u : U} (h : Iso us l) (hu : u ∉ us) {ι : Type*} {τ : ι → U} (hτ : ∀ i, τ i ∉ us)
    (S : Finset ι) : Iso us (jU l u τ S) := by
  intro v hv z hz
  have hne : ¬ ∃ i ∈ S, l (τ i) = l v := by
    rintro ⟨i, _, hi⟩; exact hτ i (h v hv _ hi ▸ hv)
  unfold jU at hz
  rw [ite_eq_right hne] at hz
  split_ifs at hz with h1
  · exact absurd (h v hv u hz ▸ hv) hu
  · exact h v hv z hz

/-- The star of an outside vertex. -/
theorem sim_star {τ : Fin 5 → U} {us : List U} {u : U} (hu : u ∉ us) (hτu : ∀ i, τ i ≠ u) (hτ : ∀ i, τ i ∉ us)
    {K : (U → L) → ℝ} {K' : Lb → ℝ} (hK : ∀ l l', Rel τ l l' → Iso us l → K l = K' l') (es : List (Fin 5 × ℝ))
    (l : U → L) (l' : Lb) (h : Rel τ l l') (hi : Iso (u :: us) l) :
    runG (es.map fun e => (u, τ e.1, e.2)) K l = att (wt es) K' l' := by
  have hne : ∀ i, l (τ i) ≠ l u := fun i h2 => hτu i (hi u (by simp) _ h2)
  have hi' : Iso us l := fun v hv => hi v (by simp [hv])
  rw [runG_star, att]
  refine Finset.sum_congr rfl fun S _ => ?_
  have h1 : Ind l u τ S ↔ Trv l' S := by
    unfold Ind Trv
    simp only [h _ _]
    exact ⟨fun h => h.2, fun h => ⟨fun i _ => hne i, h⟩⟩
  have h2 : K (jU l u τ S) = K' (joinS l' S) := by
    refine hK _ _ (fun i j => ?_) (iso_jU hi' hu hτ S)
    rw [jU_eq_iff l u τ S (hne i) (hne j), joinS_eq_iff]
    simp only [h _ _]
  by_cases h3 : Trv l' S
  · rw [ite_eq_left h3, ite_eq_left (h1.2 h3), h2]
  · rw [ite_eq_right h3, ite_eq_right fun h4 => h3 (h1.1 h4)]

/-- All outside vertices. -/
theorem sim_stars {τ : Fin 5 → U} {us2 : List U} (hτ2 : ∀ i, τ i ∉ us2) (X : U → List (Fin 5 × ℝ))
    {K : (U → L) → ℝ} {K' : Lb → ℝ} (hK : ∀ l l', Rel τ l l' → Iso us2 l → K l = K' l') : ∀ (us : List U),
    (us ++ us2).Nodup → (∀ i, τ i ∉ us) → ∀ (l : U → L) (l' : Lb), Rel τ l l' → Iso (us ++ us2) l →
    runG (us.flatMap fun u => (X u).map fun e => (u, τ e.1, e.2)) K l = (us.map fun u => wt (X u)).foldr att K' l'
  | [], _, _, l, l', h, hi => hK l l' h hi
  | u :: us, hn, hτ, l, l', h, hi => by
      rw [List.cons_append, List.nodup_cons] at hn
      have hτ' : ∀ i, τ i ∉ us := fun i h => hτ i (by simp [h])
      simp only [List.flatMap_cons, List.map_cons, List.foldr_cons]
      rw [runG_append]
      refine sim_star (us := us ++ us2) hn.1 (fun i h => hτ i (by simp [h])) (fun i h => ?_) ?_ (X u) l l' h hi
      · rcases List.mem_append.1 h with h | h
        exacts [hτ' i h, hτ2 i h]
      · exact fun l l' h hi => sim_stars hτ2 X hK us hn.2 hτ' l l' h hi

/-- The five events on `{c, d, g}`. -/
def pk (k : Fin 5) (cd cg dg : Prop) : Prop :=
  match k with
  | 0 => ¬ cd ∧ ¬ cg ∧ ¬ dg
  | 1 => cd ∧ ¬ cg
  | 2 => cg ∧ ¬ cd
  | 3 => dg ∧ ¬ cd
  | 4 => cd ∧ cg

theorem pk_kind (l' : Lb) (S : Finset (Fin 3)) (k : Fin 5) (cd cg dg : Prop) (h1 : cd ↔ ∃ j ∈ S, l' (zz j) = l' 0)
    (h2 : dg ↔ ∃ j ∈ S, l' (zz j) = l' 4)
    (h3 : cg ↔ l' 0 = l' 4 ∨ ((∃ j ∈ S, l' (zz j) = l' 0) ∧ ∃ j ∈ S, l' (zz j) = l' 4)) :
    pk k cd cg dg ↔ kind l' S = k := by
  rw [← h1, ← h2] at h3
  have h4 : l' 0 = l' 4 → (cd ↔ dg) := by intro h; rw [h1, h2, h]
  unfold kind
  simp only [← h1, ← h2]
  rw [h3]
  by_cases a : l' 0 = l' 4 <;> by_cases b : cd <;> by_cases c : dg
  all_goals first | exact absurd ((h4 a).1 b) c | exact absurd ((h4 a).2 c) b |
    (simp only [a, b, c, ite_true, ite_false]; fin_cases k <;> simp [pk])

/-- The star of `d`. -/
theorem sim_d {τ : Fin 5 → U} {d : U} (hτ : ∀ i, τ i ≠ d) (k : Fin 5) (es : List (Fin 3 × ℝ)) (l : U → L) (l' : Lb)
    (h : Rel τ l l') (hi : Iso [d] l) :
    runG (es.map fun e => (d, τ (zz e.1), e.2)) (fun l => if pk k (l (τ 0) = l d) (l (τ 0) = l (τ 4)) (l d = l (τ 4)) then 1 else 0) l =
      cl (wt es) k l' := by
  have hne : ∀ i, l (τ i) ≠ l d := fun i h2 => hτ i (hi d (by simp) _ h2)
  refine (runG_star _ d (fun j => τ (zz j)) es l).trans ?_
  rw [cl]
  refine Finset.sum_congr rfl fun S _ => ?_
  set τ' : Fin 3 → U := fun j => τ (zz j) with hτ'
  have h1 : Ind l d τ' S ↔ ∀ i ∈ S, ∀ j ∈ S, l' (zz i) = l' (zz j) → i = j := by
    unfold Ind
    simp only [hτ', h _ _]
    exact ⟨fun h => h.2, fun h => ⟨fun i _ => hne _, h⟩⟩
  have hub : ∀ i, jU l d τ' S (τ i) = l d ↔ ∃ j ∈ S, l' (zz j) = l' i := by
    intro i
    simp only [← h _ _]
    unfold jU
    split_ifs with h2
    · exact iff_of_true rfl h2
    · exact iff_of_false (hne i) h2
  have h2 := pk_kind l' S k (jU l d τ' S (τ 0) = jU l d τ' S d) (jU l d τ' S (τ 0) = jU l d τ' S (τ 4))
    (jU l d τ' S d = jU l d τ' S (τ 4)) (by rw [jU_hub, hub]) (by rw [jU_hub, eq_comm, hub])
    (by rw [jU_eq_iff l d τ' S (hne 0) (hne 4)]; simp only [hτ', h _ _])
  simp only [h1, h2]
  by_cases h3 : ∀ i ∈ S, ∀ j ∈ S, l' (zz i) = l' (zz j) → i = j <;> by_cases h4 : kind l' S = k
  · rw [ite_eq_left h3, ite_eq_left h4, ite_eq_left ⟨h3, h4⟩, mul_one]
  · rw [ite_eq_left h3, ite_eq_right h4, ite_eq_right fun h => h4 h.2, mul_zero]
  · rw [ite_eq_right h3, ite_eq_right fun h => h3 h.1]
  · rw [ite_eq_right h3, ite_eq_right fun h => h3 h.1]

/-- Edges between terminals, then the outside vertices `us`, then the star of `d`: the small model. -/
theorem sim_all {τ : Fin 5 → U} {d : U} (hinj : Function.Injective τ) (hτ : ∀ i, τ i ≠ d) (k : Fin 5)
    (es : List (Fin 5 × Fin 5 × ℝ)) (us : List U) (hus : us.Nodup) (hd : d ∉ us) (hτu : ∀ i, τ i ∉ us)
    (X : U → List (Fin 5 × ℝ)) (Y : List (Fin 3 × ℝ)) (l : U → L) (hl : Function.Injective l) :
    runG ((es.map fun e => (τ e.1, τ e.2.1, e.2.2)) ++ ((us.flatMap fun u => (X u).map fun e => (u, τ e.1, e.2)) ++
        Y.map fun e => (d, τ (zz e.1), e.2)))
      (fun l => if pk k (l (τ 0) = l d) (l (τ 0) = l (τ 4)) (l d = l (τ 4)) then 1 else 0) l =
    valE es (us.map fun u => wt (X u)) (cl (wt Y) k) := by
  have hiso : ∀ us' : List U, Iso us' l := fun us' u _ z hz => hl hz
  have hrel : Rel τ l id := fun i j => by simp [hl.eq_iff, hinj.eq_iff]
  have hn : (us ++ [d]).Nodup := by
    rw [List.nodup_append]
    exact ⟨hus, by simp, by rintro a ha b hb rfl; simp at hb; exact hd (hb ▸ ha)⟩
  have hτ2 : ∀ i, τ i ∉ us ++ [d] := by
    intro i hi
    rcases List.mem_append.1 hi with hi | hi
    · exact hτu i hi
    · exact hτ i (by simpa using hi)
  rw [runG_append, valE]
  refine sim_edges (us := us ++ [d]) hτ2 (fun l l' h hi => ?_) es l id hrel (hiso _)
  rw [runG_append]
  exact sim_stars (fun i h => hτ i (by simpa using h)) X (fun l l' h hi => sim_d hτ k Y l l' h hi) us hn hτu l l' h hi

end
end GraphModel
end CoverFour
