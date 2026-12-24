import Stars.Statements
import ThreeVertices.Graphs.PieceTables
import ThreeVertices.TableProduct

/-!
# The table of a star piece is `starT l q`

The common lemma is `starTable_spokes`: the four spokes of an inner vertex that meets no other edge of the list multiply the table
by `Lam`. A leaf is either not joined to the hub (then `starTable_spokes`), or it is contracted into the hub, and its spokes become
parallel to those of the hub (`starTable_contract`, `starTable_double`). Parallel labels of the graph are absorbed in slots, one for each
pair of vertices; a slot without labels has weight 0.
-/

open KGW KGW.PS ForestCorrelations Finset

namespace Stars
set_option linter.unusedSectionVars false
open Three Three.SmallGraphAux
universe u v

section Run
variable {V : Type*} [DecidableEq V] {t : Fin 4 → V}

/-- The spokes of the vertex `x`. -/
def starTable_spk (t : Fin 4 → V) (x : V) (p : Fin 4 → ℝ) : List (V × V × ℝ) :=
  [(x, t 0, p 0), (x, t 1, p 1), (x, t 2, p 2), (x, t 3, p 3)]

/-- The labelling that unites `y` with the terminals in `S`. -/
def starTable_col (t : Fin 4 → V) (y : V) (S : Finset (Fin 4)) (x : V) : V := if x = y ∨ x ∈ S.image t then y else x

theorem starTable_col_empty (y : V) : starTable_col t y ∅ = id := by
  funext x; simp only [starTable_col, image_empty, notMem_empty, or_false, id]
  split_ifs with h
  · exact h.symm
  · rfl

theorem starTable_col_self (y : V) (S : Finset (Fin 4)) : starTable_col t y S y = y := by simp [starTable_col]

theorem starTable_col_mem (y : V) {S : Finset (Fin 4)} {b : Fin 4} (hb : b ∈ S) : starTable_col t y S (t b) = y := by
  simp only [starTable_col, mem_image_of_mem t hb, or_true, ite_true]

theorem starTable_col_notMem (ht : Function.Injective t) {y : V} (hy : ∀ a, t a ≠ y) {S : Finset (Fin 4)} {a : Fin 4} (ha : a ∉ S) :
    starTable_col t y S (t a) = t a := by
  have h : t a ∉ S.image t := by rwa [ht.mem_finset_image]
  simp only [starTable_col, hy a, h, or_false, ite_false]

/-- Uniting the class of `y`, given by any of its elements `x`, with a terminal outside `S`. -/
theorem starTable_col_merge (ht : Function.Injective t) {y : V} (hy : ∀ a, t a ≠ y) {S : Finset (Fin 4)} {a : Fin 4} (ha : a ∉ S)
    {x : V} (hx : starTable_col t y S x = y) : mergeL (starTable_col t y S) x (t a) = starTable_col t y (insert a S) := by
  funext z
  simp only [mergeL, hx, starTable_col_notMem ht hy ha]
  by_cases hz : z = y ∨ z ∈ S.image t
  · have h1 : starTable_col t y S z = y := by simp only [starTable_col, hz, ite_true]
    have h2 : z = y ∨ z ∈ (insert a S).image t := hz.imp id fun h => image_subset_image (subset_insert a S) h
    have h3 : starTable_col t y (insert a S) z = y := by simp only [starTable_col, h2, ite_true]
    rw [h1, h3, ite_self]
  · have h1 : starTable_col t y S z = z := by simp only [starTable_col, hz, ite_false]
    rw [h1]
    by_cases h : z = t a
    · have h2 : z = y ∨ z ∈ (insert a S).image t := Or.inr (h ▸ mem_image_of_mem t (mem_insert_self a S))
      have h3 : starTable_col t y (insert a S) z = y := by simp only [starTable_col, h2, ite_true]
      rw [h3, ite_eq_left h]
    · have h2 : ¬ (z = y ∨ z ∈ (insert a S).image t) := by
        rw [image_insert, mem_insert]; tauto
      simp only [starTable_col, h2, h, ite_false]

/-- One spoke. -/
theorem starTable_step (ht : Function.Injective t) {y : V} (hy : ∀ a, t a ≠ y) {S : Finset (Fin 4)} {a : Fin 4} (ha : a ∉ S)
    (c : ℝ) (es : List (V × V × ℝ)) : run t ((y, t a, c) :: es) (starTable_col t y S) =
      run t es (starTable_col t y S) + c • run t es (starTable_col t y (insert a S)) := by
  funext k
  have h : ¬ starTable_col t y S y = starTable_col t y S (t a) := by
    rw [starTable_col_self, starTable_col_notMem ht hy ha]; exact (hy a).symm
  simp only [run, ite_eq_right h, starTable_col_merge ht hy ha (starTable_col_self y S), Pi.add_apply, Pi.smul_apply, smul_eq_mul]

/-- Two classes of terminals united in a table. -/
def starTable_J (i j : Fin 4) (T : Tab) : Tab := edG i j 1 T - T

theorem starTable_run_merge (es : List (V × V × ℝ)) (l : V → V) (i j : Fin 4) (h : l (t i) ≠ l (t j)) :
    run t es (mergeL l (t i) (t j)) = starTable_J i j (run t es l) := by
  have h1 := edG_run i j 1 t es l
  rw [run_perm t (List.perm_append_singleton _ _)] at h1
  rw [starTable_J, h1]
  funext k
  simp only [run, ite_eq_right h, Pi.sub_apply]; ring

/-- A further terminal in the class of `y`. -/
theorem starTable_run_insert (ht : Function.Injective t) {y : V} (hy : ∀ a, t a ≠ y) {S : Finset (Fin 4)} {a b : Fin 4} (hb : b ∈ S)
    (ha : a ∉ S) (es : List (V × V × ℝ)) :
    run t es (starTable_col t y (insert a S)) = starTable_J b a (run t es (starTable_col t y S)) := by
  rw [← starTable_col_merge ht hy ha (starTable_col_mem y hb)]
  refine starTable_run_merge es _ b a ?_
  rw [starTable_col_mem y hb, starTable_col_notMem ht hy ha]; exact (hy a).symm

/-- One terminal alone in the class of `y`: nothing changes for edges that miss `y`. -/
theorem starTable_run_single {y : V} (hy : ∀ a, t a ≠ y) (es : List (V × V × ℝ))
    (he : ∀ e ∈ es, e.1 ≠ y ∧ e.2.1 ≠ y) (a : Fin 4) : run t es (starTable_col t y (insert a ∅)) = run t es (id : V → V) := by
  have h := run_map (D := {x | x ≠ y}) (φ := id) (t := t) hy es he (starTable_col t y (insert a ∅)) (id : V → V) ?_
  · simpa using h
  · intro x hx z hz
    have hx : x ≠ y := hx
    have hz : z ≠ y := hz
    have hc : ∀ x, x ≠ y → starTable_col t y (insert a ∅) x = if x = t a then y else x := by
      intro x hx; simp [starTable_col, hx]
    rw [hc x hx, hc z hz]
    simp only [id]
    split_ifs with h1 h2 h2
    · exact iff_of_true rfl (h1.trans h2.symm)
    · exact iff_of_false (Ne.symm hz) fun h => h2 (h ▸ h1)
    · exact iff_of_false hx fun h => h1 (h.trans h2)
    · exact Iff.rfl

theorem starTable_J01 (T : Tab) : starTable_J 0 1 T = ![T 5 + T 6 + T 8 + T 9, T 7 + T 10, T 11 + T 12, T 13, T 14, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  rw [starTable_J, ← ed0_eq]; funext k; fin_cases k <;> simp [ed0]
theorem starTable_J02 (T : Tab) : starTable_J 0 2 T = ![T 2 + T 3 + T 8 + T 9, T 4 + T 10, 0, 0, 0, T 11 + T 13, T 12, T 14, 0, 0, 0, 0, 0, 0, 0] := by
  rw [starTable_J, ← ed1_eq]; funext k; fin_cases k <;> simp [ed1]
theorem starTable_J03 (T : Tab) : starTable_J 0 3 T = ![T 1 + T 3 + T 6 + T 9, 0, T 4 + T 12, 0, 0, T 7 + T 13, 0, 0, T 10, 0, 0, T 14, 0, 0, 0] := by
  rw [starTable_J, ← ed2_eq]; funext k; fin_cases k <;> simp [ed2]
theorem starTable_J12 (T : Tab) : starTable_J 1 2 T = ![T 2 + T 3 + T 5 + T 6, T 4 + T 7, 0, 0, 0, 0, 0, 0, T 11, T 12 + T 13, T 14, 0, 0, 0, 0] := by
  rw [starTable_J, ← ed3_eq]; funext k; fin_cases k <;> simp [ed3]
theorem starTable_J13 (T : Tab) : starTable_J 1 3 T = ![T 1 + T 3 + T 5 + T 8, 0, T 4 + T 11, 0, 0, 0, T 7, 0, 0, T 10 + T 13, 0, 0, T 14, 0, 0] := by
  rw [starTable_J, ← ed4_eq]; funext k; fin_cases k <;> simp [ed4]
theorem starTable_J23 (T : Tab) : starTable_J 2 3 T = ![T 1 + T 2 + T 6 + T 8, 0, 0, T 4, 0, T 7 + T 11, 0, 0, 0, T 10 + T 12, 0, 0, 0, T 14, 0] := by
  rw [starTable_J, ← ed5_eq]; funext k; fin_cases k <;> simp [ed5]

/-- The sum over the sets of spokes of one vertex. -/
theorem starTable_lam (p : Fin 4 → ℝ) (T : Tab) : tmul (Lam p) T = (1 + tot p) • T
    + (p 0 * p 1) • starTable_J 0 1 T + (p 0 * p 2) • starTable_J 0 2 T + (p 0 * p 3) • starTable_J 0 3 T
    + (p 1 * p 2) • starTable_J 1 2 T + (p 1 * p 3) • starTable_J 1 3 T + (p 2 * p 3) • starTable_J 2 3 T
    + (p 0 * p 1 * p 2) • starTable_J 1 2 (starTable_J 0 1 T) + (p 0 * p 1 * p 3) • starTable_J 1 3 (starTable_J 0 1 T)
    + (p 0 * p 2 * p 3) • starTable_J 2 3 (starTable_J 0 2 T) + (p 1 * p 2 * p 3) • starTable_J 2 3 (starTable_J 1 2 T)
    + (p 0 * p 1 * p 2 * p 3) • starTable_J 2 3 (starTable_J 1 2 (starTable_J 0 1 T)) := by
  rw [tmul_eq]
  simp only [starTable_J01, starTable_J02, starTable_J03, starTable_J12, starTable_J13, starTable_J23, Lam, tot]
  funext k
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  fin_cases k <;> simp <;> ring

/-- **The common lemma.** The spokes of a vertex `y` that no other edge meets multiply the table by `Lam`. -/
theorem starTable_spokes (ht : Function.Injective t) {y : V} (hy : ∀ a, t a ≠ y) (p : Fin 4 → ℝ) (es : List (V × V × ℝ))
    (he : ∀ e ∈ es, e.1 ≠ y ∧ e.2.1 ≠ y) :
    run t (starTable_spk t y p ++ es) (id : V → V) = tmul (Lam p) (run t es (id : V → V)) := by
  have s1 := starTable_run_single hy es he
  have h2 : ∀ a b : Fin 4, a ≠ b → run t es (starTable_col t y (insert b (insert a ∅))) = starTable_J a b (run t es (id : V → V)) := by
    intro a b hab
    rw [starTable_run_insert ht hy (mem_insert_self a ∅) (by simpa using hab.symm), s1]
  have h3 : ∀ a b c : Fin 4, a ≠ b → c ≠ a → c ≠ b → run t es (starTable_col t y (insert c (insert b (insert a ∅)))) =
      starTable_J b c (starTable_J a b (run t es (id : V → V))) := by
    intro a b c hab hca hcb
    rw [starTable_run_insert ht hy (mem_insert_self b _) (by simp [hca, hcb]), h2 a b hab]
  have h4 : run t es (starTable_col t y (insert 3 (insert 2 (insert 1 (insert 0 ∅))))) =
      starTable_J 2 3 (starTable_J 1 2 (starTable_J 0 1 (run t es (id : V → V)))) := by
    rw [starTable_run_insert ht hy (mem_insert_self 2 _) (by decide), h3 0 1 2 (by decide) (by decide) (by decide)]
  rw [starTable_lam, ← starTable_col_empty (t := t) y]
  simp only [starTable_spk, List.cons_append, List.nil_append]
  rw [starTable_step ht hy (by decide), starTable_step ht hy (by decide), starTable_step ht hy (by decide), starTable_step ht hy (by decide),
    starTable_step ht hy (by decide), starTable_step ht hy (by decide), starTable_step ht hy (by decide), starTable_step ht hy (by decide),
    starTable_step ht hy (by decide), starTable_step ht hy (by decide), starTable_step ht hy (by decide), starTable_step ht hy (by decide),
    starTable_step ht hy (by decide), starTable_step ht hy (by decide), starTable_step ht hy (by decide)]
  rw [h4, h3 0 1 2 (by decide) (by decide) (by decide), h3 0 1 3 (by decide) (by decide) (by decide),
    h3 0 2 3 (by decide) (by decide) (by decide), h3 1 2 3 (by decide) (by decide) (by decide),
    h2 0 1 (by decide), h2 0 2 (by decide), h2 0 3 (by decide), h2 1 2 (by decide), h2 1 3 (by decide), h2 2 3 (by decide),
    s1, s1, s1, s1, starTable_col_empty]
  simp only [tot]
  module

/-! ## A leaf contracted into the hub -/

theorem starTable_contract {y c : V} (hy : ∀ a, t a ≠ y) (p : Fin 4 → ℝ) (es : List (V × V × ℝ))
    (he : ∀ e ∈ es, e.1 ≠ y ∧ e.2.1 ≠ y) :
    run t (starTable_spk t y p ++ es) (mergeL (id : V → V) y c) = run t (starTable_spk t c p ++ es) (id : V → V) := by
  let φ : V → V := fun x => if x = y then c else x
  have φy : φ y = c := by simp [φ]
  have φn : ∀ x, x ≠ y → φ x = x := fun x hx => by simp [φ, hx]
  have h := run_map (D := Set.univ) (φ := φ) (t := t) (fun _ => trivial) (starTable_spk t y p ++ es) (fun _ _ => ⟨trivial, trivial⟩)
    (mergeL (id : V → V) y c) (id : V → V) ?_
  · rw [h]
    have h1 : φ ∘ t = t := funext fun a => φn _ (hy a)
    have h2 : es.map (fun e => (φ e.1, φ e.2.1, e.2.2)) = es := by
      conv_rhs => rw [← List.map_id es]
      refine List.map_congr_left fun e hm => ?_
      rw [φn _ (he e hm).1, φn _ (he e hm).2]; rfl
    rw [h1, List.map_append, h2]
    simp only [starTable_spk, List.map_cons, List.map_nil, φy, φn _ (hy _)]
  · intro x _ z _
    simp only [mergeL, id, φ]
    split_ifs <;> grind

/-- Lists may be changed after a common beginning. -/
theorem starTable_run_append {es es' : List (V × V × ℝ)} (h : ∀ l : V → V, run t es l = run t es' l) :
    ∀ (as : List (V × V × ℝ)) (l : V → V), run t (as ++ es) l = run t (as ++ es') l
  | [], l => h l
  | a :: as, l => run_cons_congr (starTable_run_append h as) a l

/-- Two bundles of spokes at the same vertex. -/
theorem starTable_double (c : V) (p q : Fin 4 → ℝ) (l : V → V) :
    run t (starTable_spk t c p ++ starTable_spk t c q) l = run t (starTable_spk t c (q + p)) l := by
  have h : (starTable_spk t c p ++ starTable_spk t c q).Perm [(c, t 0, p 0), (c, t 0, q 0), (c, t 1, p 1), (c, t 1, q 1),
      (c, t 2, p 2), (c, t 2, q 2), (c, t 3, p 3), (c, t 3, q 3)] := by
    simp only [starTable_spk, List.cons_append, List.nil_append]
    refine List.Perm.cons _ ?_
    refine (List.perm_middle (l₁ := [_, _, _])).trans (List.Perm.cons _ (List.Perm.cons _ ?_))
    refine (List.perm_middle (l₁ := [_, _])).trans (List.Perm.cons _ (List.Perm.cons _ ?_))
    exact (List.perm_middle (l₁ := [_])).trans (List.Perm.refl _)
  rw [run_perm t h, run_parallel]
  refine run_cons_congr (fun l => ?_) _ l
  rw [run_parallel]
  refine run_cons_congr (fun l => ?_) _ l
  rw [run_parallel]
  refine run_cons_congr (fun l => ?_) _ l
  rw [run_parallel]
  rfl

/-! ## Stars -/

/-- Edges of the star with hub `c` and leaves `ys`: spokes `P y` and hub edge `W y` at the leaf `y`, spokes `q` at the hub. -/
def starTable_E (t : Fin 4 → V) (c : V) (P : V → Fin 4 → ℝ) (W : V → ℝ) : List V → (Fin 4 → ℝ) → List (V × V × ℝ)
  | [], q => starTable_spk t c q
  | y :: ys, q => (y, c, W y) :: (starTable_spk t y (P y) ++ starTable_E t c P W ys q)

theorem starTable_E_miss {c : V} (P : V → Fin 4 → ℝ) (W : V → ℝ) {y : V} (hy : ∀ a, t a ≠ y) (hyc : y ≠ c) :
    ∀ (ys : List V) (q : Fin 4 → ℝ), y ∉ ys → ∀ e ∈ starTable_E t c P W ys q, e.1 ≠ y ∧ e.2.1 ≠ y
  | [], q, _, e, he => by
      simp only [starTable_E, starTable_spk, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl <;> exact ⟨hyc.symm, hy _⟩
  | z :: ys, q, hn, e, he => by
      rw [List.mem_cons, not_or] at hn
      rw [starTable_E, List.mem_cons, List.mem_append] at he
      rcases he with rfl | he | he
      · exact ⟨Ne.symm hn.1, hyc.symm⟩
      · simp only [starTable_spk, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl <;> exact ⟨Ne.symm hn.1, hy _⟩
      · exact starTable_E_miss P W hy hyc ys q hn.2 e he

/-- Further spokes at the hub are added to those that are there. -/
theorem starTable_E_add (c : V) (P : V → Fin 4 → ℝ) (W : V → ℝ) (p q : Fin 4 → ℝ) : ∀ (ys : List V) (l : V → V),
    run t (starTable_spk t c p ++ starTable_E t c P W ys q) l = run t (starTable_E t c P W ys (q + p)) l
  | [], l => starTable_double c p q l
  | y :: ys, l => by
      have h : (starTable_spk t c p ++ starTable_E t c P W (y :: ys) q).Perm
          ((y, c, W y) :: (starTable_spk t y (P y) ++ (starTable_spk t c p ++ starTable_E t c P W ys q))) := by
        rw [starTable_E]
        refine List.perm_middle.trans (List.Perm.cons _ ?_)
        rw [← List.append_assoc, ← List.append_assoc]
        exact List.Perm.append_right _ List.perm_append_comm
      rw [run_perm t h, starTable_E]
      exact run_cons_congr (starTable_run_append (starTable_E_add c P W p q ys) _) _ l

/-- The table of the star. -/
theorem starTable_star (ht : Function.Injective t) {c : V} (hc : ∀ a, t a ≠ c) (P : V → Fin 4 → ℝ) (W : V → ℝ) :
    ∀ (ys : List V), ys.Nodup → (∀ y ∈ ys, y ≠ c ∧ ∀ a, t a ≠ y) → ∀ q : Fin 4 → ℝ,
      run t (starTable_E t c P W ys q) (id : V → V) = starT (ys.map fun y => (P y, W y)) q
  | [], _, _, q => by
      have h := starTable_spokes ht hc q [] (by simp)
      rw [List.append_nil] at h
      rw [starTable_E, h, List.map_nil, starT, starTable_lam]
      have h1 : run t [] (id : V → V) = ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] := by
        have hd : ∀ i j : Fin 4, i ≠ j → decide ((id : V → V) (t i) = (id : V → V) (t j)) = false :=
          fun i j hij => decide_eq_false fun h => hij (ht h)
        funext k
        simp only [run, patl, hd 0 1 (by decide), hd 0 2 (by decide), hd 0 3 (by decide), hd 1 2 (by decide), hd 1 3 (by decide),
          hd 2 3 (by decide)]
        fin_cases k <;> simp [pat]
      rw [h1]
      simp only [starTable_J01, starTable_J02, starTable_J03, starTable_J12, starTable_J13, starTable_J23, Lam, tot]
      funext k
      fin_cases k <;> simp
  | y :: ys, hn, hy, q => by
      rw [List.nodup_cons] at hn
      obtain ⟨hyc, hyt⟩ := hy y (by simp)
      have hm := starTable_E_miss P W hyt hyc ys q hn.1
      have ih := starTable_star ht hc P W ys hn.2 fun z hz => hy z (by simp [hz])
      have h : run t (starTable_E t c P W (y :: ys) q) (id : V → V) = run t (starTable_spk t y (P y) ++ starTable_E t c P W ys q) (id : V → V) +
          W y • run t (starTable_spk t y (P y) ++ starTable_E t c P W ys q) (mergeL (id : V → V) y c) := by
        funext k
        simp only [starTable_E, run, id, hyc, ite_false, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [h, starTable_spokes ht hyt _ _ hm, starTable_contract hyt _ _ hm, starTable_E_add, ih, ih, List.map_cons, starT]

/-! ## Slots -/

/-- One slot for each pair of vertices that may be joined, in the order of `starTable_E`. -/
def starTable_S (t : Fin 4 → V) (c : V) : List V → List (V × V)
  | [] => [(c, t 0), (c, t 1), (c, t 2), (c, t 3)]
  | y :: ys => (y, c) :: ([(y, t 0), (y, t 1), (y, t 2), (y, t 3)] ++ starTable_S t c ys)

theorem starTable_S_map (c : V) (g : V × V → ℝ) : ∀ ys : List V, (starTable_S t c ys).map (fun p => (p.1, p.2, g p)) =
    starTable_E t c (fun y i => g (y, t i)) (fun y => g (y, c)) ys (fun i => g (c, t i))
  | [] => rfl
  | y :: ys => by
      rw [starTable_S, starTable_E, ← starTable_S_map c g ys, List.map_cons, List.map_append]; rfl

theorem starTable_S_fst (c : V) : ∀ (ys : List V), ∀ p ∈ starTable_S t c ys, p.1 = c ∨ p.1 ∈ ys
  | [], p, hp => by
      simp only [starTable_S, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl <;> exact Or.inl rfl
  | y :: ys, p, hp => by
      rw [starTable_S, List.mem_cons, List.mem_append] at hp
      rcases hp with rfl | hp | hp
      · exact Or.inr (by simp)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl <;> exact Or.inr (by simp)
      · exact (starTable_S_fst c ys p hp).imp id fun h => List.mem_cons_of_mem _ h

theorem starTable_four (ht : Function.Injective t) (x : V) : [(x, t 0), (x, t 1), (x, t 2), (x, t 3)].Nodup := by
  have h : ∀ i j : Fin 4, i ≠ j → (x, t i) ≠ (x, t j) := fun i j hij h => hij (ht (Prod.mk.inj h).2)
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true]
  exact ⟨⟨h _ _ (by decide), h _ _ (by decide), h _ _ (by decide)⟩, ⟨h _ _ (by decide), h _ _ (by decide)⟩, h _ _ (by decide)⟩

theorem starTable_S_nodup (ht : Function.Injective t) {c : V} (hc : ∀ a, t a ≠ c) :
    ∀ (ys : List V), ys.Nodup → (∀ y ∈ ys, y ≠ c) → (starTable_S t c ys).Nodup
  | [], _, _ => starTable_four ht c
  | y :: ys, hn, hy => by
      rw [List.nodup_cons] at hn
      have hyc := hy y (by simp)
      have h1 : ∀ p ∈ starTable_S t c ys, p.1 ≠ y := fun p hp h => by
        rcases starTable_S_fst c ys p hp with h2 | h2
        · exact hyc (h.symm.trans h2)
        · exact hn.1 (h ▸ h2)
      have h2 : ∀ p ∈ [(y, t 0), (y, t 1), (y, t 2), (y, t 3)], p.1 = y ∧ p.2 ≠ c := by
        intro p hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl <;> exact ⟨rfl, hc _⟩
      rw [starTable_S, List.nodup_cons, List.mem_append, not_or]
      refine ⟨⟨fun h => (h2 _ h).2 rfl, fun h => h1 _ h rfl⟩, ?_⟩
      exact (starTable_four ht y).append (starTable_S_nodup ht hc ys hn.2 fun z hz => hy z (by simp [hz]))
        fun p hp hp' => h1 p hp' (h2 p hp).1

theorem starTable_S_hub (c : V) (a : Fin 4) : ∀ ys : List V, (c, t a) ∈ starTable_S t c ys
  | [] => by fin_cases a <;> simp [starTable_S]
  | y :: ys => by
      rw [starTable_S, List.mem_cons, List.mem_append]; exact Or.inr (Or.inr (starTable_S_hub c a ys))

theorem starTable_S_leaf (c : V) {y : V} : ∀ ys : List V, y ∈ ys → (y, c) ∈ starTable_S t c ys ∧ ∀ a, (y, t a) ∈ starTable_S t c ys
  | [], h => by simp at h
  | z :: ys, h => by
      rcases List.mem_cons.1 h with rfl | h
      · refine ⟨by simp [starTable_S], fun a => ?_⟩
        rw [starTable_S, List.mem_cons, List.mem_append]
        refine Or.inr (Or.inl ?_)
        fin_cases a <;> simp
      · obtain ⟨h1, h2⟩ := starTable_S_leaf c ys h
        simp only [starTable_S, List.mem_cons, List.mem_append]
        exact ⟨Or.inr (Or.inr h1), fun a => Or.inr (Or.inr (h2 a))⟩

/-- Every edge is absorbed in its slot; parallel edges are added up, and a slot without edges has weight 0. -/
theorem starTable_slots (sl : List (V × V)) (hn : sl.Nodup) : ∀ es : List (V × V × ℝ),
    (∀ e ∈ es, 0 ≤ e.2.2 ∧ ((e.1, e.2.1) ∈ sl ∨ (e.2.1, e.1) ∈ sl)) → ∃ g : V × V → ℝ, (∀ p, 0 ≤ g p) ∧
      ∀ l : V → V, run t es l = run t (sl.map fun p => (p.1, p.2, g p)) l
  | [], _ => ⟨fun _ => 0, fun _ => le_refl _, fun l => by
      have := run_zeros t (sl.map fun p => (p.1, p.2, (0:ℝ))) [] (by
        intro e he; obtain ⟨p, _, rfl⟩ := List.mem_map.1 he; rfl) l
      rw [List.append_nil] at this
      exact this.symm⟩
  | (x, y, c) :: es, h => by
      obtain ⟨g, hg, hr⟩ := starTable_slots sl hn es fun e he => h e (by simp [he])
      obtain ⟨hc, hs⟩ := h (x, y, c) (by simp)
      have hnn : ∀ q : V × V, ∀ p, 0 ≤ g p + if p = q then c else 0 := by
        intro q p
        have := hg p
        have hc : 0 ≤ c := hc
        split_ifs <;> positivity
      rcases hs with hs | hs
      · exact ⟨fun p => g p + if p = (x, y) then c else 0, hnn _, fun l => by
          rw [run_cons_congr hr, run_absorb t g c (x, y) sl hn hs l]⟩
      · exact ⟨fun p => g p + if p = (y, x) then c else 0, hnn _, fun l => by
          rw [run_cons_congr hr, run_flip, run_absorb t g c (y, x) sl hn hs l]⟩

end Run

/-! ## The graph -/

open scoped Classical in
theorem star_table_pf : star_table_st.{u, v} := by
  intro V E _ G w t ht hw L I c hcI hd he hstar
  have htI : ∀ a, ∀ y ∈ I, t a ≠ y := fun a y hy h =>
    Finset.disjoint_left.1 hd hy (h ▸ Finset.mem_image_of_mem t (Finset.mem_univ a))
  set ys : List V := (I.erase c).toList with hys
  have hmem : ∀ y, y ∈ ys ↔ y ≠ c ∧ y ∈ I := fun y => by rw [hys, Finset.mem_toList, Finset.mem_erase]
  have hyn : ys.Nodup := Finset.nodup_toList _
  have hsn : (starTable_S t c ys).Nodup := starTable_S_nodup ht (fun a => htI a c hcI) ys hyn fun y hy => ((hmem y).1 hy).1
  have hD : ∀ v, v ∈ I ∪ univ.image t → v ∈ I ∨ ∃ a, t a = v := by intro v; simp
  have hin : ∀ v ∈ I, ∀ a, (v, t a) ∈ starTable_S t c ys := by
    intro v hv a
    by_cases h : v = c
    · subst h; exact starTable_S_hub _ a ys
    · exact (starTable_S_leaf c ys ((hmem v).2 ⟨h, hv⟩)).2 a
  obtain ⟨g, hg, hr⟩ := starTable_slots (t := t) (starTable_S t c ys) hsn (L.toList.map fun e => (G.src e, G.dst e, w e)) (by
    intro p hp
    obtain ⟨e, hm, rfl⟩ := List.mem_map.1 hp
    refine ⟨hw e, ?_⟩
    have hm := Finset.mem_toList.1 hm
    obtain ⟨h1, h2, h3⟩ := he e hm
    have hne := G.loopless e
    change (G.src e, G.dst e) ∈ starTable_S t c ys ∨ (G.dst e, G.src e) ∈ starTable_S t c ys
    rcases hD _ h2 with h2 | ⟨a, h2⟩ <;> rcases hD _ h3 with h3 | ⟨b, h3⟩
    · rcases hstar e hm h2 h3 with h | h
      · rw [h] at hne ⊢
        exact Or.inr (starTable_S_leaf c ys ((hmem _).2 ⟨hne.symm, h3⟩)).1
      · rw [h] at hne ⊢
        exact Or.inl (starTable_S_leaf c ys ((hmem _).2 ⟨hne, h2⟩)).1
    · rw [← h3]; exact Or.inl (hin _ h2 b)
    · rw [← h2]; exact Or.inr (hin _ h3 a)
    · rcases h1 with h1 | h1
      · exact absurd h2 (htI a _ h1)
      · exact absurd h3 (htI b _ h1))
  refine ⟨ys.map fun y => (fun i => g (y, t i), g (y, c)), fun i => g (c, t i), ?_, fun i => hg _, ?_⟩
  · intro x hx
    obtain ⟨y, _, rfl⟩ := List.mem_map.1 hx
    exact ⟨fun i => hg _, hg _⟩
  · have e1 : tabOn G w L t = run t (L.toList.map fun e => (G.src e, G.dst e, w e)) (id : V → V) := by
      rw [← tabOn_eq_run G w t L.toList L.nodup_toList, Finset.toList_toFinset]
    rw [e1, hr, starTable_S_map]
    exact starTable_star ht (fun a => htI a c hcI) _ _ ys hyn (fun y hy => ⟨((hmem y).1 hy).1, fun a => htI a y ((hmem y).1 hy).2⟩) _

end Stars
