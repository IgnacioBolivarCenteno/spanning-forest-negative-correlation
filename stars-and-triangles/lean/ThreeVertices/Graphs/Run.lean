import ThreeVertices.CubeStatements

/-! # The computable tables `run`: order, relabelling, parallel edges, signs, continuity -/

open KGW KGW.PS Finset

namespace Three
namespace SmallGraphAux

variable {U U' L L' : Type*} [DecidableEq L] [DecidableEq L']

theorem mergeL_eq_iff (l : U → L) (x y z w : U) : mergeL l x y z = mergeL l x y w ↔
    l z = l w ∨ (l z = l x ∧ l y = l w) ∨ (l z = l y ∧ l x = l w) := by
  unfold mergeL; split_ifs with h1 h2 h2 <;> grind

/-- The two labellings have the same classes on `D`, up to `φ`. -/
def KE (D : Set U) (φ : U → U') (l : U → L) (l' : U' → L') : Prop :=
  ∀ x ∈ D, ∀ y ∈ D, (l x = l y ↔ l' (φ x) = l' (φ y))

theorem KE.merge {D : Set U} {φ : U → U'} {l : U → L} {l' : U' → L'} (h : KE D φ l l') {x y : U}
    (hx : x ∈ D) (hy : y ∈ D) : KE D φ (mergeL l x y) (mergeL l' (φ x) (φ y)) := by
  intro z hz w hw
  rw [mergeL_eq_iff, mergeL_eq_iff, h z hz w hw, h z hz x hx, h y hy w hw, h z hz y hy, h x hx w hw]

theorem patl_congr {t : Fin 4 → U} {t' : Fin 4 → U'} {l : U → L} {l' : U' → L'}
    (h : ∀ i j, l (t i) = l (t j) ↔ l' (t' i) = l' (t' j)) : patl t l = patl t' l' := by
  have : ∀ i j, decide (l (t i) = l (t j)) = decide (l' (t' i) = l' (t' j)) :=
    fun i j => decide_eq_decide.2 (h i j)
  simp only [patl, this]

theorem run_map {D : Set U} {φ : U → U'} {t : Fin 4 → U} (ht : ∀ a, t a ∈ D) :
    ∀ (es : List (U × U × ℝ)), (∀ e ∈ es, e.1 ∈ D ∧ e.2.1 ∈ D) → ∀ (l : U → L) (l' : U' → L'), KE D φ l l' →
      run t es l = run (φ ∘ t) (es.map fun e => (φ e.1, φ e.2.1, e.2.2)) l'
  | [], _, l, l', h => by
      funext k
      simp only [run, List.map_nil]
      rw [patl_congr (t' := φ ∘ t) (l' := l') fun i j => h _ (ht i) _ (ht j)]
  | (x, y, c) :: es, he, l, l', h => by
      have hxy := he (x, y, c) (by simp)
      have he' : ∀ e ∈ es, e.1 ∈ D ∧ e.2.1 ∈ D := fun e h => he e (by simp [h])
      funext k
      simp only [run, List.map_cons]
      rw [← run_map ht es he' l l' h, ← run_map ht es he' _ _ (h.merge hxy.1 hxy.2)]
      simp only [h x hxy.1 y hxy.2]

theorem run_congr (t : Fin 4 → U) (es : List (U × U × ℝ)) {l : U → L} {l' : U → L'}
    (h : ∀ x y, l x = l y ↔ l' x = l' y) : run t es l = run t es l' := by
  have := run_map (D := Set.univ) (φ := id) (t := t) (fun _ => trivial) es (fun _ _ => ⟨trivial, trivial⟩) l l'
    (fun x _ y _ => h x y)
  simpa using this

theorem run_cons_congr {t : Fin 4 → U} {es es' : List (U × U × ℝ)} (h : ∀ l : U → L, run t es l = run t es' l)
    (e : U × U × ℝ) (l : U → L) : run t (e :: es) l = run t (e :: es') l := by
  funext k; simp only [run, h]

theorem run_swap (t : Fin 4 → U) (e f : U × U × ℝ) (es : List (U × U × ℝ)) (l : U → L) :
    run t (e :: f :: es) l = run t (f :: e :: es) l := by
  obtain ⟨x, y, c⟩ := e
  obtain ⟨x', y', c'⟩ := f
  funext k
  have key : run t es (mergeL (mergeL l x y) x' y') = run t es (mergeL (mergeL l x' y') x y) := by
    apply run_congr
    intro z w
    simp only [mergeL_eq_iff]
    grind
  simp only [run, mergeL_eq_iff, key]
  by_cases h1 : l x = l y <;> by_cases h2 : l x' = l y'
  · simp [h1, h2]
  · have : l x = l y ∨ l x = l x' ∧ l y' = l y ∨ l x = l y' ∧ l x' = l y := Or.inl h1
    simp only [ite_eq_left this, ite_eq_left h1, ite_eq_right h2]; ring
  · have : l x' = l y' ∨ l x' = l x ∧ l y = l y' ∨ l x' = l y ∧ l x = l y' := Or.inl h2
    simp only [ite_eq_left this, ite_eq_right h1, ite_eq_left h2]; ring
  · have : (l x' = l y' ∨ l x' = l x ∧ l y = l y' ∨ l x' = l y ∧ l x = l y') ↔
        (l x = l y ∨ l x = l x' ∧ l y' = l y ∨ l x = l y' ∧ l x' = l y) := by grind
    simp only [this, ite_eq_right h1, ite_eq_right h2]
    split_ifs <;> ring

theorem run_perm (t : Fin 4 → U) {es es' : List (U × U × ℝ)} (h : es.Perm es') :
    ∀ l : U → L, run t es l = run t es' l := by
  induction h with
  | nil => exact fun _ => rfl
  | cons e _ ih => exact run_cons_congr ih e
  | swap e f es => exact run_swap t f e es
  | trans _ _ ih1 ih2 => exact fun l => (ih1 l).trans (ih2 l)

theorem run_flip (t : Fin 4 → U) (x y : U) (c : ℝ) (es : List (U × U × ℝ)) (l : U → L) :
    run t ((x, y, c) :: es) l = run t ((y, x, c) :: es) l := by
  funext k
  have key : run t es (mergeL l x y) = run t es (mergeL l y x) := by
    apply run_congr
    intro z w
    simp only [mergeL_eq_iff]
    grind
  simp only [run, key, eq_comm (a := l x)]

/-- Orientation does not matter. -/
theorem run_flips (t : Fin 4 → U) (P : U → U → Bool) : ∀ (es : List (U × U × ℝ)) (l : U → L),
    run t es l = run t (es.map fun e => if P e.1 e.2.1 then (e.2.1, e.1, e.2.2) else e) l
  | [], _ => rfl
  | (x, y, c) :: es, l => by
      rw [run_cons_congr (run_flips t P es) (x, y, c) l, List.map_cons]
      by_cases h : P x y
      · simp only [h, ite_true]; exact run_flip t x y c _ l
      · simp only [h, ite_false, Bool.false_eq_true]

theorem run_zero (t : Fin 4 → U) (x y : U) (es : List (U × U × ℝ)) (l : U → L) :
    run t ((x, y, 0) :: es) l = run t es l := by
  funext k; simp [run]

/-- Edges of weight 0 at the front can be dropped. -/
theorem run_zeros (t : Fin 4 → U) : ∀ (zs es : List (U × U × ℝ)), (∀ e ∈ zs, e.2.2 = 0) → ∀ l : U → L,
    run t (zs ++ es) l = run t es l
  | [], _, _, _ => rfl
  | (x, y, c) :: zs, es, h, l => by
      have : c = 0 := h (x, y, c) (by simp)
      subst this
      rw [List.cons_append, run_zero]
      exact run_zeros t zs es (fun e he => h e (by simp [he])) l

theorem run_parallel (t : Fin 4 → U) (x y : U) (c c' : ℝ) (es : List (U × U × ℝ)) (l : U → L) :
    run t ((x, y, c) :: (x, y, c') :: es) l = run t ((x, y, c' + c) :: es) l := by
  funext k
  have : mergeL l x y x = mergeL l x y y := by rw [mergeL_eq_iff]; grind
  simp only [run, this, ite_true]
  split_ifs <;> ring

/-- An edge parallel to a slot of the list is added to its weight. -/
theorem run_absorb [DecidableEq U] (t : Fin 4 → U) (g : U × U → ℝ) (c : ℝ) (q : U × U) : ∀ (sl : List (U × U)), sl.Nodup →
    q ∈ sl → ∀ l : U → L, run t ((q.1, q.2, c) :: sl.map fun p => (p.1, p.2, g p)) l =
      run t (sl.map fun p => (p.1, p.2, g p + if p = q then c else 0)) l
  | [], _, h, _ => by simp at h
  | p :: sl, hn, h, l => by
      rw [List.nodup_cons] at hn
      rw [List.map_cons, List.map_cons]
      by_cases hp : p = q
      · subst hp
        rw [run_parallel, ite_eq_left rfl]
        congr 2
        apply List.map_congr_left
        intro r hr
        have : r ≠ p := fun h => hn.1 (h ▸ hr)
        simp [this]
      · rw [run_swap, ite_eq_right hp, add_zero]
        refine run_cons_congr (run_absorb t g c q sl hn.2 ?_) _ l
        rcases List.mem_cons.1 h with h | h
        · exact absurd h.symm hp
        · exact h

/-! ## Signs -/

theorem run_nonneg (t : Fin 4 → U) : ∀ (es : List (U × U × ℝ)), (∀ e ∈ es, 0 ≤ e.2.2) → ∀ (l : U → L) k, 0 ≤ run t es l k
  | [], _, l, k => by simp only [run]; split_ifs <;> norm_num
  | (x, y, c) :: es, h, l, k => by
      have h' : ∀ e ∈ es, 0 ≤ e.2.2 := fun e he => h e (by simp [he])
      have hc : 0 ≤ c := h (x, y, c) (by simp)
      have h1 := run_nonneg t es h' l k
      have h2 := run_nonneg t es h' (mergeL l x y) k
      simp only [run]; split_ifs <;> positivity

/-- The empty forest. -/
theorem run_ge (t : Fin 4 → U) : ∀ (es : List (U × U × ℝ)), (∀ e ∈ es, 0 ≤ e.2.2) → ∀ (l : U → L) k,
    (if patl t l = k then (1:ℝ) else 0) ≤ run t es l k
  | [], _, l, k => le_refl _
  | (x, y, c) :: es, h, l, k => by
      have h' : ∀ e ∈ es, 0 ≤ e.2.2 := fun e he => h e (by simp [he])
      have hc : 0 ≤ c := h (x, y, c) (by simp)
      have h1 := run_ge t es h' l k
      have h2 := mul_nonneg hc (run_nonneg t es h' (mergeL l x y) k)
      refine h1.trans ?_
      simp only [run]
      split_ifs <;> linarith

/-- Weight of the partitions that join `a` and `b`. -/
def Jn (a b : Fin 4) (T : Tab) : ℝ := ∑ k, if rep k a = rep k b then T k else 0

theorem pat_rep : ∀ b01 b02 b03 b12 b13 b23 : Bool,
    ((!(b01 && b02) || b12) && (!(b01 && b12) || b02) && (!(b02 && b12) || b01) &&
     (!(b01 && b03) || b13) && (!(b01 && b13) || b03) && (!(b03 && b13) || b01) &&
     (!(b02 && b03) || b23) && (!(b02 && b23) || b03) && (!(b03 && b23) || b02) &&
     (!(b12 && b13) || b23) && (!(b12 && b23) || b13) && (!(b13 && b23) || b12)) = true →
    (b01 = decide (rep (pat b01 b02 b03 b12 b13 b23) 0 = rep (pat b01 b02 b03 b12 b13 b23) 1)) ∧
    (b02 = decide (rep (pat b01 b02 b03 b12 b13 b23) 0 = rep (pat b01 b02 b03 b12 b13 b23) 2)) ∧
    (b03 = decide (rep (pat b01 b02 b03 b12 b13 b23) 0 = rep (pat b01 b02 b03 b12 b13 b23) 3)) ∧
    (b12 = decide (rep (pat b01 b02 b03 b12 b13 b23) 1 = rep (pat b01 b02 b03 b12 b13 b23) 2)) ∧
    (b13 = decide (rep (pat b01 b02 b03 b12 b13 b23) 1 = rep (pat b01 b02 b03 b12 b13 b23) 3)) ∧
    (b23 = decide (rep (pat b01 b02 b03 b12 b13 b23) 2 = rep (pat b01 b02 b03 b12 b13 b23) 3)) := by
  decide +kernel

/-- The partition determines the classes on the terminals. -/
theorem rep_patl (t : Fin 4 → U) (l : U → L) (i j : Fin 4) :
    l (t i) = l (t j) ↔ rep (patl t l) i = rep (patl t l) j := by
  have h := pat_rep (l (t 0) = l (t 1)) (l (t 0) = l (t 2)) (l (t 0) = l (t 3)) (l (t 1) = l (t 2))
    (l (t 1) = l (t 3)) (l (t 2) = l (t 3))
    ?_
  swap
  · simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_true_eq,
      decide_eq_false_iff_not]
    repeat' apply And.intro
    all_goals grind
  simp only [decide_eq_decide] at h
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  change _ ↔ rep (pat _ _ _ _ _ _) i = rep (pat _ _ _ _ _ _) j
  fin_cases i <;> fin_cases j <;> first | exact iff_of_true rfl rfl | assumption | rwa [eq_comm, eq_comm (a := rep _ _)]

theorem Jn_nonneg (a b : Fin 4) {T : Tab} (h : ∀ k, 0 ≤ T k) : 0 ≤ Jn a b T :=
  Finset.sum_nonneg fun k _ => by split_ifs; exacts [h k, le_refl _]

/-- If no cut separates `t a` from `t b`, then some forest joins them. -/
theorem Jn_pos (t : Fin 4 → U) (a b : Fin 4) : ∀ (es : List (U × U × ℝ)), (∀ e ∈ es, 0 ≤ e.2.2) → ∀ l : U → L,
    (∀ f : U → Prop, (∀ x y, l x = l y → (f x ↔ f y)) → (∀ e ∈ es, 0 < e.2.2 → (f e.1 ↔ f e.2.1)) → (f (t a) ↔ f (t b))) →
    0 < Jn a b (run t es l)
  | [], _, l, h => by
      have h1 : l (t a) = l (t b) := by
        have := h (fun x => l x = l (t a)) (fun x y hxy => by simp only [hxy]) (by simp)
        exact (this.1 rfl).symm
      have h2 := (rep_patl t l a b).1 h1
      unfold Jn
      refine lt_of_lt_of_le one_pos ?_
      refine le_trans ?_ (Finset.single_le_sum (f := fun k => if rep k a = rep k b then run t [] l k else 0) ?_
        (Finset.mem_univ (patl t l)))
      · simp [run, h2]
      · intro k _
        have := run_nonneg t [] (by simp) l k
        split_ifs; exacts [this, le_refl _]
  | (x, y, c) :: es, hp, l, h => by
      have h' : ∀ e ∈ es, 0 ≤ e.2.2 := fun e he => hp e (by simp [he])
      have hc : 0 ≤ c := hp (x, y, c) (by simp)
      have e : Jn a b (run t ((x, y, c) :: es) l) = Jn a b (run t es l) +
          if l x = l y then 0 else c * Jn a b (run t es (mergeL l x y)) := by
        unfold Jn
        split_ifs with hl
        · simp [run, hl]
        · rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ => ?_
          simp only [run, ite_eq_right hl]
          split_ifs <;> ring
      rw [e]
      have n1 := Jn_nonneg a b (run_nonneg t es h' l)
      have n2 := Jn_nonneg a b (run_nonneg t es h' (mergeL l x y))
      by_cases hl : l x = l y
      · rw [ite_eq_left hl, add_zero]
        refine Jn_pos t a b es h' l fun f h1 h2 => h f h1 fun e he => ?_
        rcases List.mem_cons.1 he with rfl | he
        · exact fun _ => h1 _ _ hl
        · exact h2 e he
      · rw [ite_eq_right hl]
        rcases hc.eq_or_lt with rfl | hc
        · rw [zero_mul, add_zero]
          refine Jn_pos t a b es h' l fun f h1 h2 => h f h1 fun e he => ?_
          rcases List.mem_cons.1 he with rfl | he
          · exact fun h0 => absurd h0 (lt_irrefl _)
          · exact h2 e he
        · have : 0 < Jn a b (run t es (mergeL l x y)) := by
            refine Jn_pos t a b es h' _ fun f h1 h2 => h f (fun z w hzw => h1 z w ?_) fun e he => ?_
            · rw [mergeL_eq_iff]; exact Or.inl hzw
            · rcases List.mem_cons.1 he with rfl | he
              · exact fun _ => h1 _ _ (by rw [mergeL_eq_iff]; grind)
              · exact h2 e he
          positivity

/-! ## Continuity -/

theorem run_cont {P : Type*} [TopologicalSpace P] (t : Fin 4 → U) : ∀ (es : List (U × U × (P → ℝ))),
    (∀ e ∈ es, Continuous e.2.2) → ∀ l : U → L, Continuous fun p => run t (es.map fun e => (e.1, e.2.1, e.2.2 p)) l
  | [], _, l => by simp only [List.map_nil]; exact continuous_const
  | (x, y, c) :: es, h, l => by
      have h' : ∀ e ∈ es, Continuous e.2.2 := fun e he => h e (by simp [he])
      have hc : Continuous c := h (x, y, c) (by simp)
      have h1 := run_cont t es h' l
      have h2 := run_cont t es h' (mergeL l x y)
      refine continuous_pi fun k => ?_
      simp only [List.map_cons, run]
      refine ((continuous_apply k).comp h1).add ?_
      split_ifs
      · exact continuous_const
      · exact hc.mul ((continuous_apply k).comp h2)

/-! ## Terminals permuted, terminal edges -/

theorem permT_fact : ∀ (σ : Equiv.Perm (Fin 4)) (m k : Fin 15),
    patl id (rep m ∘ σ) = k ↔ m = patl id (rep k ∘ σ.symm) := by decide +kernel

theorem run_permT (σ : Equiv.Perm (Fin 4)) (t : Fin 4 → U) : ∀ (es : List (U × U × ℝ)) (l : U → L),
    run (t ∘ σ) es l = permT σ (run t es l)
  | [], l => by
      funext k
      have h : patl (t ∘ σ) l = patl id (rep (patl t l) ∘ σ) := by
        apply patl_congr
        intro i j
        exact rep_patl t l (σ i) (σ j)
      simp only [run, permT, h, permT_fact]
  | (x, y, c) :: es, l => by
      funext k
      simp only [run, permT, run_permT σ t es]

/-- The partition after uniting the classes of `i` and `j`, if they are different. -/
def joinp (i j : Fin 4) (p : Fin 15) : Option (Fin 15) :=
  if rep p i = rep p j then none else some (patl id (mergeL (rep p) i j))

/-- A terminal edge added to a table, uniform description of `ed0, ..., ed5`. -/
def edG (i j : Fin 4) (w : ℝ) (T : Tab) : Tab := fun k => T k + w * ∑ p, if joinp i j p = some k then T p else 0

theorem edG_run (i j : Fin 4) (w : ℝ) (t : Fin 4 → U) : ∀ (es : List (U × U × ℝ)) (l : U → L),
    edG i j w (run t es l) = run t (es ++ [(t i, t j, w)]) l
  | [], l => by
      funext k
      have h : patl t (mergeL l (t i) (t j)) = patl id (mergeL (rep (patl t l)) i j) := by
        apply patl_congr
        intro a b
        simp only [mergeL_eq_iff, rep_patl t l, id]
      have h2 : (∑ p, if joinp i j p = some k then run t [] l p else 0) =
          if joinp i j (patl t l) = some k then 1 else 0 := by
        rw [Finset.sum_eq_single (patl t l)]
        · simp [run]
        · intro b _ hb
          simp [run, hb.symm]
        · simp
      change run t [] l k + w * (∑ p, if joinp i j p = some k then run t [] l p else 0) = _
      rw [h2]
      simp only [List.nil_append, run, h, joinp, rep_patl t l i j]
      by_cases h3 : rep (patl t l) i = rep (patl t l) j
      · simp [h3]
      · simp [h3]
  | (x, y, c) :: es, l => by
      funext k
      have h1 := congrFun (edG_run i j w t es l) k
      have h2 := congrFun (edG_run i j w t es (mergeL l x y)) k
      simp only [List.cons_append, run, ← h1, ← h2]
      by_cases hl : l x = l y
      · simp [edG, hl]
      · simp only [edG, ite_eq_right hl]
        have : (∑ p, if joinp i j p = some k then run t es l p + c * run t es (mergeL l x y) p else 0) =
            (∑ p, if joinp i j p = some k then run t es l p else 0) +
            c * ∑ p, if joinp i j p = some k then run t es (mergeL l x y) p else 0 := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun p _ => ?_
          split_ifs <;> ring
        rw [this]; ring

theorem edG_of {i j : Fin 4} (S : Fin 15 → Finset (Fin 15))
    (h : ∀ k, (univ.filter fun p => joinp i j p = some k) = S k) (w : ℝ) (T : Tab) :
    edG i j w T = fun k => T k + w * ∑ p ∈ S k, T p := by
  funext k; simp only [edG, ← h, Finset.sum_filter]

theorem ed0_eq (w : ℝ) (T : Tab) : ed0 w T = edG 0 1 w T := by
  rw [edG_of ![{5,6,8,9}, {7,10}, {11,12}, {13}, {14}, ∅, ∅, ∅, ∅, ∅, ∅, ∅, ∅, ∅, ∅] (by decide +kernel)]
  funext k; fin_cases k <;> simp [ed0, -mul_eq_mul_left_iff, -add_right_inj] <;> ring
theorem ed1_eq (w : ℝ) (T : Tab) : ed1 w T = edG 0 2 w T := by
  rw [edG_of ![{2,3,8,9}, {4,10}, ∅, ∅, ∅, {11,13}, {12}, {14}, ∅, ∅, ∅, ∅, ∅, ∅, ∅] (by decide +kernel)]
  funext k; fin_cases k <;> simp [ed1, -mul_eq_mul_left_iff, -add_right_inj] <;> ring
theorem ed2_eq (w : ℝ) (T : Tab) : ed2 w T = edG 0 3 w T := by
  rw [edG_of ![{1,3,6,9}, ∅, {4,12}, ∅, ∅, {7,13}, ∅, ∅, {10}, ∅, ∅, {14}, ∅, ∅, ∅] (by decide +kernel)]
  funext k; fin_cases k <;> simp [ed2, -mul_eq_mul_left_iff, -add_right_inj] <;> ring
theorem ed3_eq (w : ℝ) (T : Tab) : ed3 w T = edG 1 2 w T := by
  rw [edG_of ![{2,3,5,6}, {4,7}, ∅, ∅, ∅, ∅, ∅, ∅, {11}, {12,13}, {14}, ∅, ∅, ∅, ∅] (by decide +kernel)]
  funext k; fin_cases k <;> simp [ed3, -mul_eq_mul_left_iff, -add_right_inj] <;> ring
theorem ed4_eq (w : ℝ) (T : Tab) : ed4 w T = edG 1 3 w T := by
  rw [edG_of ![{1,3,5,8}, ∅, {4,11}, ∅, ∅, ∅, {7}, ∅, ∅, {10,13}, ∅, ∅, {14}, ∅, ∅] (by decide +kernel)]
  funext k; fin_cases k <;> simp [ed4, -mul_eq_mul_left_iff, -add_right_inj] <;> ring
theorem ed5_eq (w : ℝ) (T : Tab) : ed5 w T = edG 2 3 w T := by
  rw [edG_of ![{1,2,6,8}, ∅, ∅, {4}, ∅, {7,11}, ∅, ∅, ∅, {10,12}, ∅, ∅, ∅, {14}, ∅] (by decide +kernel)]
  funext k; fin_cases k <;> simp [ed5, -mul_eq_mul_left_iff, -add_right_inj] <;> ring

/-- Terminal edges are further edges of the list. -/
theorem ad_run (v : Fin 6 → ℝ) (t : Fin 4 → U) (es : List (U × U × ℝ)) (l : U → L) : ad v (run t es l) =
    run t (es ++ [(t 0, t 1, v 0), (t 0, t 2, v 1), (t 0, t 3, v 2), (t 1, t 2, v 3), (t 1, t 3, v 4), (t 2, t 3, v 5)]) l := by
  simp only [ad, edAll, ed0_eq, ed1_eq, ed2_eq, ed3_eq, ed4_eq, ed5_eq, edG_run, List.append_assoc, List.cons_append,
    List.nil_append]

end SmallGraphAux
end Three
