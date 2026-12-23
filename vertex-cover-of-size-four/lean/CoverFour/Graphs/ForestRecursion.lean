import CoverFour.Statements

/-!
# Forest sums as a recursion over a list of edges, for any observable; stars with parallel edges
-/

open ForestCorrelations Finset
open scoped Classical

namespace CoverFour
namespace GraphModel
universe u v

section Run
variable {U L ι : Type*} [DecidableEq L]

/-- Unite the classes of `x` and `y`. -/
def mg (l : U → L) (x y : U) : U → L := fun z => if l z = l y then l x else l z

theorem mg_eq_iff (l : U → L) (x y z w : U) : mg l x y z = mg l x y w ↔
    l z = l w ∨ (l z = l x ∧ l y = l w) ∨ (l z = l y ∧ l x = l w) := by
  unfold mg; split_ifs <;> grind

/-- Sum over the forests of a list of weighted edges, starting from the classes of `l`, evaluated by `F`. -/
def runG : List (U × U × ℝ) → ((U → L) → ℝ) → (U → L) → ℝ
  | [], F, l => F l
  | e :: es, F, l => runG es F l + if l e.1 = l e.2.1 then 0 else e.2.2 * runG es F (mg l e.1 e.2.1)

theorem runG_append (F : (U → L) → ℝ) : ∀ (es es' : List (U × U × ℝ)) (l : U → L),
    runG (es ++ es') F l = runG es (runG es' F) l
  | [], _, _ => rfl
  | e :: es, es', l => by simp only [List.cons_append, runG, runG_append F es es']

/-- The hub `u` can be joined to the classes of the `τ i`, `i ∈ S`, without a cycle. -/
def Ind (l : U → L) (u : U) (τ : ι → U) (S : Finset ι) : Prop :=
  (∀ i ∈ S, l (τ i) ≠ l u) ∧ ∀ i ∈ S, ∀ j ∈ S, l (τ i) = l (τ j) → i = j
/-- The classes after joining `u` to the classes of the `τ i`, `i ∈ S`. -/
noncomputable def jU (l : U → L) (u : U) (τ : ι → U) (S : Finset ι) : U → L :=
  fun z => if ∃ i ∈ S, l (τ i) = l z then l u else l z

theorem jU_empty (l : U → L) (u : U) (τ : ι → U) : jU l u τ ∅ = l := by funext z; simp [jU]

/-- Total weight of the edges to `τ i`. -/
noncomputable def wt (es : List (ι × ℝ)) (i : ι) : ℝ := (es.map fun e => if e.1 = i then e.2 else 0).sum

theorem wt_cons (e : ι × ℝ) (es : List (ι × ℝ)) (i : ι) : wt (e :: es) i = wt es i + if i = e.1 then e.2 else 0 := by
  simp only [wt, List.map_cons, List.sum_cons, eq_comm (a := i)]; ring

theorem ind_insert (l : U → L) (u : U) (τ : ι → U) (i : ι) (S : Finset ι) (hi : i ∉ S) :
    Ind l u τ (insert i S) ↔ l u ≠ l (τ i) ∧ Ind (mg l u (τ i)) u τ S := by
  unfold Ind
  simp only [ne_eq, mg_eq_iff, mem_insert, forall_eq_or_imp]
  grind

theorem jU_insert (l : U → L) (u : U) (τ : ι → U) (i : ι) (S : Finset ι) (hi : i ∉ S) (h : Ind l u τ (insert i S)) :
    jU (mg l u (τ i)) u τ S = jU l u τ (insert i S) := by
  obtain ⟨h1, h2⟩ := h
  have hu : ¬ l u = l (τ i) := fun h => h1 i (mem_insert_self _ _) h.symm
  have e1 : mg l u (τ i) u = l u := by unfold mg; exact ite_self _
  have e2 : ∀ j ∈ S, mg l u (τ i) (τ j) = l (τ j) := by
    intro j hj
    have : l (τ j) ≠ l (τ i) := fun h => hi (h2 j (mem_insert_of_mem hj) i (mem_insert_self _ _) h ▸ hj)
    unfold mg; rw [ite_eq_right this]
  funext z
  unfold jU
  rw [e1]
  by_cases hz : l z = l (τ i)
  · have e3 : mg l u (τ i) z = l u := by unfold mg; rw [ite_eq_left hz]
    rw [e3, ite_self, ite_eq_left ⟨i, mem_insert_self _ _, hz.symm⟩]
  · have e3 : mg l u (τ i) z = l z := by unfold mg; rw [ite_eq_right hz]
    rw [e3]
    have : (∃ j ∈ S, mg l u (τ i) (τ j) = l z) ↔ ∃ j ∈ insert i S, l (τ j) = l z := by
      constructor
      · rintro ⟨j, hj, hh⟩; exact ⟨j, mem_insert_of_mem hj, by rw [← hh, e2 j hj]⟩
      · rintro ⟨j, hj, hh⟩
        rcases mem_insert.1 hj with rfl | hj
        · exact absurd hh.symm hz
        · exact ⟨j, hj, by rw [e2 j hj, hh]⟩
    simp only [this]

variable [Fintype ι]

/-- A star with centre `u`; several edges may end at the same `τ i`. -/
theorem runG_star (F : (U → L) → ℝ) (u : U) (τ : ι → U) : ∀ (es : List (ι × ℝ)) (l : U → L),
    runG (es.map fun e => (u, τ e.1, e.2)) F l =
      ∑ S : Finset ι, if Ind l u τ S then (∏ i ∈ S, wt es i) * F (jU l u τ S) else 0
  | [], l => by
      rw [Finset.sum_eq_single ∅]
      · simp [runG, Ind, jU_empty]
      · intro S _ hS
        obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.2 hS
        rw [Finset.prod_eq_zero hi (by simp [wt])]; simp
      · simp
  | (i, c) :: es, l => by
      have e1 := runG_star F u τ es l
      have e2 := runG_star F u τ es (mg l u (τ i))
      simp only [List.map_cons, runG]
      rw [e1, e2]
      -- split the sets by whether they contain `i`
      have split : ∀ g : Finset ι → ℝ, ∑ S : Finset ι, g S =
          ∑ S ∈ (univ.erase i).powerset, g S + ∑ S ∈ (univ.erase i).powerset, g (insert i S) := by
        intro g
        rw [← Finset.sum_powerset_insert (Finset.notMem_erase i univ), Finset.insert_erase (mem_univ i), Finset.powerset_univ]
      have hS : ∀ S ∈ (univ.erase i).powerset, i ∉ S := fun S h h2 =>
        Finset.notMem_erase i univ (Finset.mem_powerset.1 h h2)
      rw [split fun S => if Ind l u τ S then (∏ i ∈ S, wt es i) * F (jU l u τ S) else 0,
        split fun S => if Ind l u τ S then (∏ j ∈ S, wt ((i, c) :: es) j) * F (jU l u τ S) else 0,
        split fun S => if Ind (mg l u (τ i)) u τ S then (∏ i ∈ S, wt es i) * F (jU (mg l u (τ i)) u τ S) else 0]
      have z : ∀ S, (if Ind (mg l u (τ i)) u τ (insert i S) then
          (∏ i ∈ insert i S, wt es i) * F (jU (mg l u (τ i)) u τ (insert i S)) else 0) = 0 := by
        intro S
        rw [ite_eq_right]
        rintro ⟨h, _⟩
        apply h i (mem_insert_self _ _)
        rw [mg_eq_iff]; grind
      simp only [z, Finset.sum_const_zero, add_zero]
      rw [add_assoc]
      congr 1
      · refine Finset.sum_congr rfl fun S h => ?_
        have : ∏ j ∈ S, wt ((i, c) :: es) j = ∏ j ∈ S, wt es j := by
          refine Finset.prod_congr rfl fun j hj => ?_
          have : j ≠ i := fun h2 => hS S h (h2 ▸ hj)
          rw [wt_cons, ite_eq_right this, add_zero]
        rw [this]
      · have : (if l u = l (τ i) then 0 else c * ∑ S ∈ (univ.erase i).powerset,
            if Ind (mg l u (τ i)) u τ S then (∏ i ∈ S, wt es i) * F (jU (mg l u (τ i)) u τ S) else 0) =
            ∑ S ∈ (univ.erase i).powerset, if Ind l u τ (insert i S) then
              c * ((∏ i ∈ S, wt es i) * F (jU l u τ (insert i S))) else 0 := by
          split_ifs with h
          · symm
            refine Finset.sum_eq_zero fun S hh => ?_
            rw [ite_eq_right]
            rw [ind_insert l u τ i S (hS S hh)]; exact fun h2 => h2.1 h
          · rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun S hh => ?_
            by_cases h3 : Ind l u τ (insert i S)
            · rw [ite_eq_left h3, ite_eq_left ((ind_insert l u τ i S (hS S hh)).1 h3).2, jU_insert l u τ i S (hS S hh) h3]
            · rw [ite_eq_right h3, ite_eq_right fun h4 => h3 ((ind_insert l u τ i S (hS S hh)).2 ⟨h, h4⟩), mul_zero]
        rw [this, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun S hh => ?_
        by_cases h3 : Ind l u τ (insert i S)
        · rw [ite_eq_left h3, ite_eq_left h3, ite_eq_left h3, Finset.prod_insert (hS S hh), Finset.prod_insert (hS S hh), wt_cons,
            ite_eq_left rfl]
          have : ∏ j ∈ S, wt ((i, c) :: es) j = ∏ j ∈ S, wt es j := by
            refine Finset.prod_congr rfl fun j hj => ?_
            have : j ≠ i := fun h2 => hS S hh (h2 ▸ hj)
            rw [wt_cons, ite_eq_right this, add_zero]
          rw [this]; ring
        · rw [ite_eq_right h3, ite_eq_right h3, ite_eq_right h3, add_zero]

end Run

/-! ## The mass of a network as a recursion -/

section Mass
variable {V : Type u} {E : Type v} {L : Type*} [DecidableEq L] (G : Network V E) (w : E → ℝ)

theorem run_sum (P : Finset E → Prop) (Q : (V → L) → Prop) (hPQ : ∀ F l, (∀ x y, l x = l y ↔ Conn G F x y) → (P F ↔ Q l))
    (a b : E → V) : ∀ (ls : List E), (∀ e ∈ ls, Link G e (a e) (b e)) → ∀ (F0 : Finset E) (l : V → L), ls.Nodup →
    (∀ e ∈ ls, e ∉ F0) → IsForest G F0 → (∀ x y, l x = l y ↔ Conn G F0 x y) →
    runG (ls.map fun e => (a e, b e, w e)) (fun l => if Q l then 1 else 0) l =
      ∑ F ∈ ls.toFinset.powerset, if IsForest G (F ∪ F0) ∧ P (F ∪ F0) then ∏ e ∈ F, w e else 0
  | [], _, F0, l, _, _, hF, hl => by
      simp [runG, hF, hPQ F0 l hl]
  | e :: ls, hab, F0, l, hn, hd, hF, hl => by
      rw [List.nodup_cons] at hn
      have he : e ∉ F0 := hd e (by simp)
      have hab' : ∀ e ∈ ls, Link G e (a e) (b e) := fun e h => hab e (by simp [h])
      have hd' : ∀ e ∈ ls, e ∉ F0 := fun e h => hd e (by simp [h])
      have hnot : ∀ F ∈ ls.toFinset.powerset, e ∉ F := fun F hF' hm =>
        hn.1 (List.mem_toFinset.1 (Finset.mem_powerset.1 hF' hm))
      have hL := hab e (by simp)
      have hc : l (a e) = l (b e) ↔ Conn G F0 (G.src e) (G.dst e) := by
        rcases hL with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [← h1, ← h2, hl]
        · rw [← h1, ← h2, hl]; exact ⟨conn_symm G, conn_symm G⟩
      rw [List.toFinset_cons, Finset.sum_powerset_insert (by simpa using hn.1)]
      simp only [List.map_cons, runG]
      rw [run_sum P Q hPQ a b ls hab' F0 l hn.2 hd' hF hl]
      congr 1
      split_ifs with h
      · symm
        refine Finset.sum_eq_zero fun F hF' => ?_
        rw [ite_eq_right]
        rintro ⟨h2, _⟩
        rw [Finset.insert_union] at h2
        have h3 : e ∉ F ∪ F0 := by simp [hnot F hF', he]
        exact ((isForest_insert_iff G h3).1 h2).2 (conn_mono G Finset.subset_union_right (hc.1 h))
      · have hF2 : IsForest G (insert e F0) := (isForest_insert_iff G he).2 ⟨hF, fun h2 => h (hc.2 h2)⟩
        have hl2 : ∀ x y, mg l (a e) (b e) x = mg l (a e) (b e) y ↔ Conn G (insert e F0) x y := by
          intro x y
          rw [mg_eq_iff, conn_insert, InsertionConn, ← hl, ← hl, ← hl, ← hl, ← hl]
          rcases hL with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [h1, h2]
          · rw [h1, h2]; tauto
        have hd2 : ∀ g ∈ ls, g ∉ insert e F0 := by
          intro g hg
          rw [Finset.mem_insert, not_or]
          exact ⟨fun h => hn.1 (h ▸ hg), hd' g hg⟩
        rw [run_sum P Q hPQ a b ls hab' (insert e F0) _ hn.2 hd2 hF2 hl2, Finset.mul_sum]
        refine Finset.sum_congr rfl fun F hF' => ?_
        rw [Finset.insert_union, Finset.union_insert, Finset.prod_insert (hnot F hF')]
        split_ifs <;> simp

/-- The mass, when the labels outside the list `ls` have weight 0; every edge may be oriented freely. -/
theorem mass_run [Fintype E] (P : Finset E → Prop) (Q : (V → L) → Prop)
    (hPQ : ∀ F l, (∀ x y, l x = l y ↔ Conn G F x y) → (P F ↔ Q l)) (a b : E → V) (ls : List E) (hn : ls.Nodup)
    (hab : ∀ e ∈ ls, Link G e (a e) (b e)) (h0 : ∀ e ∉ ls, w e = 0) (l : V → L) (hl : Function.Injective l) :
    mass G w P = runG (ls.map fun e => (a e, b e, w e)) (fun l => if Q l then 1 else 0) l := by
  rw [run_sum G w P Q hPQ a b ls hab ∅ l hn (by simp) (isForest_empty G)
    (fun x y => by rw [conn_empty_iff]; exact hl.eq_iff),
    ← massOn_eq_mass_of_zero_outside G w ls.toFinset P (fun e he => h0 e (by simpa using he)), massOn]
  simp
end Mass

end GraphModel
end CoverFour
