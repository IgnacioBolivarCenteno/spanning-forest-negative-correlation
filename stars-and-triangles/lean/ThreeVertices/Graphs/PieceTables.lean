import ThreeVertices.CubeStatements
import ThreeVertices.Graphs.SmallGraphs

/-! # The table of a piece with at most three inner vertices is a table `PT` -/

open KGW KGW.PS ForestCorrelations Finset
open scoped Classical

namespace Three
namespace SmallGraphAux
universe u v
variable {V : Type u} {E : Type v} {L : Type*} [DecidableEq L] (G : Network V E) (w : E → ℝ)

/-- The partition of the terminals by the components of `F`. -/
noncomputable def patc (t : Fin 4 → V) (F : Finset E) : Fin 15 :=
  pat (decide (Conn G F (t 0) (t 1))) (decide (Conn G F (t 0) (t 2))) (decide (Conn G F (t 0) (t 3)))
    (decide (Conn G F (t 1) (t 2))) (decide (Conn G F (t 1) (t 3))) (decide (Conn G F (t 2) (t 3)))

theorem patc_eq (t : Fin 4 → V) (F : Finset E) (l : V → L) (h : ∀ x y, l x = l y ↔ Conn G F x y) : patc G t F = patl t l := by
  unfold patc patl
  have : ∀ i j, decide (Conn G F (t i) (t j)) = decide (l (t i) = l (t j)) := fun i j => decide_eq_decide.2 (h _ _).symm
  simp only [this]

theorem run_sum (t : Fin 4 → V) : ∀ (ls : List E) (F0 : Finset E) (l : V → L), ls.Nodup → (∀ e ∈ ls, e ∉ F0) → IsForest G F0 →
    (∀ x y, l x = l y ↔ Conn G F0 x y) → ∀ k, run t (ls.map fun e => (G.src e, G.dst e, w e)) l k =
      ∑ F ∈ ls.toFinset.powerset, if IsForest G (F ∪ F0) ∧ patc G t (F ∪ F0) = k then ∏ e ∈ F, w e else 0
  | [], F0, l, _, _, hF, hl, k => by
      simp [run, hF, patc_eq G t F0 l hl]
  | e :: ls, F0, l, hn, hd, hF, hl, k => by
      rw [List.nodup_cons] at hn
      have he : e ∉ F0 := hd e (by simp)
      have hd' : ∀ e ∈ ls, e ∉ F0 := fun e h => hd e (by simp [h])
      have hnot : ∀ F ∈ ls.toFinset.powerset, e ∉ F := fun F hF' hm =>
        hn.1 (List.mem_toFinset.1 (Finset.mem_powerset.1 hF' hm))
      rw [List.toFinset_cons, Finset.sum_powerset_insert (by simpa using hn.1)]
      simp only [List.map_cons, run]
      rw [run_sum t ls F0 l hn.2 hd' hF hl k]
      congr 1
      split_ifs with h
      · symm
        refine Finset.sum_eq_zero fun F hF' => ?_
        rw [ite_eq_right]
        rintro ⟨h2, _⟩
        rw [Finset.insert_union] at h2
        have h3 : e ∉ F ∪ F0 := by simp [hnot F hF', he]
        exact ((isForest_insert_iff G h3).1 h2).2 (conn_mono G Finset.subset_union_right ((hl _ _).1 h))
      · have hF2 : IsForest G (insert e F0) := (isForest_insert_iff G he).2 ⟨hF, fun h2 => h ((hl _ _).2 h2)⟩
        have hl2 : ∀ x y, mergeL l (G.src e) (G.dst e) x = mergeL l (G.src e) (G.dst e) y ↔ Conn G (insert e F0) x y := by
          intro x y
          rw [mergeL_eq_iff, conn_insert, InsertionConn, hl, hl, hl, hl, hl]
        have hd2 : ∀ g ∈ ls, g ∉ insert e F0 := by
          intro g hg
          rw [Finset.mem_insert, not_or]
          exact ⟨fun h => hn.1 (h ▸ hg), hd' g hg⟩
        rw [run_sum t ls (insert e F0) _ hn.2 hd2 hF2 hl2 k, Finset.mul_sum]
        refine Finset.sum_congr rfl fun F hF' => ?_
        rw [Finset.insert_union, Finset.union_insert, Finset.prod_insert (hnot F hF')]
        split_ifs <;> simp

/-! ## `tabOn` -/

def Sk : Fin 15 → Finset (Fin 6) :=
  ![{0,1,2,3,4,5}, {0,2,4}, {0,3,5}, {0,1}, {0}, {1,2,3}, {2,5}, {2}, {3,4}, {1,4,5}, {4}, {3}, {5}, {1}, ∅]

theorem bits_fact : ∀ b01 b02 b03 b12 b13 b23 : Bool,
    ((!(b01 && b02) || b12) && (!(b01 && b12) || b02) && (!(b02 && b12) || b01) &&
     (!(b01 && b03) || b13) && (!(b01 && b13) || b03) && (!(b03 && b13) || b01) &&
     (!(b02 && b03) || b23) && (!(b02 && b23) || b03) && (!(b03 && b23) || b02) &&
     (!(b12 && b13) || b23) && (!(b12 && b23) || b13) && (!(b13 && b23) || b12)) = true → ∀ k : Fin 15,
    ((univ.filter fun i : Fin 6 => (![b01, b23, b02, b03, b12, b13] : Fin 6 → Bool) i = true) = Sk k ↔
      pat b01 b02 b03 b12 b13 b23 = k) := by
  decide +kernel

theorem or3 {p q r : Prop} (h : p → q → r) : (¬ p ∨ ¬ q) ∨ r := by tauto

theorem bits_iff (t : Fin 4 → V) (F : Finset E) (k : Fin 15) : Full.bitsF G t F = Sk k ↔ patc G t F = k := by
  have h := bits_fact (decide (Conn G F (t 0) (t 1))) (decide (Conn G F (t 0) (t 2))) (decide (Conn G F (t 0) (t 3)))
    (decide (Conn G F (t 1) (t 2))) (decide (Conn G F (t 1) (t 3))) (decide (Conn G F (t 2) (t 3))) ?_ k
  · rw [patc, ← h]
    have e : Full.bitsF G t F = univ.filter fun i : Fin 6 => (![decide (Conn G F (t 0) (t 1)), decide (Conn G F (t 2) (t 3)),
        decide (Conn G F (t 0) (t 2)), decide (Conn G F (t 0) (t 3)), decide (Conn G F (t 1) (t 2)),
        decide (Conn G F (t 1) (t 3))] : Fin 6 → Bool) i = true := by
      ext i
      rw [Full.mem_bitsF, Finset.mem_filter]
      fin_cases i <;> simp [USF.gp4]
    rw [e]
  · have hs : ∀ {x y : V}, Conn G F x y → Conn G F y x := fun h => conn_symm G h
    have ht : ∀ {x y z : V}, Conn G F x y → Conn G F y z → Conn G F x z := fun h1 h2 => conn_trans G h1 h2
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_true_eq,
      decide_eq_false_iff_not]
    repeat' apply And.intro
    · exact or3 fun h1 h2 => ht (hs h1) h2
    · exact or3 fun h1 h2 => ht h1 h2
    · exact or3 fun h1 h2 => ht h1 (hs h2)
    · exact or3 fun h1 h2 => ht (hs h1) h2
    · exact or3 fun h1 h2 => ht h1 h2
    · exact or3 fun h1 h2 => ht h1 (hs h2)
    · exact or3 fun h1 h2 => ht (hs h1) h2
    · exact or3 fun h1 h2 => ht h1 h2
    · exact or3 fun h1 h2 => ht h1 (hs h2)
    · exact or3 fun h1 h2 => ht (hs h1) h2
    · exact or3 fun h1 h2 => ht h1 h2
    · exact or3 fun h1 h2 => ht h1 (hs h2)

theorem tabOn_apply (S : Finset E) (t : Fin 4 → V) (k : Fin 15) :
    tabOn G w S t k = massOn G w S (fun F => Full.bitsF G t F = Sk k) := by
  fin_cases k <;> rfl

theorem conn_empty' (x y : V) : x = y ↔ Conn G ∅ x y := by
  constructor
  · rintro rfl; exact conn_refl G ∅ x
  · intro h
    induction h with
    | rel _ _ h => obtain ⟨e, he, _⟩ := h; simp at he
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ h1 h2 => exact h1.trans h2

theorem tabOn_eq_run (t : Fin 4 → V) (ls : List E) (hn : ls.Nodup) :
    tabOn G w ls.toFinset t = run t (ls.map fun e => (G.src e, G.dst e, w e)) (id : V → V) := by
  funext k
  rw [run_sum G w t ls ∅ id hn (by simp) (by intro e he; simp at he) (fun x y => conn_empty' G x y) k, tabOn_apply, massOn]
  refine Finset.sum_congr rfl fun F _ => ?_
  by_cases h1 : IsForest G F <;> by_cases h2 : patc G t F = k <;> simp [h1, h2, bits_iff]

/-! ## Pieces -/

theorem list_slots (t : Fin 4 → Fin 7) : ∀ es : List (Fin 7 × Fin 7 × ℝ),
    (∀ e ∈ es, 0 ≤ e.2.2 ∧ ((e.1, e.2.1) ∈ sl ∨ (e.2.1, e.1) ∈ sl)) → ∃ g : Fin 7 × Fin 7 → ℝ, (∀ p, 0 ≤ g p) ∧
      ∀ l : Fin 7 → Fin 7, run t es l = run t (sl.map fun p => (p.1, p.2, g p)) l
  | [], _ => ⟨fun _ => 0, fun _ => le_refl _, fun l => by
      have := run_zeros t (sl.map fun p => (p.1, p.2, (0:ℝ))) [] (by
        intro e he; obtain ⟨p, _, rfl⟩ := List.mem_map.1 he; rfl) l
      rw [List.append_nil] at this
      exact this.symm⟩
  | (x, y, c) :: es, h => by
      obtain ⟨g, hg, hr⟩ := list_slots t es fun e he => h e (by simp [he])
      obtain ⟨hc, hs⟩ := h (x, y, c) (by simp)
      have hn : sl.Nodup := by decide
      rcases hs with hs | hs
      · refine ⟨fun p => g p + if p = (x, y) then c else 0, fun p => ?_, fun l => ?_⟩
        · have := hg p
          dsimp only
          split_ifs <;> positivity
        · rw [run_cons_congr hr, run_absorb t g c (x, y) sl hn hs l]
      · refine ⟨fun p => g p + if p = (y, x) then c else 0, fun p => ?_, fun l => ?_⟩
        · have := hg p
          dsimp only
          split_ifs <;> positivity
        · rw [run_cons_congr hr, run_flip, run_absorb t g c (y, x) sl hn hs l]

theorem piece (t : Fin 4 → V) (ht : Function.Injective t) (hw : ∀ g, 0 ≤ w g) (S : Finset E) (I : Finset V) (hI : I.card ≤ 3)
    (hd : Disjoint I (univ.image t))
    (he : ∀ e ∈ S, (G.src e ∈ I ∨ G.dst e ∈ I) ∧ G.src e ∈ I ∪ univ.image t ∧ G.dst e ∈ I ∪ univ.image t) :
    ∃ s r, NnG s r ∧ tabOn G w S t = PT s r := by
  obtain ⟨f⟩ : Nonempty (I ↪ Fin 3) := Function.Embedding.nonempty_of_card_le (by simpa using hI)
  have htI : ∀ a, t a ∉ I := fun a ha => Finset.disjoint_left.1 hd ha (Finset.mem_image_of_mem t (Finset.mem_univ a))
  let φ : V → Fin (4 + 3) := fun v => if h : v ∈ I then Fin.natAdd 4 (f ⟨v, h⟩) else
    if h : ∃ a, t a = v then Fin.castAdd 3 h.choose else Fin.castAdd 3 0
  have φI : ∀ v (h : v ∈ I), φ v = Fin.natAdd 4 (f ⟨v, h⟩) := fun v h => by simp only [φ, h, dite_true]
  have φt : ∀ a, φ (t a) = Fin.castAdd 3 a := fun a => by
    have h : ∃ b, t b = t a := ⟨a, rfl⟩
    have h2 : h.choose = a := ht h.choose_spec
    simp only [φ, htI a, dite_false]
    rw [dite_eq_left h, h2]
  have ne : ∀ (i : Fin 3) (a : Fin 4), Fin.natAdd 4 i ≠ Fin.castAdd 3 a := by decide
  have s1 : ∀ (i : Fin 3) (a : Fin 4), ((Fin.castAdd 3 a : Fin (4 + 3)), (Fin.natAdd 4 i : Fin (4 + 3))) ∈ sl := by decide
  have s2 : ∀ i j : Fin 3, i ≠ j → ((Fin.natAdd 4 i : Fin (4 + 3)), (Fin.natAdd 4 j : Fin (4 + 3))) ∈ sl ∨
      ((Fin.natAdd 4 j : Fin (4 + 3)), (Fin.natAdd 4 i : Fin (4 + 3))) ∈ sl := by decide
  have hD : ∀ v, v ∈ I ∪ univ.image t ↔ v ∈ I ∨ ∃ a, t a = v := by intro v; simp
  have hK : KE {v | v ∈ I ∪ univ.image t} φ (id : V → V) (id : Fin 7 → Fin 7) := by
    intro x hx y hy
    simp only [id]
    refine ⟨fun h => by rw [h], fun h => ?_⟩
    rcases (hD x).1 hx with hx | ⟨a, rfl⟩ <;> rcases (hD y).1 hy with hy | ⟨b, rfl⟩
    · rw [φI x hx, φI y hy] at h
      have := f.injective (Fin.natAdd_injective _ _ h)
      simpa using this
    · rw [φI x hx, φt] at h; exact absurd h (ne _ _)
    · rw [φI y hy, φt] at h; exact absurd h.symm (ne _ _)
    · rw [φt, φt] at h; rw [Fin.castAdd_injective _ _ h]
  have e1 : tabOn G w S t = run t (S.toList.map fun e => (G.src e, G.dst e, w e)) (id : V → V) := by
    rw [← tabOn_eq_run G w t S.toList S.nodup_toList, Finset.toList_toFinset]
  have e2 := run_map (D := {v | v ∈ I ∪ univ.image t}) (φ := φ) (t := t) (fun a => (hD _).2 (Or.inr ⟨a, rfl⟩))
    (S.toList.map fun e => (G.src e, G.dst e, w e)) (by
      intro p hp
      obtain ⟨e, hm, rfl⟩ := List.mem_map.1 hp
      exact (he e (Finset.mem_toList.1 hm)).2) id (id : Fin 7 → Fin 7) hK
  obtain ⟨g, hg, hr⟩ := list_slots (φ ∘ t) ((S.toList.map fun e => (G.src e, G.dst e, w e)).map fun e => (φ e.1, φ e.2.1, e.2.2)) (by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    obtain ⟨e, hm, rfl⟩ := List.mem_map.1 hq
    refine ⟨hw e, ?_⟩
    obtain ⟨h1, h2, h3⟩ := he e (Finset.mem_toList.1 hm)
    change (φ (G.src e), φ (G.dst e)) ∈ sl ∨ (φ (G.dst e), φ (G.src e)) ∈ sl
    have hne := G.loopless e
    rcases (hD _).1 h2 with h2 | ⟨a, h2⟩ <;> rcases (hD _).1 h3 with h3 | ⟨b, h3⟩
    · rw [φI _ h2, φI _ h3]
      refine s2 _ _ fun h => hne ?_
      simpa using f.injective h
    · rw [φI _ h2, ← h3, φt]; exact Or.inr (s1 _ _)
    · rw [φI _ h3, ← h2, φt]; exact Or.inl (s1 _ _)
    · rcases h1 with h1 | h1
      · exact absurd (h2 ▸ h1) (htI a)
      · exact absurd (h3 ▸ h1) (htI b))
  refine ⟨fun i a => g ((Fin.castAdd 3 a : Fin (4 + 3)), (Fin.natAdd 4 i : Fin (4 + 3))), ![g (5, 6), g (4, 6), g (4, 5)],
    ⟨fun i a => hg _, fun k => ?_⟩, ?_⟩
  · fin_cases k
    · exact hg (5, 6)
    · exact hg (4, 6)
    · exact hg (4, 5)
  · rw [e1, e2, hr]
    have e3 : φ ∘ t = (![0, 1, 2, 3] : Fin 4 → Fin 7) := by
      funext a
      rw [Function.comp, φt]
      revert a; decide
    rw [e3]
    rfl

end SmallGraphAux
end Three
