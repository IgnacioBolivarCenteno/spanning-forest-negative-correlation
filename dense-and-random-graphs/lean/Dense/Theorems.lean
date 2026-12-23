import Dense.ListGap
import Dense.Spectral
import Dense.Statements
import ForestCorrelations.Edge.Incident

/-!
# The theorems with `≤`
-/

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open ForestCorrelations Finset
open scoped Classical

namespace Dense
universe u v
section
variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] (G : Network V E) (w : E → ℝ)

theorem link_term (g : E) (i j : V) :
    w g * ((if G.src g = i ∧ G.dst g = j then 1 else 0) + if G.src g = j ∧ G.dst g = i then 1 else 0) = if Link G g i j then w g else 0 := by
  have hl := G.loopless g
  by_cases h1 : G.src g = i ∧ G.dst g = j
  · have h2 : ¬ (G.src g = j ∧ G.dst g = i) := by rintro ⟨h3, h4⟩; exact hl (h1.1.trans h4.symm)
    rw [if_pos h1, if_neg h2, if_pos (show Link G g i j from Or.inl h1)]; ring
  · by_cases h2 : G.src g = j ∧ G.dst g = i
    · rw [if_neg h1, if_pos h2, if_pos (show Link G g i j from Or.inr h2)]; ring
    · rw [if_neg h1, if_neg h2, if_neg (show ¬ Link G g i j from fun h => h.elim h1 h2)]; ring

theorem wL_map (l : List E) (i j : V) : wL (l.map (edg G w)) i j = (l.map fun g => if Link G g i j then w g else 0).sum := by
  induction l with
  | nil => rfl
  | cons g l ih =>
    rw [List.map_cons, List.map_cons, List.sum_cons, wL, ih, add_comm]
    congr 1
    rw [← link_term]
    simp only [edg]
    congr!

theorem link_sum (hw : ∀ g, 0 ≤ w g) (g : E) (i : V) : ∑ z, (if Link G g i z then w g else 0) ≤ 2 * w g := by
  have h : ∀ z, (if Link G g i z then w g else 0) ≤ (if z = G.dst g then w g else 0) + if z = G.src g then w g else 0 := by
    intro z
    have := hw g
    by_cases h1 : Link G g i z
    · rw [if_pos h1]
      rcases h1 with h1 | h1
      · rw [if_pos h1.2.symm]; split_ifs <;> linarith
      · rw [if_pos (h1.1.symm : z = G.src g)]; split_ifs <;> linarith
    · rw [if_neg h1]; split_ifs <;> linarith
  refine (Finset.sum_le_sum fun z _ => h z).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']; simp; linarith

end

section
variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] (G : Network V E) (w : E → ℝ)

/-- The edges other than `e` and `f`. -/
noncomputable def rst (e f : E) : List (Ed V) := (((univ.erase e).erase f).toList).map (edg G w)

theorem rst_nonneg (hw : ∀ g, 0 ≤ w g) (e f : E) : ∀ e' ∈ rst G w e f, 0 ≤ e'.w := by
  intro e' h
  obtain ⟨g, -, rfl⟩ := List.mem_map.1 h
  exact hw g

theorem rst_diag (e f : E) (i : V) : wL (rst G w e f) i i = 0 := by
  rw [rst, wL_map]
  apply List.sum_eq_zero
  intro x hx
  obtain ⟨g, -, rfl⟩ := List.mem_map.1 hx
  rw [if_neg]
  rintro (h1 | h1) <;> exact G.loopless g (h1.1.trans h1.2.symm)

theorem rst_wL {e f : E} (hef : e ≠ f) (i j : V) :
    wL (rst G w e f) i j = wt G w i j - (if Link G e i j then w e else 0) - if Link G f i j then w f else 0 := by
  rw [rst, wL_map, Finset.sum_map_toList, wt, ← Finset.add_sum_erase univ _ (mem_univ e),
    ← Finset.add_sum_erase (univ.erase e) _ (Finset.mem_erase.2 ⟨hef.symm, mem_univ f⟩)]
  ring

theorem del_ne {e f g : E} (h : g ∈ (univ.erase e).erase f) : del w e f g = w g := by
  rw [Finset.mem_erase, Finset.mem_erase] at h
  simp [del, Function.update_of_ne h.1, Function.update_of_ne h.2.1]

theorem del_left {e f : E} (hef : e ≠ f) : del w e f e = 0 := by simp [del, Function.update_of_ne hef]
theorem del_right (e f : E) : del w e f f = 0 := by simp [del]

theorem rst_del {e f : E} (hef : e ≠ f) (i j : V) : wL (rst G w e f) i j = wt G (del w e f) i j := by
  rw [rst, wL_map, Finset.sum_map_toList, wt, ← Finset.add_sum_erase univ _ (mem_univ e),
    ← Finset.add_sum_erase (univ.erase e) _ (Finset.mem_erase.2 ⟨hef.symm, mem_univ f⟩), del_left w hef, del_right]
  simp only [ite_self, zero_add]
  exact Finset.sum_congr rfl fun g hg => by rw [del_ne w hg]

theorem rst_quad {e f : E} (hef : e ≠ f) (x : V → ℝ) :
    ∑ i, x i * lap (wL (rst G w e f)) x i = ∑ g, del w e f g * (x (G.src g) - x (G.dst g)) ^ 2 := by
  rw [quad_list, rst, List.map_map, Finset.sum_map_toList, ← Finset.add_sum_erase univ _ (mem_univ e),
    ← Finset.add_sum_erase (univ.erase e) _ (Finset.mem_erase.2 ⟨hef.symm, mem_univ f⟩), del_left w hef, del_right]
  simp only [zero_mul, zero_add]
  exact Finset.sum_congr rfl fun g hg => by rw [del_ne w hg]; rfl

/-- From the sign for the list to negative correlation. -/
theorem nc_of_list (hw : ∀ g, 0 ≤ w g) {e f : E} (hef : e ≠ f)
    (H : ∃ (p : V → ℝ) (h : Matrix (Option V) (Option V) ℝ), (∑ i, p i = 1) ∧ h * LL p (rst G w e f) = 1 ∧ h.transpose = h ∧
      0 ≤ qe p (rst G w e f) h (G.src e) (G.dst e) (G.src f) (G.dst f) * qf p (rst G w e f) h (G.src e) (G.dst e) (G.src f) (G.dst f) -
        q0 p (rst G w e f) h (G.src e) (G.dst e) (G.src f) (G.dst f) * qef p (rst G w e f) h (G.src e) (G.dst e) (G.src f) (G.dst f)) :
    NC G w e f := by
  obtain ⟨p, h, hp, hh, hs, hgap⟩ := H
  set rest : List E := ((univ.erase e).erase f).toList with hrest
  have hL : rst G w e f = rest.map (edg G w) := rfl
  set L : List (Ed V) := rst G w e f
  -- transfer to the masses
  have hq : ∀ x y : ℝ, x ≠ 0 → y ≠ 0 → _ := fun x y hx hy =>
    marked_formula hp L hh hs (G.loopless e) (G.loopless f) hx hy
  have hZ : ∀ x y : ℝ, mass G (Function.update (Function.update w e x) f y) (fun _ => True) =
      fs one (⟨G.src e, G.dst e, x⟩ :: ⟨G.src f, G.dst f, y⟩ :: L) st0 := by
    intro x y
    have hr : ∀ g ∈ rest, g ≠ e ∧ g ≠ f := by
      intro g hg
      rw [hrest, Finset.mem_toList, Finset.mem_erase, Finset.mem_erase] at hg
      exact ⟨hg.2.1, hg.1⟩
    rw [total_mass_list G _ (e :: f :: rest)]
    · rw [List.map_cons, List.map_cons]
      have e1 : rest.map (edg G (Function.update (Function.update w e x) f y)) = L := by
        rw [hL]; apply List.map_congr_left
        intro g hg
        simp [edg, Function.update_of_ne (hr g hg).1, Function.update_of_ne (hr g hg).2]
      rw [e1]; simp [edg, Function.update_of_ne hef]
    · rw [List.nodup_cons, List.nodup_cons]
      refine ⟨?_, fun h => (hr f h).2 rfl, Finset.nodup_toList _⟩
      rw [List.mem_cons, not_or]; exact ⟨hef, fun h => (hr e h).1 rfl⟩
    · ext g
      simp only [List.mem_toFinset, List.mem_cons, hrest, Finset.mem_toList, Finset.mem_erase, mem_univ, and_true, iff_true]
      by_cases h1 : g = e <;> by_cases h2 : g = f <;> simp [h1, h2]
  have tw := fun x y : ℝ => two_label_partition_function G w hef x y
  dsimp only at tw
  refine edge_negative_of_sector_sign G w hef hw ?_
  dsimp only
  set n := mass G (Function.update (Function.update w e 1) f 1) (fun F => e ∉ F ∧ f ∉ F)
  set A := mass G (Function.update (Function.update w e 1) f 1) (fun F => e ∈ F ∧ f ∉ F)
  set B := mass G (Function.update (Function.update w e 1) f 1) (fun F => e ∉ F ∧ f ∈ F)
  set U := mass G (Function.update (Function.update w e 1) f 1) (fun F => e ∈ F ∧ f ∈ F)
  set T := -(LL p L).det
  set Q0 := q0 p L h (G.src e) (G.dst e) (G.src f) (G.dst f)
  set Qe := qe p L h (G.src e) (G.dst e) (G.src f) (G.dst f)
  set Qf := qf p L h (G.src e) (G.dst e) (G.src f) (G.dst f)
  set Qef := qef p L h (G.src e) (G.dst e) (G.src f) (G.dst f)
  have E : ∀ x y : ℝ, x ≠ 0 → y ≠ 0 → n + x * A + y * B + x * y * U = T * (Q0 + x * Qe + y * Qf + x * y * Qef) := by
    intro x y hx hy
    rw [← hq x y hx hy, ← hZ, tw]
  have e11 := E 1 1 (by norm_num) (by norm_num)
  have e21 := E 2 1 (by norm_num) (by norm_num)
  have e12 := E 1 2 (by norm_num) (by norm_num)
  have e22 := E 2 2 (by norm_num) (by norm_num)
  have u4 : U = T * Qef := by linarith
  have u2 : A = T * Qe := by linarith
  have u3 : B = T * Qf := by linarith
  have u1 : n = T * Q0 := by linarith
  rw [u1, u2, u3, u4]
  have := mul_nonneg (sq_nonneg T) hgap
  linarith

/-- Edges with a common end. -/
theorem nc_incident (hw : ∀ g, 0 ≤ w g) {e f : E} (hef : e ≠ f)
    (hinc : G.src e = G.src f ∨ G.src e = G.dst f ∨ G.dst e = G.src f ∨ G.dst e = G.dst f) : NC G w e f := by
  unfold NC
  rcases hinc with h | h | h | h
  · exact edge_negative_of_incident G hef (root := G.src e) (Or.inl rfl) (Or.inl h.symm) w hw
  · exact edge_negative_of_incident G hef (root := G.src e) (Or.inl rfl) (Or.inr h.symm) w hw
  · exact edge_negative_of_incident G hef (root := G.dst e) (Or.inr rfl) (Or.inl h.symm) w hw
  · exact edge_negative_of_incident G hef (root := G.dst e) (Or.inr rfl) (Or.inr h.symm) w hw

end

/-- **Negative correlation from a spectral gap.** -/
theorem gap_theorem : GapTheorem.{u, v} := by
  intro δ M hδ
  set M' := max M 1 with hM'
  have hM1 : 1 ≤ M' := le_max_right _ _
  obtain ⟨N, C1, hC1, hN⟩ := list_gap.{u} (δ := δ / (2 * (1 + M' / δ))) (M := M') (by positivity) hM1
  refine ⟨N + 2, C1, ?_⟩
  intro V E _ _ G w e f hw hef hwM hn hgap hbig
  by_cases hinc : G.src e = G.src f ∨ G.src e = G.dst f ∨ G.dst e = G.src f ∨ G.dst e = G.dst f
  · exact nc_incident G w hw hef hinc
  simp only [not_or] at hinc
  obtain ⟨n1, n2, n3, n4⟩ := hinc
  have hb : ∀ i j, wL (rst G w e f) i j ≤ M' := fun i j => by rw [rst_del G w hef]; exact (hwM i j).trans (le_max_left _ _)
  refine nc_of_list G w hw hef (hN (rst G w e f) (G.src e) (G.dst e) (G.src f) (G.dst f) (G.loopless e) (G.loopless f)
    (by rw [Finset.disjoint_left]; intro x; simp only [mem_insert, mem_singleton]; rintro (rfl | rfl) <;> simp [n1, n2, n3, n4])
    (rst_nonneg G w hw e f) hb (rst_diag G w e f) (by omega) ?_ ?_)
  · refine osc_of_gap (wL_symm _) (wL_nonneg _ (rst_nonneg G w hw e f)) hb (rst_diag G w e f) hδ (by omega) fun x hx => ?_
    rw [rst_quad G w hef]; exact hgap x hx
  · simp only [rst_del G w hef]; exact hbig

/-- **Negative correlation under the overlap condition.** Bounded weights, parallel edges allowed. -/
theorem overlap_theorem : OverlapTheorem.{u, v} := by
  intro δ M hδ
  set M' := max M 1 with hM'
  have hM1 : 1 ≤ M' := le_max_right _ _
  obtain ⟨N, C1, hC1, hN⟩ := list_gap.{u} (δ := δ / 2) (M := M') (by positivity) hM1
  refine ⟨N + ⌈16 * M' / δ⌉₊ + ⌈C1 / δ ^ 2⌉₊ + 1, ?_⟩
  intro V E _ _ G w hw hwM hn hov e f hef
  by_cases hinc : G.src e = G.src f ∨ G.src e = G.dst f ∨ G.dst e = G.src f ∨ G.dst e = G.dst f
  · exact nc_incident G w hw hef hinc
  simp only [not_or] at hinc
  obtain ⟨n1, n2, n3, n4⟩ := hinc
  have hwL := rst_wL G w hef
  have hL0 := rst_nonneg G w hw e f
  have ite0 : ∀ g i j, 0 ≤ (if Link G g i j then w g else 0) := fun g i j => by split_ifs; exacts [hw g, le_rfl]
  have hwM' : ∀ g, w g ≤ M' := by
    intro g
    have h1 : w g ≤ wt G w (G.src g) (G.dst g) := by
      unfold wt
      refine le_trans ?_ (Finset.single_le_sum (f := fun e => if Link G e (G.src g) (G.dst g) then w e else 0) (fun e _ => ite0 e _ _) (mem_univ g))
      rw [if_pos (show Link G g (G.src g) (G.dst g) from Or.inl ⟨rfl, rfl⟩)]
    exact h1.trans ((hwM _ _).trans (le_max_left _ _))
  have hnr : (N : ℝ) + ⌈16 * M' / δ⌉₊ + ⌈C1 / δ ^ 2⌉₊ + 1 ≤ Fintype.card V := by exact_mod_cast hn
  have x1 := Nat.le_ceil (16 * M' / δ)
  have x2 := Nat.le_ceil (C1 / δ ^ 2)
  have y0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have y1 : (0 : ℝ) ≤ ⌈16 * M' / δ⌉₊ := Nat.cast_nonneg _
  have y2 : (0 : ℝ) ≤ ⌈C1 / δ ^ 2⌉₊ := Nat.cast_nonneg _
  have hn0 : (0 : ℝ) < Fintype.card V := by linarith
  have hcard : 16 * M' ≤ δ * Fintype.card V := by
    have h1 : 16 * M' / δ ≤ Fintype.card V := by linarith
    rw [div_le_iff₀ hδ] at h1; linarith
  have hcard2 : C1 ≤ δ ^ 2 * Fintype.card V := by
    have h1 : C1 / δ ^ 2 ≤ Fintype.card V := by linarith
    rw [div_le_iff₀ (by positivity)] at h1; linarith
  have hb : ∀ i j, wL (rst G w e f) i j ≤ M' := fun i j => by rw [hwL]; linarith [ite0 e i j, ite0 f i j, (hwM i j).trans (le_max_left M 1)]
  have hw0 := wL_nonneg _ hL0
  have hov' : ∀ i k, δ / 2 * Fintype.card V ≤ ∑ z, min (wL (rst G w e f) i z) (wL (rst G w e f) k z) := by
    intro i k
    have h1 : ∀ z, min (wt G w i z) (wt G w k z) ≤ min (wL (rst G w e f) i z) (wL (rst G w e f) k z) +
        (((if Link G e i z then w e else 0) + if Link G f i z then w f else 0) +
          ((if Link G e k z then w e else 0) + if Link G f k z then w f else 0)) := by
      intro z
      have a1 := ite0 e i z; have a2 := ite0 f i z; have a3 := ite0 e k z; have a4 := ite0 f k z
      rw [hwL, hwL, ← min_add_add_right]
      apply min_le_min <;> linarith
    have h2 := Finset.sum_le_sum fun z (_ : z ∈ univ) => h1 z
    simp only [Finset.sum_add_distrib] at h2
    have b1 := link_sum G w hw e i; have b2 := link_sum G w hw f i; have b3 := link_sum G w hw e k; have b4 := link_sum G w hw f k
    have := hov i k; have := hwM' e; have := hwM' f
    linarith
  have hdis : Disjoint ({G.src e, G.dst e} : Finset V) {G.src f, G.dst f} := by
    rw [Finset.disjoint_left]; intro x; simp only [mem_insert, mem_singleton]; rintro (rfl | rfl) <;> simp [n1, n2, n3, n4]
  refine nc_of_list G w hw hef (hN (rst G w e f) (G.src e) (G.dst e) (G.src f) (G.dst f) (G.loopless e) (G.loopless f) hdis hL0 hb (rst_diag G w e f)
    (by omega) (osc_of_overlap hw0 (by positivity) hov') ?_)
  have two : ∀ i k, δ ^ 2 / 4 * Fintype.card V ≤ ∑ m, wL (rst G w e f) i m * wL (rst G w e f) k m := by
    intro i k
    have h2 := sq_sum_le_card_mul_sum_sq (s := (univ : Finset V)) (f := fun m => min (wL (rst G w e f) i m) (wL (rst G w e f) k m))
    rw [Finset.card_univ] at h2
    have h3 := (pow_le_pow_left₀ (by positivity) (hov' i k) 2).trans h2
    have h4 : (Fintype.card V : ℝ) * (δ ^ 2 / 4 * Fintype.card V) ≤ Fintype.card V * ∑ m, min (wL (rst G w e f) i m) (wL (rst G w e f) k m) ^ 2 := by
      linarith
    refine (le_of_mul_le_mul_left h4 hn0).trans (Finset.sum_le_sum fun m _ => ?_)
    rw [sq]
    exact mul_le_mul (min_le_left _ _) (min_le_right _ _) (le_min (hw0 i m) (hw0 k m)) (hw0 i m)
  have om : 0 ≤ (Fintype.card V : ℝ) ^ 2 * ∑ j ∈ ({G.src e, G.dst e} : Finset V), ∑ k ∈ ({G.src f, G.dst f} : Finset V), wL (rst G w e f) k j :=
    mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => hw0 k j)
  rw [Finset.sum_pair (G.loopless e) (f := fun j => ∑ k ∈ ({G.src f, G.dst f} : Finset V), ∑ m, wL (rst G w e f) j m * wL (rst G w e f) k m),
    Finset.sum_pair (G.loopless f), Finset.sum_pair (G.loopless f)]
  linarith [two (G.src e) (G.src f), two (G.src e) (G.dst f), two (G.dst e) (G.src f), two (G.dst e) (G.dst f)]

/-- **Negative correlation on dense simple graphs.** -/
theorem dense_theorem : DenseTheorem.{u, v} := by
  intro δ hδ
  obtain ⟨n₀, h⟩ := overlap_theorem.{u, v} (2 * δ) 1 (by positivity)
  refine ⟨n₀, ?_⟩
  intro V E _ _ G hG hn hdeg e f hef
  have one' : ∀ x y, wt G (fun _ => 1) x y ≤ 1 := by
    intro x y
    unfold wt
    rw [Finset.sum_boole]
    have : (univ.filter fun e => Link G e x y).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro a ha b hb
      simp only [mem_filter, mem_univ, true_and] at ha hb
      apply hG
      rcases ha with ha | ha <;> rcases hb with hb | hb
      · exact Or.inl ⟨ha.1.trans hb.1.symm, ha.2.trans hb.2.symm⟩
      · exact Or.inr ⟨ha.1.trans hb.2.symm, ha.2.trans hb.1.symm⟩
      · exact Or.inr ⟨ha.1.trans hb.2.symm, ha.2.trans hb.1.symm⟩
      · exact Or.inl ⟨ha.1.trans hb.1.symm, ha.2.trans hb.2.symm⟩
    exact_mod_cast this
  have hsum : ∀ x, ∑ z, wt G (fun _ => 1) x z = deg G x := by
    intro x
    unfold wt deg
    rw [Finset.sum_comm, ← Finset.sum_boole]
    apply Finset.sum_congr rfl; intro g _
    have hl := G.loopless g
    by_cases h1 : G.src g = x
    · rw [if_pos (Or.inl h1), Finset.sum_eq_single (G.dst g)]
      · rw [if_pos (show Link G g x (G.dst g) from Or.inl ⟨h1, rfl⟩)]
      · intro z _ hz
        rw [if_neg]; rintro (h2 | h2)
        · exact hz h2.2.symm
        · exact hl (h1.trans h2.2.symm)
      · simp
    · by_cases h3 : G.dst g = x
      · rw [if_pos (Or.inr h3), Finset.sum_eq_single (G.src g)]
        · rw [if_pos (show Link G g x (G.src g) from Or.inr ⟨rfl, h3⟩)]
        · intro z _ hz
          rw [if_neg]; rintro (h2 | h2)
          · exact h1 h2.1
          · exact hz h2.1.symm
        · simp
      · rw [if_neg (by tauto)]
        apply Finset.sum_eq_zero; intro z _
        rw [if_neg]; rintro (h2 | h2)
        · exact h1 h2.1
        · exact h3 h2.2
  refine h G (fun _ => 1) (fun _ => zero_le_one) one' hn ?_ e f hef
  intro x y
  have h1 : ∀ z, wt G (fun _ => 1) x z + wt G (fun _ => 1) y z - 1 ≤ min (wt G (fun _ => 1) x z) (wt G (fun _ => 1) y z) := by
    intro z; apply le_min <;> linarith [one' x z, one' y z]
  have h2 := Finset.sum_le_sum fun z (_ : z ∈ univ) => h1 z
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hsum, hsum, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ] at h2
  linarith [hdeg x, hdeg y]

end Dense
