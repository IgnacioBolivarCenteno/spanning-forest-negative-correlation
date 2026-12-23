import Dense.Theorems
import Dense.ListPos
import Dense.Incident

/-!
# The strict theorems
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

/-- From the strict sign for the list to strict negative correlation. -/
theorem snc_of_list (hw : ∀ g, 0 ≤ w g) {e f : E} (hef : e ≠ f) (hwe : 0 < w e) (hwf : 0 < w f)
    (H : ∃ (p : V → ℝ) (h : Matrix (Option V) (Option V) ℝ), (∑ i, p i = 1) ∧ h * LL p (rst G w e f) = 1 ∧ h.transpose = h ∧
      0 < qe p (rst G w e f) h (G.src e) (G.dst e) (G.src f) (G.dst f) * qf p (rst G w e f) h (G.src e) (G.dst e) (G.src f) (G.dst f) -
        q0 p (rst G w e f) h (G.src e) (G.dst e) (G.src f) (G.dst f) * qef p (rst G w e f) h (G.src e) (G.dst e) (G.src f) (G.dst f)) :
    SNC G w e f := by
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
  refine snc_of_sector G w hef hw hwe hwf ?_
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
  have hT : T ≠ 0 := by
    intro h0
    have h1 : h.det * (LL p L).det = 1 := by rw [← Matrix.det_mul, hh, Matrix.det_one]
    rw [show (LL p L).det = 0 by linarith [show T = -(LL p L).det from rfl], mul_zero] at h1
    exact zero_ne_one h1
  have := mul_pos (pow_pos (abs_pos.2 hT) 2) hgap
  rw [sq_abs] at this
  linarith

omit [Fintype V] [Fintype E] in
theorem reach_refl {S : Finset V} {x : V} (hx : x ∉ S) : Reach G w S x x := ⟨hx, hx, Relation.EqvGen.refl _⟩

omit [Fintype V] [Fintype E] in
theorem reach_symm {S : Finset V} {x y : V} (h : Reach G w S x y) : Reach G w S y x := ⟨h.2.1, h.1, Relation.EqvGen.symm _ _ h.2.2⟩

omit [Fintype V] [Fintype E] in
theorem reach_trans {S : Finset V} {x y z : V} (hxy : Reach G w S x y) (hyz : Reach G w S y z) : Reach G w S x z :=
  ⟨hxy.1, hyz.2.1, Relation.EqvGen.trans _ _ _ hxy.2.2 hyz.2.2⟩

omit [Fintype V] [Fintype E] in
theorem reach_of_positive_link {S : Finset V} {x y : V} (hx : x ∉ S) (hy : y ∉ S) {e : E} (he : 0 < w e) (hl : Link G e x y) : Reach G w S x y :=
  ⟨hx, hy, Relation.EqvGen.rel _ _ ⟨hx, hy, e, he, hl⟩⟩

/-- Two edges with a common end, if all pairs of other vertices are joined by a path that avoids the common end. -/
theorem snc_meet (hw : ∀ g, 0 ≤ w g) {e f : E} (hef : e ≠ f) (hwe : 0 < w e) (hwf : 0 < w f) (hinc : Meet G e f)
    (hreach : ∀ r a b : V, a ≠ r → b ≠ r → Reach G w {r} a b) : SNC G w e f := by
  have le := G.loopless e; have lf := G.loopless f
  rcases hinc with h | h | h | h
  · exact snc_incident G hef (root := G.src e) (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨h.symm, rfl⟩) w hw hwe hwf (hreach _ _ _ le.symm (h ▸ lf.symm))
  · exact snc_incident G hef (root := G.src e) (Or.inl ⟨rfl, rfl⟩) (Or.inr ⟨rfl, h.symm⟩) w hw hwe hwf (hreach _ _ _ le.symm (h ▸ lf))
  · exact snc_incident G hef (root := G.dst e) (Or.inr ⟨rfl, rfl⟩) (Or.inl ⟨h.symm, rfl⟩) w hw hwe hwf (hreach _ _ _ le (h ▸ lf.symm))
  · exact snc_incident G hef (root := G.dst e) (Or.inr ⟨rfl, rfl⟩) (Or.inr ⟨rfl, h.symm⟩) w hw hwe hwf (hreach _ _ _ le (h ▸ lf))

variable {w}

theorem link_le (hw : ∀ g, 0 ≤ w g) (g : E) (x y : V) : 0 ≤ if Link G g x y then w g else 0 := by split_ifs; exacts [hw g, le_rfl]

theorem wt_nonneg (hw : ∀ g, 0 ≤ w g) (x y : V) : 0 ≤ wt G w x y := Finset.sum_nonneg fun g _ => link_le G hw g x y

theorem link_of_wt {x y : V} (h : 0 < wt G w x y) : ∃ g, 0 < w g ∧ Link G g x y := by
  by_contra hno
  push Not at hno
  refine absurd h (not_lt.2 (Finset.sum_nonpos fun g _ => ?_))
  split_ifs with hl
  · exact le_of_not_gt fun h1 => hno g h1 hl
  · exact le_rfl

theorem del_nonneg (hw : ∀ g, 0 ≤ w g) (e f g : E) : 0 ≤ del w e f g := by
  by_cases h1 : g = f
  · subst h1; simp [del]
  · by_cases h2 : g = e
    · subst h2; simp [del, Function.update_of_ne h1]
    · simp [del, Function.update_of_ne h1, Function.update_of_ne h2, hw g]

theorem del_le (hw : ∀ g, 0 ≤ w g) (e f g : E) : del w e f g ≤ w g := by
  by_cases h1 : g = f
  · subst h1; simp [del, hw g]
  · by_cases h2 : g = e
    · subst h2; simp [del, Function.update_of_ne h1, hw g]
    · simp [del, Function.update_of_ne h1, Function.update_of_ne h2]

theorem reach_of_del (hw : ∀ g, 0 ≤ w g) {e f : E} {S : Finset V} {a b : V} (h : Reach G (del w e f) S a b) : Reach G w S a b := by
  refine ⟨h.1, h.2.1, Relation.EqvGen.mono ?_ _ _ h.2.2⟩
  rintro i j ⟨hi, hj, g, hg, hl⟩
  exact ⟨hi, hj, g, hg.trans_le (del_le hw e f g), hl⟩

/-- Two vertices with common neighbours of total weight above `M` have one that is not `r`. -/
theorem reach_of_overlap (hw : ∀ g, 0 ≤ w g) {M c : ℝ} (hM : ∀ x y, wt G w x y ≤ M) (hc : M < c) {r a b : V}
    (h : c ≤ ∑ z, min (wt G w a z) (wt G w b z)) (ha : a ≠ r) (hb : b ≠ r) : Reach G w {r} a b := by
  have h1 : ∃ z, z ≠ r ∧ 0 < min (wt G w a z) (wt G w b z) := by
    by_contra hno
    push Not at hno
    have h2 := Finset.add_sum_erase univ (fun z => min (wt G w a z) (wt G w b z)) (mem_univ r)
    have h3 : ∑ z ∈ univ.erase r, min (wt G w a z) (wt G w b z) ≤ 0 := Finset.sum_nonpos fun z hz => hno z (Finset.ne_of_mem_erase hz)
    have h4 := min_le_left (wt G w a r) (wt G w b r)
    have h5 := hM a r
    linarith
  obtain ⟨z, hz, h2⟩ := h1
  obtain ⟨g, hg, hl⟩ := link_of_wt G (lt_min_iff.1 h2).1
  obtain ⟨g', hg', hl'⟩ := link_of_wt G (lt_min_iff.1 h2).2
  exact reach_trans G w (reach_of_positive_link G w (by simpa using ha) (by simpa using hz) hg hl)
    (reach_symm G w (reach_of_positive_link G w (by simpa using hb) (by simpa using hz) hg' hl'))

/-- A spectral gap above the largest weight between two vertices: the graph stays connected when one vertex is removed. -/
theorem reach_of_gap (hw : ∀ g, 0 ≤ w g) {M c : ℝ} (hM : ∀ x y, wt G w x y ≤ M)
    (hgap : ∀ x : V → ℝ, ∑ i, x i = 0 → c * ∑ i, x i ^ 2 ≤ ∑ g, w g * (x (G.src g) - x (G.dst g)) ^ 2) (hc : M < c) {r a b : V}
    (ha : a ≠ r) (hb : b ≠ r) : Reach G w {r} a b := by
  by_contra hno
  have raa : Reach G w {r} a a := reach_refl G w (by simpa using ha)
  set P : Finset V := univ.filter fun i => i ≠ r ∧ Reach G w {r} a i with hP
  set Q : Finset V := univ.filter fun i => i ≠ r ∧ ¬ Reach G w {r} a i with hQ
  let x : V → ℝ := fun i => (if i ≠ r ∧ Reach G w {r} a i then (Q.card : ℝ) else 0) - if i ≠ r ∧ ¬ Reach G w {r} a i then (P.card : ℝ) else 0
  have hx0 : ∑ i, x i = 0 := by
    simp only [x]
    rw [Finset.sum_sub_distrib, ← Finset.sum_filter, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
    ring
  have hxr : x r = 0 := by simp [x]
  have hQ0 : (0 : ℝ) < Q.card := by
    have h1 : 0 < Q.card := Finset.card_pos.2 ⟨b, Finset.mem_filter.2 ⟨mem_univ _, hb, hno⟩⟩
    exact_mod_cast h1
  have hxa : x a = Q.card := by simp [x, ha, raa]
  have hpos : 0 < ∑ i, x i ^ 2 := by
    have h1 := Finset.single_le_sum (f := fun i => x i ^ 2) (fun i _ => sq_nonneg (x i)) (mem_univ a)
    rw [hxa] at h1
    exact lt_of_lt_of_le (pow_pos hQ0 2) h1
  have key : ∑ g, w g * (x (G.src g) - x (G.dst g)) ^ 2 ≤ ∑ j, wt G w r j * x j ^ 2 := by
    unfold wt
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro g _
    have nn : ∀ j ∈ (univ : Finset V), 0 ≤ (if Link G g r j then w g else 0) * x j ^ 2 := fun j _ => mul_nonneg (link_le G hw g r j) (sq_nonneg _)
    by_cases h1 : G.src g = r
    · refine le_trans (le_of_eq ?_) (Finset.single_le_sum nn (mem_univ (G.dst g)))
      rw [if_pos (show Link G g r (G.dst g) from Or.inl ⟨h1, rfl⟩), h1, hxr]; ring
    · by_cases h2 : G.dst g = r
      · refine le_trans (le_of_eq ?_) (Finset.single_le_sum nn (mem_univ (G.src g)))
        rw [if_pos (show Link G g r (G.src g) from Or.inr ⟨rfl, h2⟩), h2, hxr]; ring
      · refine le_trans (le_of_eq ?_) (Finset.sum_nonneg nn)
        rcases (hw g).eq_or_lt with h0 | h0
        · rw [← h0, zero_mul]
        · have hl : Reach G w {r} (G.src g) (G.dst g) := reach_of_positive_link G w (by simpa using h1) (by simpa using h2) h0 (Or.inl ⟨rfl, rfl⟩)
          have he : Reach G w {r} a (G.src g) ↔ Reach G w {r} a (G.dst g) :=
            ⟨fun h => reach_trans G w h hl, fun h => reach_trans G w h (reach_symm G w hl)⟩
          have : x (G.src g) = x (G.dst g) := by simp only [x, he, h1, h2, ne_eq, not_false_eq_true, true_and]
          rw [this]; ring
  have h1 : ∑ j, wt G w r j * x j ^ 2 ≤ M * ∑ j, x j ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hM r j) (sq_nonneg _)
  have h2 := hgap x hx0
  have h3 := mul_lt_mul_of_pos_right hc hpos
  linarith

end

/-- **Strict negative correlation from a spectral gap.** -/
theorem gap_strict : GapStrict.{u, v} := by
  intro δ M hδ
  set M' := max M 1 with hM'
  have hM1 : 1 ≤ M' := le_max_right _ _
  obtain ⟨N, C1, hC1, hN⟩ := list_gap_pos.{u} (δ := δ / (2 * (1 + M' / δ))) (M := M') (by positivity) hM1
  refine ⟨N + 2 + ⌈M' / δ⌉₊, C1, ?_⟩
  intro V E _ _ G w e f hw hwe hwf hef hwM hn hgap hbig
  have hcard : M' < δ * Fintype.card V := by
    have h1 := Nat.le_ceil (M' / δ)
    have h2 : (N : ℝ) + 2 + ⌈M' / δ⌉₊ ≤ Fintype.card V := by exact_mod_cast hn
    have h3 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
    have h4 : M' / δ < Fintype.card V := by linarith
    rwa [div_lt_iff₀ hδ, mul_comm] at h4
  by_cases hinc : G.src e = G.src f ∨ G.src e = G.dst f ∨ G.dst e = G.src f ∨ G.dst e = G.dst f
  · refine snc_meet G w hw hef hwe hwf hinc fun r a b ha hb => ?_
    exact reach_of_del G hw (reach_of_gap G (del_nonneg hw e f) hwM hgap (lt_of_le_of_lt (le_max_left _ _) hcard) ha hb)
  have hbig := hbig.resolve_left hinc
  simp only [not_or] at hinc
  obtain ⟨n1, n2, n3, n4⟩ := hinc
  have hb : ∀ i j, wL (rst G w e f) i j ≤ M' := fun i j => by rw [rst_del G w hef]; exact (hwM i j).trans (le_max_left _ _)
  refine snc_of_list G w hw hef hwe hwf (hN (rst G w e f) (G.src e) (G.dst e) (G.src f) (G.dst f) (G.loopless e) (G.loopless f)
    (by rw [Finset.disjoint_left]; intro x; simp only [mem_insert, mem_singleton]; rintro (rfl | rfl) <;> simp [n1, n2, n3, n4])
    (rst_nonneg G w hw e f) hb (rst_diag G w e f) (by omega) ?_ ?_)
  · refine osc_of_gap (wL_symm _) (wL_nonneg _ (rst_nonneg G w hw e f)) hb (rst_diag G w e f) hδ (by omega) fun x hx => ?_
    rw [rst_quad G w hef]; exact hgap x hx
  · simp only [rst_del G w hef]; exact hbig

/-- **Strict negative correlation from a spectral gap of `G`.** -/
theorem criterion_strict : CriterionStrict.{u, v} := by
  intro δ M hδ
  obtain ⟨N, C0, h⟩ := gap_strict.{u, v} (δ / 2) M (by positivity)
  refine ⟨N + ⌈8 * M / δ⌉₊, C0, ?_⟩
  intro V E _ _ G w e f hw hwe hwf hef hwM hn hgap hbig
  have hdM : ∀ x y, wt G (del w e f) x y ≤ M := fun x y => by
    refine le_trans (Finset.sum_le_sum fun g _ => ?_) (hwM x y)
    split_ifs; exacts [del_le hw e f g, le_rfl]
  refine h G w e f hw hwe hwf hef hdM (by omega) (fun x hx => ?_) hbig
  have hwg : ∀ g, w g ≤ M := by
    intro g
    refine le_trans ?_ (hwM (G.src g) (G.dst g))
    refine le_trans ?_ (Finset.single_le_sum (fun k _ => link_le G hw k (G.src g) (G.dst g)) (mem_univ g))
    rw [if_pos (show Link G g (G.src g) (G.dst g) from Or.inl ⟨rfl, rfl⟩)]
  have hcard : 8 * M ≤ δ * Fintype.card V := by
    have h1 := Nat.le_ceil (8 * M / δ)
    have h2 : (N : ℝ) + ⌈8 * M / δ⌉₊ ≤ Fintype.card V := by exact_mod_cast hn
    have h3 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
    have h4 : 8 * M / δ ≤ Fintype.card V := by linarith
    rwa [div_le_iff₀ hδ, mul_comm (Fintype.card V : ℝ)] at h4
  have hX : 0 ≤ ∑ i, x i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hd : ∀ g, w g * (x (G.src g) - x (G.dst g)) ^ 2 ≤ 2 * M * ∑ i, x i ^ 2 := by
    intro g
    have h1 : x (G.src g) ^ 2 + x (G.dst g) ^ 2 ≤ ∑ i, x i ^ 2 := by
      rw [← Finset.sum_pair (G.loopless g) (f := fun i => x i ^ 2)]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => sq_nonneg _
    have h2 : (x (G.src g) - x (G.dst g)) ^ 2 ≤ 2 * ∑ i, x i ^ 2 := by linarith [sq_nonneg (x (G.src g) + x (G.dst g))]
    calc _ ≤ M * (2 * ∑ i, x i ^ 2) := mul_le_mul (hwg g) h2 (sq_nonneg _) ((hw g).trans (hwg g))
      _ = _ := by ring
  have hs : ∑ g, w g * (x (G.src g) - x (G.dst g)) ^ 2 = ∑ g, del w e f g * (x (G.src g) - x (G.dst g)) ^ 2 +
      w e * (x (G.src e) - x (G.dst e)) ^ 2 + w f * (x (G.src f) - x (G.dst f)) ^ 2 := by
    rw [← Finset.add_sum_erase univ _ (mem_univ e), ← Finset.add_sum_erase (univ.erase e) _ (Finset.mem_erase.2 ⟨hef.symm, mem_univ f⟩),
      ← Finset.add_sum_erase univ (fun g => del w e f g * (x (G.src g) - x (G.dst g)) ^ 2) (mem_univ e),
      ← Finset.add_sum_erase (univ.erase e) (fun g => del w e f g * (x (G.src g) - x (G.dst g)) ^ 2) (Finset.mem_erase.2 ⟨hef.symm, mem_univ f⟩)]
    rw [del_left w hef, del_right, Finset.sum_congr rfl fun g hg => by rw [← del_ne w hg]]
    ring
  have h1 := hgap x hx
  have h2 := hd e
  have h3 := hd f
  have h4 := mul_le_mul_of_nonneg_right hcard hX
  linarith

/-- **Strict negative correlation under the overlap condition.** Bounded weights, parallel edges allowed. -/
theorem overlap_strict : OverlapStrict.{u, v} := by
  intro δ M hδ
  set M' := max M 1 with hM'
  have hM1 : 1 ≤ M' := le_max_right _ _
  obtain ⟨N, C1, hC1, hN⟩ := list_gap_pos.{u} (δ := δ / 2) (M := M') (by positivity) hM1
  refine ⟨N + ⌈16 * M' / δ⌉₊ + ⌈C1 / δ ^ 2⌉₊ + 1, ?_⟩
  intro V E _ _ G w hw hwM hn hov e f hef hwe hwf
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
  by_cases hinc : G.src e = G.src f ∨ G.src e = G.dst f ∨ G.dst e = G.src f ∨ G.dst e = G.dst f
  · exact snc_meet G w hw hef hwe hwf hinc fun r a b ha hb =>
      reach_of_overlap G hw hwM (by linarith [le_max_left M 1, hM1]) (hov a b) ha hb
  simp only [not_or] at hinc
  obtain ⟨n1, n2, n3, n4⟩ := hinc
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
  refine snc_of_list G w hw hef hwe hwf (hN (rst G w e f) (G.src e) (G.dst e) (G.src f) (G.dst f) (G.loopless e) (G.loopless f) hdis hL0 hb (rst_diag G w e f)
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

/-- **Strict negative correlation on dense simple graphs.** -/
theorem dense_strict : DenseStrict.{u, v} := by
  intro δ hδ
  obtain ⟨n₀, h⟩ := overlap_strict.{u, v} (2 * δ) 1 (by positivity)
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
  refine h G (fun _ => 1) (fun _ => zero_le_one) one' hn ?_ e f hef one_pos one_pos
  intro x y
  have h1 : ∀ z, wt G (fun _ => 1) x z + wt G (fun _ => 1) y z - 1 ≤ min (wt G (fun _ => 1) x z) (wt G (fun _ => 1) y z) := by
    intro z; apply le_min <;> linarith [one' x z, one' y z]
  have h2 := Finset.sum_le_sum fun z (_ : z ∈ univ) => h1 z
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hsum, hsum, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ] at h2
  linarith [hdeg x, hdeg y]

section
variable {V : Type u} {E : Type v} [Fintype E] (G : Network V E) (w : E → ℝ)

/-- With weight 0 on `e` both sides are 0: the strict inequality needs positive weights of both edges. -/
theorem not_SNC_of_zero {e f : E} (h : w e = 0) : ¬ SNC G w e f := by
  have h0 : ∀ A : Finset E → Prop, (∀ F, A F → e ∈ F) → prob G w A = 0 := by
    intro A hA
    unfold prob mass
    rw [Finset.sum_eq_zero, zero_div]
    intro F hF
    exact Finset.prod_eq_zero (hA F (Finset.mem_filter.1 hF).2.2) h
  unfold SNC
  rw [h0 _ fun F h => h.1, h0 _ fun F h => h, zero_mul]
  exact lt_irrefl 0

theorem not_SNC_of_zero' {e f : E} (h : w f = 0) : ¬ SNC G w e f := by
  have h1 := not_SNC_of_zero G w (e := f) (f := e) h
  unfold SNC at h1 ⊢
  rwa [mul_comm, show (fun F : Finset E => e ∈ F ∧ f ∈ F) = fun F => f ∈ F ∧ e ∈ F from funext fun F => propext and_comm]

end

end Dense
