import Dense.StrictTheorems
import Dense.CompleteGraphs

/-!
# Graphs that meet the hypotheses

Complete graphs with any weights in `[m, M]` meet those of `OverlapStrict`. Complete bipartite graphs with weights 1 meet those of `GapStrict` for every pair of
edges, but not those of `OverlapStrict`. The conclusions for these graphs follow.
-/

open Finset ForestCorrelations Dense
open scoped Classical
set_option linter.deprecated false
set_option linter.unusedSectionVars false

namespace Examples
section general
universe u v
variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] (G : Network V E) (w : E → ℝ)

theorem wt_link (hG : Simple G) {g : E} {x y : V} (h : Link G g x y) : wt G w x y = w g := by
  unfold wt
  rw [Finset.sum_eq_single g]
  · rw [if_pos h]
  · intro b _ hb
    rw [if_neg]
    intro hb'
    apply hb; apply hG
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hb' with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact Or.inl ⟨h3.trans h1.symm, h4.trans h2.symm⟩
    · exact Or.inr ⟨h3.trans h2.symm, h4.trans h1.symm⟩
    · exact Or.inr ⟨h3.trans h2.symm, h4.trans h1.symm⟩
    · exact Or.inl ⟨h3.trans h1.symm, h4.trans h2.symm⟩
  · intro h; exact absurd (mem_univ _) h

theorem wt_nolink {x y : V} (h : ∀ g, ¬ Link G g x y) : wt G w x y = 0 := by
  unfold wt; exact Finset.sum_eq_zero fun g _ => if_neg (h g)

theorem wt_nonneg (hw : ∀ g, 0 ≤ w g) (x y : V) : 0 ≤ wt G w x y := by
  unfold wt; exact Finset.sum_nonneg fun g _ => by split_ifs; exacts [hw g, le_rfl]

theorem wt_le (hG : Simple G) {M : ℝ} (h0 : 0 ≤ M) (hw : ∀ g, w g ≤ M) (x y : V) : wt G w x y ≤ M := by
  by_cases h : ∃ g, Link G g x y
  · obtain ⟨g, hg⟩ := h; rw [wt_link G w hG hg]; exact hw g
  · rw [wt_nolink G w (by simpa using h)]; exact h0

theorem del_apply (e f g : E) : del w e f g = if g = e ∨ g = f then 0 else w g := by
  unfold del
  by_cases h1 : g = f <;> by_cases h2 : g = e <;> simp [h1, h2, Function.update_apply]

theorem del_sum {e f : E} (hef : e ≠ f) (D : E → ℝ) : ∑ g, del (fun _ => (1 : ℝ)) e f g * D g = ∑ g, D g - D e - D f := by
  have h : ∀ g, del (fun _ => (1 : ℝ)) e f g * D g = D g - (if g = e then D g else 0) - if g = f then D g else 0 := by
    intro g; rw [del_apply]
    by_cases h1 : g = e
    · subst h1; simp [hef]
    · by_cases h2 : g = f
      · subst h2; simp [h1]
      · simp [h1, h2]
  simp only [h, Finset.sum_sub_distrib, Finset.sum_ite_eq', mem_univ, if_true]

theorem edge_sq (x : V → ℝ) (g : E) : (x (G.src g) - x (G.dst g)) ^ 2 ≤ 2 * ∑ i, x i ^ 2 := by
  have h : x (G.src g) ^ 2 + x (G.dst g) ^ 2 ≤ ∑ i, x i ^ 2 := by
    rw [← Finset.sum_pair (f := fun i => x i ^ 2) (G.loopless g)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => sq_nonneg _
  nlinarith [sq_nonneg (x (G.src g) + x (G.dst g))]

/-- one term is a lower bound for `wbar` and for `kap` -/
theorem big_of (h : E → ℝ) (hw : ∀ g, 0 ≤ h g) (e f : E) {i k : V} (hi : i ∈ ({G.src e, G.dst e} : Finset V)) (hk : k ∈ ({G.src f, G.dst f} : Finset V)) :
    (Fintype.card V : ℝ) ^ 2 * wt G h k i + ∑ j, wt G h i j * wt G h k j ≤
    (Fintype.card V : ℝ) ^ 2 * (∑ i ∈ {G.src e, G.dst e}, ∑ k ∈ {G.src f, G.dst f}, wt G h k i) +
      ∑ i ∈ {G.src e, G.dst e}, ∑ k ∈ {G.src f, G.dst f}, ∑ j, wt G h i j * wt G h k j := by
  have n1 := wt_nonneg G h hw
  apply add_le_add
  · apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    exact (Finset.single_le_sum (f := fun k => wt G h k i) (fun k _ => n1 k i) hk).trans
      (Finset.single_le_sum (f := fun i => ∑ k ∈ ({G.src f, G.dst f} : Finset V), wt G h k i) (fun i _ => Finset.sum_nonneg fun k _ => n1 k i) hi)
  · have n2 : ∀ i k, 0 ≤ ∑ j, wt G h i j * wt G h k j := fun i k => Finset.sum_nonneg fun j _ => mul_nonneg (n1 _ _) (n1 _ _)
    exact (Finset.single_le_sum (f := fun k => ∑ j, wt G h i j * wt G h k j) (fun k _ => n2 i k) hk).trans
      (Finset.single_le_sum (f := fun i => ∑ k ∈ ({G.src f, G.dst f} : Finset V), ∑ j, wt G h i j * wt G h k j) (fun i _ => Finset.sum_nonneg fun k _ => n2 i k) hi)

/-- the hypotheses of `GapStrict` for one graph, one pair and given `δ, M, n₀, C₀` (the text of `Statements.lean`; the use of `h` in `B_snc` checks it) -/
def GapHyp (w : E → ℝ) (e f : E) (δ M : ℝ) (n₀ : ℕ) (C₀ : ℝ) : Prop :=
    (∀ x y, wt G (del w e f) x y ≤ M) ∧ n₀ ≤ Fintype.card V ∧
    (∀ x : V → ℝ, ∑ i, x i = 0 → δ * Fintype.card V * ∑ i, x i ^ 2 ≤ ∑ g, del w e f g * (x (G.src g) - x (G.dst g)) ^ 2) ∧
    C₀ ≤ (Fintype.card V : ℝ) ^ 2 * (∑ i ∈ {G.src e, G.dst e}, ∑ k ∈ {G.src f, G.dst f}, wt G (del w e f) k i) +
      ∑ i ∈ {G.src e, G.dst e}, ∑ k ∈ {G.src f, G.dst f}, ∑ j, wt G (del w e f) i j * wt G (del w e f) k j

end general

/-! ## Complete graphs, any weights in `[m, M]`: the hypotheses of `OverlapStrict` -/
theorem K_link {n : ℕ} {x y : Fin n} (h : x ≠ y) : ∃ g, Link (K n) g x y := by
  rcases lt_or_gt_of_ne h with h | h
  · exact ⟨⟨(x, y), h⟩, Or.inl ⟨rfl, rfl⟩⟩
  · exact ⟨⟨(y, x), h⟩, Or.inr ⟨rfl, rfl⟩⟩

theorem K_overlap {n : ℕ} (hn : 4 ≤ n) {m : ℝ} (hm : 0 < m) (w : {q : Fin n × Fin n // q.1 < q.2} → ℝ) (hw : ∀ g, m ≤ w g) (x y : Fin n) :
    m / 2 * Fintype.card (Fin n) ≤ ∑ z, min (wt (K n) w x z) (wt (K n) w y z) := by
  have h1 : ∀ z, m - ((if z = x then m else 0) + if z = y then m else 0) ≤ min (wt (K n) w x z) (wt (K n) w y z) := by
    intro z
    have p : ∀ x z, (if x = z then 0 else m) ≤ wt (K n) w x z := by
      intro x z
      by_cases h : x = z
      · rw [if_pos h]; exact wt_nonneg _ _ (fun g => hm.le.trans (hw g)) _ _
      · rw [if_neg h]; obtain ⟨g, hg⟩ := K_link h; rw [wt_link _ _ (K_simple n) hg]; exact hw g
    apply le_min
    · refine le_trans ?_ (p x z)
      by_cases h : x = z
      · subst h; simp; split_ifs <;> linarith
      · simp only [if_neg h, if_neg (Ne.symm h)]; split_ifs <;> linarith
    · refine le_trans ?_ (p y z)
      by_cases h : y = z
      · subst h; simp; split_ifs <;> linarith
      · simp only [if_neg h, if_neg (Ne.symm h)]; split_ifs <;> linarith
  refine le_trans ?_ (Finset.sum_le_sum fun z _ => h1 z)
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq', Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
  simp only [mem_univ, if_true]
  have h3 : (4 : ℝ) ≤ n := by exact_mod_cast hn
  nlinarith

/-- complete graphs, all weights in `[m, M]` -/
theorem K_snc (m M : ℝ) (hm : 0 < m) : ∃ N : ℕ, ∀ n, N ≤ n → ∀ w : {q : Fin n × Fin n // q.1 < q.2} → ℝ, (∀ g, m ≤ w g ∧ w g ≤ M) →
    ∀ e f, e ≠ f → SNC (K n) w e f := by
  obtain ⟨N, h⟩ := overlap_strict.{0, 0} (m / 2) M (by positivity)
  refine ⟨max N 4, fun n hn w hw e f hef => ?_⟩
  exact h (K n) w (fun g => hm.le.trans (hw g).1) (wt_le _ _ (K_simple n) (hm.le.trans ((hw e).1.trans (hw e).2)) fun g => (hw g).2)
    (by simpa using (le_max_left _ _).trans hn) (K_overlap ((le_max_right _ _).trans hn) hm w fun g => (hw g).1) e f hef (hm.trans_le (hw e).1) (hm.trans_le (hw f).1)

/-! ## Complete bipartite graphs `K_{m,m}`: the hypotheses of `GapStrict` hold, that of `OverlapStrict` fails -/
def B (m : ℕ) : Network (Fin m ⊕ Fin m) (Fin m × Fin m) := ⟨fun e => Sum.inl e.1, fun e => Sum.inr e.2, fun _ => Sum.inl_ne_inr⟩

theorem B_simple (m : ℕ) : Simple (B m) := by
  rintro ⟨a, b⟩ ⟨c, d⟩ (⟨h1, h2⟩ | ⟨h1, h2⟩)
  · exact Prod.ext (Sum.inl.inj h1) (Sum.inr.inj h2)
  · exact absurd h1 Sum.inl_ne_inr

theorem B_card (m : ℕ) : (Fintype.card (Fin m ⊕ Fin m) : ℝ) = 2 * m := by simp; ring

theorem B_quad (m : ℕ) (x : Fin m ⊕ Fin m → ℝ) (hx : ∑ i, x i = 0) :
    (m : ℝ) * ∑ i, x i ^ 2 ≤ ∑ g, (x ((B m).src g) - x ((B m).dst g)) ^ 2 := by
  rw [Fintype.sum_sum_type] at hx ⊢
  rw [Fintype.sum_prod_type]
  have h : ∀ a, ∑ b, (x ((B m).src (a, b)) - x ((B m).dst (a, b))) ^ 2 = m * x (Sum.inl a) ^ 2 + (∑ b, x (Sum.inr b) ^ 2) - 2 * x (Sum.inl a) * ∑ b, x (Sum.inr b) := by
    intro a
    simp only [B, sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  simp only [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h2 : ∑ b, x (Sum.inr b) = - ∑ a, x (Sum.inl a) := by linarith
  rw [h2]
  nlinarith [sq_nonneg (∑ a, x (Sum.inl a))]

/-- all hypotheses of `GapStrict` for `K_{m,m}`, unit weights, every two distinct edges, `δ = 1/4`, `M = 1`, any `C₀` -/
theorem B_hyp (C₀ : ℝ) (N : ℕ) : ∃ m₀ : ℕ, ∀ m, m₀ ≤ m → ∀ e f : Fin m × Fin m, e ≠ f →
    GapHyp (B m) (fun _ => 1) e f (1 / 4) 1 N C₀ := by
  refine ⟨N + 8 + ⌈C₀⌉₊, fun m hm e f hef => ?_⟩
  have hd : ∀ g, 0 ≤ del (fun _ => (1 : ℝ)) e f g ∧ del (fun _ => (1 : ℝ)) e f g ≤ 1 := fun g => by rw [del_apply]; split_ifs <;> norm_num
  have hmr : (N : ℝ) + 8 + ⌈C₀⌉₊ ≤ m := by exact_mod_cast hm
  have hC := Nat.le_ceil C₀
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hC0 : (0 : ℝ) ≤ ⌈C₀⌉₊ := Nat.cast_nonneg _
  refine ⟨wt_le _ _ (B_simple m) zero_le_one fun g => (hd g).2, by simp; omega, ?_, ?_⟩
  · intro x hx
    rw [del_sum hef, B_card]
    have h1 := B_quad m x hx
    have h2 := edge_sq (B m) x e; have h3 := edge_sq (B m) x f
    have h4 : 0 ≤ ∑ i, x i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    nlinarith
  · -- a common neighbour count for `i = src e`, `k = src f` is `≥ m - 2`
    have key := big_of (B m) (del (fun _ => 1) e f) (fun g => (hd g).1) e f (i := (B m).src e) (k := (B m).src f) (by simp) (by simp)
    refine le_trans ?_ key
    have p1 : 0 ≤ (Fintype.card (Fin m ⊕ Fin m) : ℝ) ^ 2 * wt (B m) (del (fun _ => 1) e f) ((B m).src f) ((B m).src e) :=
      mul_nonneg (sq_nonneg _) (wt_nonneg _ _ (fun g => (hd g).1) _ _)
    have p2 : (m : ℝ) - 2 ≤ ∑ j, wt (B m) (del (fun _ => 1) e f) ((B m).src e) j * wt (B m) (del (fun _ => 1) e f) ((B m).src f) j := by
      rw [Fintype.sum_sum_type]
      have q : ∀ (a b : Fin m), wt (B m) (del (fun _ => 1) e f) (Sum.inl a) (Sum.inr b) = del (fun _ => (1 : ℝ)) e f (a, b) :=
        fun a b => wt_link (B m) _ (B_simple m) (g := (a, b)) (Or.inl ⟨rfl, rfl⟩)
      have r1 : 0 ≤ ∑ a, wt (B m) (del (fun _ => 1) e f) ((B m).src e) (Sum.inl a) * wt (B m) (del (fun _ => 1) e f) ((B m).src f) (Sum.inl a) :=
        Finset.sum_nonneg fun a _ => mul_nonneg (wt_nonneg _ _ (fun g => (hd g).1) _ _) (wt_nonneg _ _ (fun g => (hd g).1) _ _)
      have r2 : ∀ b, (1 : ℝ) - ((if b = e.2 then 1 else 0) + if b = f.2 then 1 else 0) ≤
          wt (B m) (del (fun _ => 1) e f) ((B m).src e) (Sum.inr b) * wt (B m) (del (fun _ => 1) e f) ((B m).src f) (Sum.inr b) := by
        intro b
        change _ ≤ wt (B m) (del (fun _ => 1) e f) (Sum.inl e.1) (Sum.inr b) * wt (B m) (del (fun _ => 1) e f) (Sum.inl f.1) (Sum.inr b)
        rw [q, q]
        by_cases h1 : b = e.2
        · rw [if_pos h1]; refine le_trans ?_ (mul_nonneg (hd _).1 (hd _).1); split_ifs <;> norm_num
        · by_cases h2 : b = f.2
          · rw [if_pos h2]; refine le_trans ?_ (mul_nonneg (hd _).1 (hd _).1); split_ifs <;> norm_num
          · have s1 : ¬ ((e.1, b) = e ∨ (e.1, b) = f) := by
              rintro (h | h)
              · exact h1 (congrArg Prod.snd h)
              · exact h2 (congrArg Prod.snd h)
            have s2 : ¬ ((f.1, b) = e ∨ (f.1, b) = f) := by
              rintro (h | h)
              · exact h1 (congrArg Prod.snd h)
              · exact h2 (congrArg Prod.snd h)
            rw [del_apply, del_apply, if_neg s1, if_neg s2, if_neg h1, if_neg h2]; norm_num
      have r3 := Finset.sum_le_sum fun b (_ : b ∈ (univ : Finset (Fin m))) => r2 b
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq', Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin] at r3
      simp only [mem_univ, if_true] at r3
      linarith
    linarith

/-- Strict negative correlation for every two edges of a large complete bipartite graph `K_{m,m}` -/
theorem B_snc : ∃ m₀ : ℕ, ∀ m, m₀ ≤ m → ∀ e f, e ≠ f → SNC (B m) (fun _ => 1) e f := by
  obtain ⟨n₀, C₀, h⟩ := gap_strict.{0, 0} (1 / 4) 1 (by norm_num)
  obtain ⟨m₀, h'⟩ := B_hyp C₀ n₀
  refine ⟨m₀, fun m hm e f hef => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := h' m hm e f hef
  exact h (B m) (fun _ => 1) e f (fun _ => zero_le_one) one_pos one_pos hef h1 h2 h3 (Or.inr h4)

/-- the overlap hypothesis fails for `K_{m,m}`, for every `δ > 0`: `gap_strict` is not a restatement of `overlap_strict` -/
theorem B_no_overlap (m : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    ¬ ∀ x y, δ * Fintype.card (Fin (m + 1) ⊕ Fin (m + 1)) ≤ ∑ z, min (wt (B (m + 1)) (fun _ => 1) x z) (wt (B (m + 1)) (fun _ => 1) y z) := by
  intro h
  have h := h (Sum.inl 0) (Sum.inr 0)
  rw [Finset.sum_eq_zero, B_card] at h
  · have : (0 : ℝ) < δ * (2 * ((m + 1 : ℕ) : ℝ)) := by positivity
    linarith
  · intro z _
    have n0 := wt_nonneg (B (m + 1)) (fun _ => 1) fun _ => zero_le_one
    rcases z with z | z
    · rw [wt_nolink (B (m + 1)) _ (x := Sum.inl 0) (y := Sum.inl z), min_eq_left (n0 _ _)]
      rintro g (⟨-, h⟩ | ⟨-, h⟩) <;> exact absurd h Sum.inr_ne_inl
    · rw [wt_nolink (B (m + 1)) _ (x := Sum.inr 0) (y := Sum.inr z), min_eq_right (n0 _ _)]
      rintro g (⟨h, -⟩ | ⟨h, -⟩) <;> exact absurd h Sum.inl_ne_inr
end Examples
