import ThreeVertices.MainStatements

/-!
# Statements of the steps

Each step is a proposition `..._st`; its proof is a theorem `..._pf`, possibly with other `..._st` as hypotheses. The
statements for gluing are in `GluingStatements.lean`, those for graphs with three inner vertices in
`CubeStatements.lean`. `MainFromSteps.lean` derives the two theorems from all of them.
-/

open KGW KGW.PS ForestCorrelations Finset Matrix
open scoped Classical

namespace Three
universe u v

/-! ## Graphs and tables -/

/-- Lemma 2.1: gluing at the terminals. -/
def tabOn_union_st : Prop := ∀ {V : Type u} {E : Type v} [Fintype V] (G : Network V E) (w : E → ℝ)
  (t : Fin 4 → V), Function.Injective t → ∀ L₁ L₂ : Finset E, Disjoint L₁ L₂ →
  Glue.SharedEndpointsIn G (univ.image t) L₁ L₂ →
  tabOn G w (L₁ ∪ L₂) t = tmul (tabOn G w L₁ t) (tabOn G w L₂ t)

/-- Lemma 2.1, a further edge between two terminals. -/
def tabOn_insert_st : Prop := ∀ {V : Type u} {E : Type v} [Fintype V] (G : Network V E) (w : E → ℝ)
  (t : Fin 4 → V), Function.Injective t → (∀ g, 0 ≤ w g) → ∀ (L : Finset E) (e : E), e ∉ L →
  G.src e ∈ univ.image t → G.dst e ∈ univ.image t →
  ∃ v : Fin 6 → ℝ, (∀ i, 0 ≤ v i) ∧ tabOn G w (insert e L) t = ad v (tabOn G w L t)

/-- A piece whose inner vertices lie in a set `I` of at most three vertices has a table `PT s r`
(parallel edges are added up, missing edges have weight 0). -/
def tabOn_piece_st : Prop := ∀ {V : Type u} {E : Type v} [Fintype V] (G : Network V E) (w : E → ℝ)
  (t : Fin 4 → V), Function.Injective t → (∀ g, 0 ≤ w g) → ∀ (L : Finset E) (I : Finset V), I.card ≤ 3 →
  Disjoint I (univ.image t) →
  (∀ e ∈ L, (G.src e ∈ I ∨ G.dst e ∈ I) ∧ G.src e ∈ I ∪ univ.image t ∧ G.dst e ∈ I ∪ univ.image t) →
  ∃ s r, NnG s r ∧ tabOn G w L t = PT s r

/-- Proposition 5.4: a good table of the rest gives negative correlation. -/
def nc_of_good_st : Prop := ∀ {V : Type u} {E : Type v} [Fintype V] [Fintype E] (G : Network V E) (w : E → ℝ),
  (∀ g, 0 ≤ w g) → ∀ e f : E, [G.src e, G.dst e, G.src f, G.dst f].Nodup →
  Good (tabOn G w ((univ.erase e).erase f) ![G.src e, G.dst e, G.src f, G.dst f]) →
  prob G w (fun F => e ∈ F ∧ f ∈ F) ≤ prob G w (fun F => e ∈ F) * prob G w (fun F => f ∈ F)

/-- Proposition 10.3: a terminal without edges. -/
def isolated_st : Prop := ∀ {V : Type u} {E : Type v} [Fintype V] (G : Network V E) (w : E → ℝ)
  (t : Fin 4 → V), Function.Injective t → (∀ g, 0 ≤ w g) → ∀ (L : Finset E) (i : Fin 4),
  (∀ e ∈ L, G.src e ≠ t i ∧ G.dst e ≠ t i) → Good (tabOn G w L t)

/-! ## The pendant move (Section 6) -/

/-- Lemma 6.2: terminal 0 becomes pendant. -/
def pendant_st : Prop := ∀ (T : Tab) (e : ℝ), Nn T → Good T → 0 ≤ e → Good (iso0 T + e • T)

/-! ## Polynomial identities for the quintic (Sections 2, 3 and 6) -/

/-- Lemma 6.1. -/
def iso_scale_st : Prop := ∀ (T : Tab) (lam mu : ℝ),
  Ph (lam • iso0 T + mu • (T - iso0 T)) = lam ^ 2 * mu ^ 3 * Ph T

/-- Proposition 2.2(d), as an identity: `R` is supported on the partitions with `0 ~ 1`, `W` is antisymmetric
and `S` symmetric under the exchange of 0 and 1. `Q` is some polynomial (only its continuity matters). -/
def order_four_st : Prop := ∀ R W S : Tab, (∀ k : Fin 15, 5 ≤ k.val → R k = 0) →
  (∀ k : Fin 15, k.val < 5 → W k = 0) → W 9 = - W 5 → W 8 = - W 6 → W 10 = - W 7 → W 12 = - W 11 →
  W 13 = 0 → W 14 = 0 → S 9 = S 5 → S 8 = S 6 → S 10 = S 7 → S 12 = S 11 →
  ∃ c : Fin 7 → ℝ, ∀ s : ℝ, Ph (R + s • W + s ^ 2 • S) = s ^ 4 * ∑ i, c i * s ^ (i : ℕ)

/-- Proposition 2.2(c): the direction `J` does not change `Ph`. -/
def J_st : Prop := ∀ (T : Tab) (c : ℝ),
  Ph (T + c • (![-1, 1, 1, -1, 0, 1, -1, 0, -1, 1, 0, 0, 0, 0, 0] : Tab)) = Ph T

/-- The table with terminals permuted: the new terminal `a` is the old terminal `σ a`. -/
def permT (σ : Equiv.Perm (Fin 4)) (T : Tab) : Tab := fun k => T (patl id (rep k ∘ σ.symm))

/-- Proposition 2.2(a) and Lemma 2.4(d). -/
def perm_st : Prop := ∀ (σ : Equiv.Perm (Fin 4)) (T : Tab),
  Ph (permT σ T) = Ph T ∧ (Good (permT σ T) ↔ Good T)

/-- The data add under gluing. -/
def dat_mul_st : Prop := ∀ T S : Tab, T 14 = 1 → S 14 = 1 →
  tmul T S 14 = 1 ∧ dat (tmul T S) = (dat T).add (dat S)

/-! ## Paths of good tables (Section 3) -/

/-- Lemma 3.2, last part. -/
def sum_nonneg_st : Prop := ∀ T : Tab, Good T → 0 ≤ T 4 + T 7 + T 11

/-- Corollary 3.6, for real (signed) tables. -/
def path_st : Prop := ∀ T : ℝ → Tab, ContinuousOn T (Set.Icc 0 1) → (∀ s ∈ Set.Icc (0:ℝ) 1, 0 < T s 14) →
  (∀ s ∈ Set.Icc (0:ℝ) 1, 0 < Ph (T s)) → Good (T 0) → ∀ s ∈ Set.Icc (0:ℝ) 1, Good (T s)

/-! ## Gluing (Section 4) -/

/-- Theorem 4.1 for tables with nonnegative entries. -/
def glue_st : Prop := ∀ T S : Tab, Nn T → Nn S → Good T → Good S → Good (tmul T S)

/-! ## Two hubs and the cube (Sections 6 and 7) -/

/-- Proposition 6.4, for tables with nonnegative entries. -/
def two_hubs_st : Prop := ∀ (β : Tab) (a b : Fin 2 → ℝ), Nn β → Good β → (∀ i, 0 ≤ a i) → (∀ i, 0 ≤ b i) →
  Good (TH β a b)

/-- The other facts about the cube family: continuity, constant entry 14, and Lemma 7.4: at `q_i` and at `1 - q_i` the
table is not good (there `T 4 + T 7 + T 11 = -T 14`, and `T 4 + T 10 + T 12 = -T 14`). -/
def cube_side_st : Prop := ∀ U s2 s3 r : Fin 3 → ℝ, (∀ i, 0 < U i) → (∀ i, 0 ≤ s2 i) → (∀ i, 0 ≤ s3 i) →
  (∀ i, 0 ≤ r i) → Continuous (CT U s2 s3 r) ∧ (∀ x, 0 < CT U s2 s3 r x 14) ∧
  ∀ i, ¬ Good (CT U s2 s3 r (qpt U i)) ∧ ¬ Good (CT U s2 s3 r (1 - qpt U i))

/-! ## Small graphs (Section 9) -/

/-- Symmetry of `PT` in the inner vertices and in the terminals. -/
def PT_perm_st : Prop := (∀ (σ : Equiv.Perm (Fin 3)) s r, PT (fun i => s (σ i)) (fun k => r (σ k)) = PT s r) ∧
  ∀ (σ : Equiv.Perm (Fin 4)) s r, PT (fun i a => s i (σ a)) r = permT σ (PT s r)

/-- One inner vertex: terminal 0 is pendant at it. The edges 12, 13, 23 may be present. -/
def link_one_st : Prop := ∀ (a : Fin 4 → ℝ) (x y z : ℝ),
  ad ![0, 0, 0, x, y, z] (PT ![a, 0, 0] 0) =
    iso0 (ad ![a 1, a 2, a 3, x, y, z] one) + a 0 • ad ![a 1, a 2, a 3, x, y, z] one

/-- The inner vertices 0 and 1 are two hubs if terminals 0 and 1 miss the inner vertex 2. The edge 23 may be present. -/
def link_hubs_st : Prop := ∀ s r (z : ℝ), s 2 0 = 0 → s 2 1 = 0 →
  ad ![0, 0, 0, 0, 0, z] (PT s r) =
    TH (ad ![r 2, s 0 2, s 0 3, s 1 2, s 1 3, z] (PT ![![r 1, r 0, s 2 2, s 2 3], 0, 0] 0))
      ![s 0 0, s 1 0] ![s 0 1, s 1 1]

/-- Tables of graphs with nonnegative weights. -/
def PT_nn_st : Prop := ∀ s r, NnG s r → Nn (PT s r)

/-- Step 18: terminals 0 and 1 miss the inner vertex 2. -/
def reduction_st : Prop := ∀ s r, NnG s r → s 2 0 = 0 → s 2 1 = 0 → Good (PT s r)

/-- Theorem 9.1. -/
def pieces_st : Prop := ∀ s r, NnG s r → Good (PT s r)

end Three
