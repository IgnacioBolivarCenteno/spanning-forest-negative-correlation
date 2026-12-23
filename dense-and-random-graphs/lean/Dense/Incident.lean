import Dense.Offdiag
import Dense.Statements

/-!
# Two edges with a common end

`e = ra` and `f = rb` are strictly negatively correlated if their weights are positive and a path with positive weights joins `a` to `b` without
passing through `r`, or if `a = b`. The Rayleigh inequality of the forest polynomial holds at every real symmetric matrix. At the diagonal matrix of
the loads plus `u` at the entries `(a, b)`, `(b, a)` its right side is larger by `(2 u S - u ^ 2 R) U`, with `S > 0` because of the path; its left side is the same.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

open Finset Matrix ForestCorrelations
open scoped Classical

namespace Dense
universe u v
variable {V : Type u} {E : Type v} [Fintype E] (G : Network V E)

/-- The strict form of `edge_negative_of_sector_sign`. -/
theorem snc_of_sector (w : E → ℝ) {e f : E} (hef : e ≠ f) (hw : ∀ g, 0 ≤ w g) (he : 0 < w e) (hf : 0 < w f)
    (h : mass G (Function.update (Function.update w e 1) f 1) (fun F => e ∉ F ∧ f ∉ F) *
        mass G (Function.update (Function.update w e 1) f 1) (fun F => e ∈ F ∧ f ∈ F) <
      mass G (Function.update (Function.update w e 1) f 1) (fun F => e ∈ F ∧ f ∉ F) *
        mass G (Function.update (Function.update w e 1) f 1) (fun F => e ∉ F ∧ f ∈ F)) : SNC G w e f := by
  have hZ0 : 0 < mass G w (fun _ => True) := total_mass_pos G w hw
  obtain ⟨hZ, hPe, hPf⟩ := two_label_sector_masses G w e f
  obtain ⟨hn, hA, hB, hU⟩ := two_label_weight_coefficients G w hef (w e) (w f)
  simp only [Function.update_eq_self] at hn hA hB hU
  set n := mass G (Function.update (Function.update w e 1) f 1) (fun F => e ∉ F ∧ f ∉ F)
  set A := mass G (Function.update (Function.update w e 1) f 1) (fun F => e ∈ F ∧ f ∉ F)
  set B := mass G (Function.update (Function.update w e 1) f 1) (fun F => e ∉ F ∧ f ∈ F)
  set U := mass G (Function.update (Function.update w e 1) f 1) (fun F => e ∈ F ∧ f ∈ F)
  rw [hn, hA, hB, hU] at hZ
  rw [hA, hU] at hPe
  rw [hB, hU] at hPf
  unfold SNC prob
  rw [hU, hPe, hPf, div_mul_div_comm, div_lt_div_iff₀ hZ0 (mul_pos hZ0 hZ0)]
  have h1 : 0 < w e * w f * (A * B - n * U) := mul_pos (mul_pos he hf) (sub_pos.2 h)
  have h2 : (w e * A + w e * w f * U) * (w f * B + w e * w f * U) - w e * w f * U * mass G w (fun _ => True) = w e * w f * (A * B - n * U) := by
    rw [hZ]; ring
  have h3 := mul_pos (h2 ▸ h1) hZ0
  linarith

theorem unit_nonneg {w : E → ℝ} (hw : ∀ g, 0 ≤ w g) (e f : E) (g : E) : 0 ≤ Function.update (Function.update w e 1) f 1 g := by
  by_cases h1 : g = f
  · subst h1; simp
  · by_cases h2 : g = e
    · subst h2; simp [Function.update_of_ne h1]
    · simp [Function.update_of_ne h1, Function.update_of_ne h2, hw g]

theorem unit_left (w : E → ℝ) {e f : E} (hef : e ≠ f) : Function.update (Function.update w e 1) f 1 e = 1 := by simp [Function.update_of_ne hef]

theorem unit_right (w : E → ℝ) (e f : E) : Function.update (Function.update w e 1) f 1 f = 1 := by simp

omit [Fintype E] in
theorem conn_empty_iff (a b : V) : Conn G (∅ : Finset E) a b ↔ a = b := by
  constructor
  · intro h
    induction h with
    | rel _ _ h => obtain ⟨_, he, _⟩ := h; exact (Finset.notMem_empty _ he).elim
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  · rintro rfl
    exact Relation.EqvGen.refl _

theorem forest_single (e : E) : IsForest G {e} := by
  have h := (isForest_insert_iff G (Finset.notMem_empty e)).2 ⟨isForest_empty G, fun h => G.loopless e ((conn_empty_iff G _ _).1 h)⟩
  simpa using h

/-- Parallel edges of positive weight. -/
theorem snc_parallel (w : E → ℝ) {e f : E} (hef : e ≠ f) (hw : ∀ g, 0 ≤ w g) (he : 0 < w e) (hf : 0 < w f)
    (h1 : G.src e = G.src f) (h2 : G.dst e = G.dst f) : SNC G w e f := by
  apply snc_of_sector G w hef hw he hf
  have hU : mass G (Function.update (Function.update w e 1) f 1) (fun F => e ∈ F ∧ f ∈ F) = 0 := by
    apply le_antisymm _ (mass_nonneg G _ (unit_nonneg hw e f) _)
    apply le_of_not_gt
    rw [mass_pos_iff G _ (unit_nonneg hw e f)]
    rintro ⟨F, hF, ⟨heF, hfF⟩, -⟩
    apply hF e heF
    rw [h1, h2]
    exact conn_of_mem G (Finset.mem_erase.2 ⟨hef.symm, hfF⟩)
  rw [hU, mul_zero]
  apply mul_pos
  · rw [mass_pos_iff G _ (unit_nonneg hw e f)]
    exact ⟨{e}, forest_single G e, ⟨by simp, by simpa using hef.symm⟩, fun g hg => by rw [Finset.mem_singleton.1 hg, unit_left w hef]; exact one_pos⟩
  · rw [mass_pos_iff G _ (unit_nonneg hw e f)]
    exact ⟨{f}, forest_single G f, ⟨by simpa using hef, by simp⟩, fun g hg => by rw [Finset.mem_singleton.1 hg, unit_right]; exact one_pos⟩

omit [Fintype E] in
theorem spoke_square [DecidableEq V] (e : E) : vecMulVec (spokeDirection G e) (spokeDirection G e) = diagonal (spokeDirection G e) := by
  ext i j
  by_cases hij : i = j
  · subst hij; by_cases hi : i = G.dst e <;> simp [vecMulVec, spokeDirection, hi]
  · by_cases hi : i = G.dst e
    · subst hi; simp [diagonal, vecMulVec, spokeDirection, hij, Ne.symm hij]
    · simp [diagonal, vecMulVec, spokeDirection, hij, hi]

theorem path_labels (w : E → ℝ) {r a b : V} (h : Reach G w {r} a b) :
    ∃ P : Finset E, (∀ g ∈ P, 0 < w g ∧ G.src g ≠ r) ∧ Conn G P a b := by
  refine ⟨positiveLabels G w {r}, fun g hg => ?_, ((reach_iff_conn_positiveLabels G w _ _ _).1 h).2.2⟩
  have h1 := (Finset.mem_filter.1 hg).2
  exact ⟨h1.1, by simpa using h1.2.1⟩

/-- The common end is the source of both edges, and no edge points to it. -/
theorem snc_outward [Fintype V] [DecidableEq V] {e f : E} (hef : e ≠ f) {root : V} (he : G.src e = root) (hf : G.src f = root)
    (horiented : ∀ g, G.dst g ≠ root) (w : E → ℝ) (hw : ∀ g, 0 ≤ w g) (hwe : 0 < w e) (hwf : 0 < w f)
    (hpath : Reach G w {root} (G.dst e) (G.dst f)) : SNC G w e f := by
  by_cases hab : G.dst e = G.dst f
  · exact snc_parallel G w hef hw hwe hwf (he.trans hf.symm) hab
  apply snc_of_sector G w hef hw hwe hwf
  let L : Finset E := Finset.univ.filter (fun g => G.src g ≠ root)
  let T : Finset E := Finset.univ.filter (fun g => G.src g = root)
  have hL : ∀ g ∈ L, G.src g ≠ root ∧ G.dst g ≠ root := fun g hg => ⟨(Finset.mem_filter.mp hg).2, horiented g⟩
  have hT : ∀ g ∈ T, G.src g = root := fun g hg => (Finset.mem_filter.mp hg).2
  have heT : e ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩
  have hfT : f ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf⟩
  have hcover : L ∪ T = Finset.univ := by
    ext g
    by_cases h : G.src g = root <;> simp [L, T, h]
  let weights := fun s t : ℝ => Function.update (Function.update w e s) f t
  let m := spokeVertexLoad G T (weights 0 0)
  let X := spokeDirection G e
  let Y := spokeDirection G f
  have hmass (s t : ℝ) : mass G (weights s t) (fun _ => True) = forestPolynomial G L w (diagonal (m + s • X + t • Y)) := by
    have hloads (s t : ℝ) : spokeVertexLoad G T (weights s t) = m + s • X + t • Y := by
      have heq : weights s t = Function.update (Function.update (weights 0 0) e s) f t := by
        funext g
        by_cases hfg : g = f
        · subst g
          simp [weights]
        · by_cases heg : g = e
          · subst g
            simp [weights, Function.update_of_ne hef]
          · simp [weights, Function.update_of_ne heg, Function.update_of_ne hfg]
      rw [heq, spokeVertexLoad_update G T _ hfT, spokeVertexLoad_update G T _ heT]
      simp [weights, m, X, Y, Function.update_of_ne hef, Function.update_of_ne (Ne.symm hef)]
    have heq : ∀ g ∈ L, weights s t g = w g := by
      intro g hg
      have hne : g ≠ e := fun h => (hL g hg).1 (h.symm ▸ he)
      have hnf : g ≠ f := fun h => (hL g hg).1 (h.symm ▸ hf)
      simp [weights, Function.update_of_ne hne, Function.update_of_ne hnf]
    rw [← massOn_univ, ← hcover, massOn_union_spokes G hL hT]
    have hdiam := forestPolynomial_diagonal G L (weights s t) (spokeVertexLoad G T (weights s t))
    simp only [componentLoad_spokeVertexLoad] at hdiam
    rw [← hdiam, hloads]
    unfold forestPolynomial
    apply Finset.sum_congr rfl
    intro F hF
    congr 1
    exact Finset.prod_congr rfl fun g hg => heq g ((Finset.mem_powerset.mp (Finset.mem_filter.mp hF).1) hg)
  have hpoly (s t : ℝ) := (hmass s t).symm.trans (two_label_partition_function G w hef s t)
  set n := mass G (Function.update (Function.update w e 1) f 1) (fun F => e ∉ F ∧ f ∉ F)
  set A := mass G (Function.update (Function.update w e 1) f 1) (fun F => e ∈ F ∧ f ∉ F)
  set B := mass G (Function.update (Function.update w e 1) f 1) (fun F => e ∉ F ∧ f ∈ F)
  set U := mass G (Function.update (Function.update w e 1) f 1) (fun F => e ∈ F ∧ f ∈ F) with hUdef
  -- both edges can be in a forest
  have hU : 0 < U := by
    rw [hUdef, mass_pos_iff G _ (unit_nonneg hw e f)]
    refine ⟨insert e {f}, (isForest_insert_iff G (by simpa using hef)).2 ⟨forest_single G f, fun hc => ?_⟩, ⟨by simp, by simp⟩, ?_⟩
    · rw [show ({f} : Finset E) = insert f ∅ from rfl, conn_insert] at hc
      simp only [InsertionConn, conn_empty_iff] at hc
      rcases hc with hc | ⟨-, hc⟩ | ⟨hc, -⟩
      · exact G.loopless e hc
      · exact hab hc.symm
      · exact horiented f (hc.symm.trans he)
    · intro g hg
      rcases Finset.mem_insert.1 hg with rfl | hg
      · rw [unit_left w hef]; exact one_pos
      · rw [Finset.mem_singleton.1 hg, unit_right]; exact one_pos
  have hm : ∀ i, 0 ≤ m i := by
    intro i
    apply Finset.sum_nonneg
    intro g _
    change 0 ≤ Function.update (Function.update w e 0) f 0 g
    by_cases h1 : g = f
    · subst h1; simp
    · by_cases h2 : g = e
      · subst h2; simp [Function.update_of_ne h1]
      · simp [Function.update_of_ne h1, Function.update_of_ne h2, hw g]
  have hX : ∀ i, 0 ≤ X i := fun i => by simp only [X, spokeDirection]; split_ifs <;> norm_num
  have hY : ∀ i, 0 ≤ Y i := fun i => by simp only [Y, spokeDirection]; split_ifs <;> norm_num
  set S0 := S G L w m (G.dst e) (G.dst f) with hS0
  set R0 := Rsep G L w m (G.dst e) (G.dst f) with hR0
  have hS : 0 < S0 := by
    obtain ⟨P, hP, hc⟩ := path_labels G w hpath
    exact S_pos G L hw hm ⟨P, fun g hg => Finset.mem_filter.2 ⟨mem_univ _, (hP g hg).2⟩, fun g hg => (hP g hg).1, hc⟩
  have hR : 0 ≤ R0 := Rsep_nonneg G L hw hm _ _
  have hoff (s t u : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) : forestPolynomial G L w (diagonal (m + s • X + t • Y) + u • offd (G.dst e) (G.dst f)) =
      n + s * A + t * B + s * t * U + 2 * u * S0 - u ^ 2 * R0 := by
    have hc : ∀ i, i ≠ G.dst e → i ≠ G.dst f → (m + s • X + t • Y) i = m i := fun i h1 h2 => by simp [X, Y, spokeDirection, h1, h2]
    rw [forestPolynomial_offd G L w (fun i => ?_), hpoly, S_congr G L w hc, Rsep_congr G L w hc]
    have := hm i; have := mul_nonneg hs (hX i); have := mul_nonneg ht (hY i)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith
  set u : ℝ := S0 / (R0 + 1) with hu
  have hsym : (diagonal m + u • offd (G.dst e) (G.dst f)).IsSymm := by
    apply Matrix.IsSymm.add (Matrix.isSymm_diagonal m)
    apply Matrix.IsSymm.smul
    ext i j
    simp only [Matrix.transpose_apply, offd]
    rw [add_comm]
    congr 1 <;> simp only [and_comm]
  have hRay := forestPolynomial_Rayleigh G L w (fun g _ => hw g) _ hsym X Y
  dsimp only at hRay
  have dX : vecMulVec X X = diagonal X := spoke_square G e
  have dY : vecMulVec Y Y = diagonal Y := spoke_square G f
  rw [dX, dY] at hRay
  have hd : ∀ x y : V → ℝ, diagonal (x + y) = diagonal x + diagonal y := fun x y => (diagonal_add x y).symm
  have k00 := hoff 0 0 u le_rfl le_rfl
  have k10 := hoff 1 0 u zero_le_one le_rfl
  have k01 := hoff 0 1 u le_rfl zero_le_one
  have k11 := hoff 1 1 u zero_le_one zero_le_one
  simp only [zero_smul, one_smul, add_zero, zero_mul, one_mul, mul_zero] at k00 k10 k01 k11
  simp only [hd] at k00 k10 k01 k11
  have r1 : diagonal m + u • offd (G.dst e) (G.dst f) + diagonal X = diagonal m + diagonal X + u • offd (G.dst e) (G.dst f) := by abel
  have r2 : diagonal m + u • offd (G.dst e) (G.dst f) + diagonal Y = diagonal m + diagonal Y + u • offd (G.dst e) (G.dst f) := by abel
  have r3 : diagonal m + diagonal X + u • offd (G.dst e) (G.dst f) + diagonal Y = diagonal m + diagonal X + diagonal Y + u • offd (G.dst e) (G.dst f) := by abel
  rw [r1, r2, r3, k00, k10, k01, k11] at hRay
  have hgain : 0 < 2 * u * S0 - u ^ 2 * R0 := by
    have hu0 : 0 < u := div_pos hS (by linarith)
    have h1 : u * (R0 + 1) = S0 := div_mul_cancel₀ _ (by linarith : R0 + 1 ≠ 0)
    have h2 : 2 * u * S0 - u ^ 2 * R0 = u * S0 + u ^ 2 := by rw [← h1]; ring
    rw [h2]; positivity
  have h1 := mul_pos hgain hU
  linarith

/-- **Two edges with a common end**: positive weights and a path of positive weights between the two other ends that avoids the common end. -/
theorem snc_incident [Fintype V] {e f : E} (hef : e ≠ f) {root a b : V} (he : Link G e root a) (hf : Link G f root b)
    (w : E → ℝ) (hw : ∀ g, 0 ≤ w g) (hwe : 0 < w e) (hwf : 0 < w f) (hpath : Reach G w {root} a b) : SNC G w e f := by
  have dst : ∀ g x, Link G g root x → (orientAt G root).src g = root ∧ (orientAt G root).dst g = x := by
    intro g x hg
    have h1 := (link_orientAt G root g root x).2 hg
    rcases h1 with h1 | h1
    · exact h1
    · exact absurd h1.2 (orientAt_dst_ne G root g)
  have h := snc_outward (orientAt G root) hef (dst e a he).1 (dst f b hf).1 (orientAt_dst_ne G root) w hw hwe hwf
    (by rw [(dst e a he).2, (dst f b hf).2]; simpa only [Reach, link_orientAt] using hpath)
  simpa only [SNC, prob_orientAt] using h

theorem incident_strict : IncidentStrict.{u, v} := fun G w _ _ _ _ _ hw hwe hwf hef he hf hpath => snc_incident G hef he hf w hw hwe hwf hpath

end Dense
