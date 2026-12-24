import ThreeGaps.Main

/-!
# Graphs with a symmetry of order three

If an automorphism of the weighted graph fixes `d` and maps `a → b → c → a`, the three gaps are
equal, hence nonnegative. The sign of the gap of `ad` and `bc` does not depend on the weights of two
edges `ad` and `bc`.
-/

noncomputable section
open ForestCorrelations
open scoped Classical
namespace ThreeGaps
universe u v
variable {V : Type u} {E : Type v} (G : Network V E)

lemma conn_comm {F : Finset E} {x y : V} : Conn G F x y ↔ Conn G F y x :=
  ⟨fun h => conn_symm G h, fun h => conn_symm G h⟩

section maps
variable {G}

lemma IsAut.symm {φ : V ≃ V} {ψ : E ≃ E} (h : IsAut G φ ψ) : IsAut G φ.symm ψ.symm := by
  intro g
  have h1 := h (ψ.symm g)
  rw [Equiv.apply_symm_apply] at h1
  rcases h1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨by rw [h1, Equiv.symm_apply_apply], by rw [h2, Equiv.symm_apply_apply]⟩
  · exact Or.inr ⟨by rw [h2, Equiv.symm_apply_apply], by rw [h1, Equiv.symm_apply_apply]⟩

lemma conn_map_of {φ : V ≃ V} {ψ : E ≃ E} (h : IsAut G φ ψ) {F : Finset E} {x y : V}
    (hc : Conn G F x y) : Conn G (F.map ψ.toEmbedding) (φ x) (φ y) := by
  induction hc with
  | rel x y hxy =>
      obtain ⟨e, he, hl⟩ := hxy
      refine Relation.EqvGen.rel _ _ ⟨ψ e, Finset.mem_map_of_mem _ he, ?_⟩
      rcases hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact h e
      · exact (h e).symm
  | refl x => exact conn_refl G _ _
  | symm x y _ ih => exact conn_symm G ih
  | trans x y z _ _ ih₁ ih₂ => exact conn_trans G ih₁ ih₂

lemma conn_map {φ : V ≃ V} {ψ : E ≃ E} (h : IsAut G φ ψ) (F : Finset E) (x y : V) :
    Conn G (F.map ψ.toEmbedding) (φ x) (φ y) ↔ Conn G F x y := by
  refine ⟨fun hc => ?_, conn_map_of h⟩
  have h1 := conn_map_of h.symm hc
  have h2 : (F.map ψ.toEmbedding).map ψ.symm.toEmbedding = F := by
    ext g; simp
  rwa [h2, Equiv.symm_apply_apply, Equiv.symm_apply_apply] at h1

lemma forest_map {φ : V ≃ V} {ψ : E ≃ E} (h : IsAut G φ ψ) (F : Finset E) :
    IsForest G (F.map ψ.toEmbedding) ↔ IsForest G F := by
  have key : ∀ g, Conn G ((F.map ψ.toEmbedding).erase (ψ g)) (G.src (ψ g)) (G.dst (ψ g)) ↔
      Conn G (F.erase g) (G.src g) (G.dst g) := by
    intro g
    have h1 : (F.map ψ.toEmbedding).erase (ψ g) = (F.erase g).map ψ.toEmbedding := by
      ext x; simp [Finset.mem_erase]
    rw [h1, conn_link G (h g), conn_map h]
  constructor
  · intro hF g hg hc
    exact hF (ψ g) (Finset.mem_map_of_mem _ hg) ((key g).2 hc)
  · intro hF g hg hc
    obtain ⟨g', hg', rfl⟩ := Finset.mem_map.1 hg
    exact hF g' hg' ((key g').1 hc)

variable [Fintype E]

lemma mass_map {φ : V ≃ V} {ψ : E ≃ E} (h : IsAut G φ ψ) (w : E → ℝ) (hw : ∀ g, w (ψ g) = w g)
    (A : Finset E → Prop) : mass G w A = mass G w (fun F => A (F.map ψ.toEmbedding)) := by
  unfold mass
  rw [Finset.sum_filter, Finset.sum_filter, Finset.powerset_univ]
  refine (Fintype.sum_equiv (Equiv.finsetCongr ψ) _ _ fun F => ?_).symm
  simp only [Equiv.finsetCongr_apply, forest_map h, Finset.prod_map, Equiv.coe_toEmbedding, hw]

lemma prob_map {φ : V ≃ V} {ψ : E ≃ E} (h : IsAut G φ ψ) (w : E → ℝ) (hw : ∀ g, w (ψ g) = w g)
    (A : Finset E → Prop) : prob G w A = prob G w (fun F => A (F.map ψ.toEmbedding)) := by
  rw [prob, prob, mass_map h w hw A]

lemma gap_map {φ : V ≃ V} {ψ : E ≃ E} (h : IsAut G φ ψ) (w : E → ℝ) (hw : ∀ g, w (ψ g) = w g)
    (i j k l : V) : gap G w (φ i) (φ j) (φ k) (φ l) = gap G w i j k l := by
  unfold gap
  rw [prob_map h w hw (fun F => ¬ Conn G F (φ i) (φ j)), prob_map h w hw (fun F => ¬ Conn G F (φ k) (φ l)),
    prob_map h w hw (fun F => CanAddBoth G F (φ i) (φ j) (φ k) (φ l))]
  simp only [canAddBoth_iff, conn_map h]

end maps

variable [Fintype E]

lemma gap_swap (w : E → ℝ) (i j k l : V) : gap G w i j k l = gap G w k l i j := by
  unfold gap
  have h : ∀ F, CanAddBoth G F i j k l ↔ CanAddBoth G F k l i j := fun F => by
    rw [canAddBoth_iff, canAddBoth_iff, conn_comm G (x := k) (y := i), conn_comm G (x := l) (y := j),
      conn_comm G (x := k) (y := j), conn_comm G (x := l) (y := i)]
    tauto
  simp only [h]; ring

lemma gap_flip (w : E → ℝ) (i j k l : V) : gap G w i j k l = gap G w j i k l := by
  unfold gap
  have h : ∀ F, CanAddBoth G F i j k l ↔ CanAddBoth G F j i k l := fun F => by
    rw [canAddBoth_iff, canAddBoth_iff, conn_comm G (x := j) (y := i)]
    tauto
  simp only [h, conn_comm G (x := i) (y := j)]

/-- `Z²` times the gap. -/
def bigGap (w : E → ℝ) (i j k l : V) : ℝ :=
  mass G w (fun F => ¬ Conn G F i j) * mass G w (fun F => ¬ Conn G F k l)
    - mass G w (fun _ => True) * mass G w (fun F => CanAddBoth G F i j k l)

lemma gap_nonneg_iff (w : E → ℝ) (hw : ∀ g, 0 ≤ w g) (i j k l : V) :
    0 ≤ gap G w i j k l ↔ 0 ≤ bigGap G w i j k l := by
  have hZ := total_mass_pos G w hw
  have h : gap G w i j k l = bigGap G w i j k l / mass G w (fun _ => True) ^ 2 := by
    unfold gap bigGap prob
    field_simp
  rw [h, le_div_iff₀ (by positivity), zero_mul]

lemma mass_split (w : E → ℝ) (e : E) (A : Finset E → Prop) :
    mass G w A = massOn G w (Finset.univ.erase e) A + w e * massOn G w (Finset.univ.erase e)
      (fun F => ¬ Conn G F (G.src e) (G.dst e) ∧ A (insert e F)) := by
  have h := massOn_insert G w (Finset.univ.erase e) e (Finset.notMem_erase e _) A
  rwa [Finset.insert_erase (Finset.mem_univ e), massOn_univ] at h

/-- `Z²` times the gap of `ij` and `kl` does not depend on the weight of an edge `ij`. -/
lemma bigGap_weight {w w' : E → ℝ} {e : E} (h : ∀ g, g ≠ e → w' g = w g) {i j : V}
    (he : Link G e i j) (k l : V) : bigGap G w' i j k l = bigGap G w i j k l := by
  have hU : ∀ A, massOn G w' (Finset.univ.erase e) A = massOn G w (Finset.univ.erase e) A := fun A => by
    refine Finset.sum_congr rfl fun F hF => ?_
    rw [Finset.prod_congr rfl fun g hg => h g (Finset.ne_of_mem_erase (Finset.mem_powerset.1 hF hg))]
  have hc : ∀ F, Conn G (insert e F) i j := fun F =>
    (conn_link G he).1 (conn_of_mem G (Finset.mem_insert_self e F))
  have main : ∀ x : E → ℝ, bigGap G x i j k l =
      massOn G x (Finset.univ.erase e) (fun F => ¬ Conn G F i j) *
        massOn G x (Finset.univ.erase e) (fun F => ¬ Conn G F k l) -
      massOn G x (Finset.univ.erase e) (fun _ => True) *
        massOn G x (Finset.univ.erase e) (fun F => CanAddBoth G F i j k l) := by
    intro x
    have z : massOn G x (Finset.univ.erase e) (fun _ => False) = 0 :=
      Finset.sum_eq_zero fun F _ => by simp
    have b : ∀ F, (¬ Conn G F i j ∧ ¬ Conn G (insert e F) k l) = CanAddBoth G F i j k l := fun F => by
      have s : ∀ {x y}, Conn G F x y ↔ Conn G F y x := conn_comm G
      rw [canAddBoth_iff, conn_insert, InsertionConn, eq_iff_iff]
      rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [s (x := k) (y := G.src e), s (x := k) (y := G.dst e)]; tauto
      · rw [s (x := k) (y := G.src e), s (x := k) (y := G.dst e)]; tauto
    have b' : ∀ F, CanAddBoth G (insert e F) i j k l = False := fun F =>
      eq_false fun h => h.1 (hc F)
    unfold bigGap
    rw [mass_split G x e (fun F => ¬ Conn G F i j), mass_split G x e (fun F => ¬ Conn G F k l),
      mass_split G x e (fun _ => True), mass_split G x e (fun F => CanAddBoth G F i j k l)]
    simp only [conn_link G he, hc, b, b', not_true_eq_false, and_false, and_true, z]
    ring
  rw [main, main, hU, hU, hU, hU]

theorem corollary4 : Corollary4.{u, v} := by
  intro V E _ _ G w hw φ ψ h hψ a b c d hab hbc hca hd nab nad e f he hf w' hw' hww
  have nac : a ≠ c := by
    rintro rfl
    exact nab (hca.symm.trans hab)
  have h1 := gap_map h w hψ a d b c
  have h2 := gap_map h w hψ b d c a
  rw [hab, hbc, hca, hd] at *
  have e1 : gap G w a c b d = gap G w a d b c := by
    rw [← h1, gap_swap G w b d c a, gap_flip G w c a b d]
  have e2 : gap G w a b c d = gap G w a d b c := by
    rw [← h1, ← h2, gap_swap G w c d a b]
  have t := theorem1 G w hw a b c d
  have s : 0 ≤ spread G w a b c d := by unfold spread; positivity
  have g0 : 0 ≤ gap G w a d b c := by linarith
  have g1 : 0 ≤ gap G w' a d b c := by
    let w1 := Function.update w e (w' e)
    have hef := ne_of_link G he hf nab nac
    have k1 : bigGap G w1 a d b c = bigGap G w a d b c :=
      bigGap_weight G (fun g hg => Function.update_of_ne hg _ _) he b c
    have k2 : bigGap G w' b c a d = bigGap G w1 b c a d :=
      bigGap_weight G (fun g hg => by
        by_cases hge : g = e
        · subst hge; simp [w1]
        · rw [hww g hge hg]; exact (Function.update_of_ne hge _ _).symm) hf a d
    have hw1 : ∀ g, 0 ≤ w1 g := fun g => by
      by_cases hge : g = e
      · subst hge; simpa [w1] using hw' g
      · simpa [w1, Function.update_of_ne hge] using hw g
    rw [gap_swap, gap_nonneg_iff G w' hw', k2, ← gap_nonneg_iff G w1 hw1, gap_swap,
      gap_nonneg_iff G w1 hw1, k1, ← gap_nonneg_iff G w hw]
    exact g0
  have r := deficit_eq G w' (ne_of_link G he hf nab nac) he hf
  have : 0 ≤ deficit G w' e f := by
    rw [r]; exact mul_nonneg (mul_nonneg (hw' e) (hw' f)) g1
  unfold deficit at this
  linarith

end ThreeGaps
