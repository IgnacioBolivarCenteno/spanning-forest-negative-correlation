import ThreeVertices.Correlation.NegativeCorrelation
import ThreeVertices.Correlation.IsolatedQuintic

/-!
# A terminal without edges (Proposition 10.3, step 19 of `README.md`)

`three_ineq` is the inequality `Q^2 Z ≤ P12 P13 P23` for three vertices of a graph (Lemma 10.2), from the Rayleigh property
of the forest polynomial, which is a theorem of the library `ForestCorrelations`.
-/

open KGW KGW.PS ForestCorrelations Finset Matrix
open scoped Classical

namespace Three.CorrelationAux
universe u v

set_option maxRecDepth 20000

/-! ## Three vertices -/

theorem prod_three {κ : Type*} [Fintype κ] (A B C : κ) (s s' t : ℝ) :
    ∏ D, (1 + ((if A = D then s else 0) + (if B = D then s' else 0) + (if C = D then t else 0))) =
      (1 + s) * (1 + s') * (1 + t) - (if A = B then s * s' * (1 + t) else 0) - (if A = C then s * t * (1 + s') else 0)
        - (if B = C then s' * t * (1 + s) else 0) + (if A = B ∧ A = C then 2 * s * s' * t else 0) := by
  rw [← Finset.prod_subset (Finset.subset_univ ({A, B, C} : Finset κ)) (by
    intro D _ hD
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hD
    simp [Ne.symm hD.1, Ne.symm hD.2.1, Ne.symm hD.2.2])]
  by_cases hAB : A = B
  · subst hAB
    by_cases hAC : A = C
    · subst hAC; simp; ring
    · simp [Finset.prod_pair hAC, hAC, Ne.symm hAC]; ring
  · by_cases hAC : A = C
    · subst hAC
      rw [show ({A, B, A} : Finset κ) = {A, B} by ext; simp; tauto, Finset.prod_pair hAB]
      simp [hAB, Ne.symm hAB]; ring
    · by_cases hBC : B = C
      · subst hBC
        rw [show ({A, B, B} : Finset κ) = {A, B} by ext; simp, Finset.prod_pair hAB]
        simp [hAB, Ne.symm hAB]; ring
      · rw [Finset.prod_insert (by simp [hAB, hAC]), Finset.prod_pair hBC]
        simp [hAB, hAC, hBC, Ne.symm hAB, Ne.symm hAC, Ne.symm hBC]; ring

section
variable {V : Type u} {E : Type v} (G : Network V E) (w : E → ℝ)

noncomputable def load3 (a b c : V) (s s' t : ℝ) : V → ℝ := fun i =>
  (if i = a then s else 0) + (if i = b then s' else 0) + (if i = c then t else 0)

theorem componentLoad_load3 [Fintype V] (F : Finset E) (a b c : V) (s s' t : ℝ) (C : Component G F) :
    componentLoad G F (load3 a b c s s' t) C = (if componentOf G F a = C then s else 0)
      + (if componentOf G F b = C then s' else 0) + (if componentOf G F c = C then t else 0) := by
  have h : ∀ i : V, (if componentOf G F i = C then load3 a b c s s' t i else 0) =
      (if i = a then (if componentOf G F a = C then s else 0) else 0)
      + (if i = b then (if componentOf G F b = C then s' else 0) else 0)
      + (if i = c then (if componentOf G F c = C then t else 0) else 0) := by
    intro i
    unfold load3
    by_cases h1 : i = a <;> by_cases h2 : i = b <;> by_cases h3 : i = c <;>
      by_cases h4 : componentOf G F i = C <;> simp_all
  rw [componentLoad, Finset.sum_congr rfl fun i _ => h i]
  simp [Finset.sum_add_distrib]

theorem poly3 [Fintype V] (L : Finset E) (a b c : V) (s s' t : ℝ) :
    forestPolynomial G L w (diagonal (load3 a b c s s' t)) =
      massOn G w L (fun _ => True) * ((1 + s) * (1 + s') * (1 + t))
        - massOn G w L (fun F => Conn G F a b) * (s * s' * (1 + t))
        - massOn G w L (fun F => Conn G F a c) * (s * t * (1 + s'))
        - massOn G w L (fun F => Conn G F b c) * (s' * t * (1 + s))
        + massOn G w L (fun F => Conn G F a b ∧ Conn G F a c) * (2 * s * s' * t) := by
  rw [forestPolynomial_diagonal]
  simp only [componentLoad_load3, prod_three, componentOf_eq_iff]
  rw [Finset.sum_filter]
  simp only [massOn, Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun F _ => ?_
  by_cases h0 : IsForest G F <;> by_cases h1 : Conn G F a b <;> by_cases h2 : Conn G F a c <;>
    by_cases h3 : Conn G F b c <;> simp [h0, h1, h2, h3] <;> ring

theorem load3_X [Fintype V] (a b c : V) (s s' t : ℝ) : diagonal (load3 a b c s s' t)
    + vecMulVec (Pi.single a 1) (Pi.single a 1) = (diagonal (load3 a b c (s + 1) s' t) : Matrix V V ℝ) := by
  ext i j
  by_cases h : i = j
  · subst h
    by_cases h1 : i = a <;> simp [vecMulVec_apply, load3, h1]; ring
  · by_cases h1 : i = a
    · subst h1; simp [vecMulVec_apply, h, Ne.symm h]
    · simp [vecMulVec_apply, h, h1]

theorem load3_Y [Fintype V] (a b c : V) (s s' t : ℝ) : diagonal (load3 a b c s s' t)
    + vecMulVec (Pi.single b 1) (Pi.single b 1) = (diagonal (load3 a b c s (s' + 1) t) : Matrix V V ℝ) := by
  ext i j
  by_cases h : i = j
  · subst h
    by_cases h1 : i = b <;> simp [vecMulVec_apply, load3, h1]; ring
  · by_cases h1 : i = b
    · subst h1; simp [vecMulVec_apply, h, Ne.symm h]
    · simp [vecMulVec_apply, h, h1]

/-- `Q^2 Z ≤ P_ab P_ac P_bc`. -/
theorem three_ineq [Fintype V] (hw : ∀ g, 0 ≤ w g) (L : Finset E) (a b c : V) :
    massOn G w L (fun _ => True) * massOn G w L (fun F => Conn G F a b ∧ Conn G F a c) ^ 2 ≤
      massOn G w L (fun F => Conn G F a b) * massOn G w L (fun F => Conn G F a c)
        * massOn G w L (fun F => Conn G F b c) := by
  have hZ : 0 < massOn G w L (fun _ => True) := massOn_pos G w hw L trivial
  have hR : ∀ t : ℝ, _ := fun t => forestPolynomial_Rayleigh G L w (fun e _ => hw e) (diagonal (load3 a b c 0 0 t))
    (Matrix.isSymm_diagonal _) (Pi.single a 1) (Pi.single b 1)
  simp only [load3_X, load3_Y, poly3] at hR
  generalize massOn G w L (fun _ => True) = Z at *
  generalize massOn G w L (fun F => Conn G F a b) = Pab at *
  generalize massOn G w L (fun F => Conn G F a c) = Pac at *
  generalize massOn G w L (fun F => Conn G F b c) = Pbc at *
  generalize massOn G w L (fun F => Conn G F a b ∧ Conn G F a c) = Q at *
  have h1 : ∀ t : ℝ, 0 ≤ (Z * Pab - 2 * Z * Q + Pac * Pbc) * (t * t) + (2 * Z * Pab - 2 * Z * Q) * t + Z * Pab := by
    intro t
    have := hR t
    linarith
  have h2 := discrim_le_zero h1
  have h3 : discrim (Z * Pab - 2 * Z * Q + Pac * Pbc) (2 * Z * Pab - 2 * Z * Q) (Z * Pab)
      = 4 * Z * (Z * Q ^ 2 - Pab * Pac * Pbc) := by rw [discrim]; ring
  rw [h3] at h2
  have h4 : Z * Q ^ 2 - Pab * Pac * Pbc ≤ 0 := by
    by_contra h; rw [not_le] at h
    exact absurd h2 (not_le.2 (by positivity))
  linarith

/-- The inequality for the table of a graph. -/
theorem tab_ineq [Fintype V] (hw : ∀ g, 0 ≤ w g) (L : Finset E) (t : Fin 4 → V) :
    Zt (tabOn G w L t) * H0 (tabOn G w L t) ^ 2
      ≤ P12 (tabOn G w L t) * P13 (tabOn G w L t) * P23 (tabOn G w L t) := by
  have h := three_ineq G w hw L (t 1) (t 2) (t 3)
  have e1 : massOn G w L (fun F => Conn G F (t 1) (t 2)) = P12 (tabOn G w L t) := by
    have e : massOn G w L (fun F => Conn G F (t 1) (t 2)) = massOn G w L (fun F => 4 ∈ Full.bitsF G t F) :=
      massOn_congr' G w L fun F _ => by simp [Full.mem_bitsF, USF.gp4]
    rw [e, massOn_bits G w L t (fun S => 4 ∈ S), sum15, P12]; simp [cls]
  have e2 : massOn G w L (fun F => Conn G F (t 1) (t 3)) = P13 (tabOn G w L t) := by
    have e : massOn G w L (fun F => Conn G F (t 1) (t 3)) = massOn G w L (fun F => 5 ∈ Full.bitsF G t F) :=
      massOn_congr' G w L fun F _ => by simp [Full.mem_bitsF, USF.gp4]
    rw [e, massOn_bits G w L t (fun S => 5 ∈ S), sum15, P13]; simp [cls]
  have e3 : massOn G w L (fun F => Conn G F (t 2) (t 3)) = P23 (tabOn G w L t) := by
    have e : massOn G w L (fun F => Conn G F (t 2) (t 3)) = massOn G w L (fun F => 1 ∈ Full.bitsF G t F) :=
      massOn_congr' G w L fun F _ => by simp [Full.mem_bitsF, USF.gp4]
    rw [e, massOn_bits G w L t (fun S => 1 ∈ S), sum15, P23]; simp [cls]
  have e4 : massOn G w L (fun F => Conn G F (t 1) (t 2) ∧ Conn G F (t 1) (t 3)) = H0 (tabOn G w L t) := by
    have e : massOn G w L (fun F => Conn G F (t 1) (t 2) ∧ Conn G F (t 1) (t 3))
        = massOn G w L (fun F => (fun S : Finset (Fin 6) => 4 ∈ S ∧ 5 ∈ S) (Full.bitsF G t F)) :=
      massOn_congr' G w L fun F _ => by simp [Full.mem_bitsF, USF.gp4]
    rw [e, massOn_bits G w L t (fun S => 4 ∈ S ∧ 5 ∈ S), sum15, H0]; simp [cls]
  rwa [e1, e2, e3, e4, mass_true G w L t] at h

end

/-! ## Terminal 0 isolated -/

section
variable {V : Type u} {E : Type v} (G : Network V E) (w : E → ℝ)

theorem conn_isolated {F : Finset E} {x : V} (h : ∀ e ∈ F, G.src e ≠ x ∧ G.dst e ≠ x) {y z : V}
    (hc : Conn G F y z) : (y = x ↔ z = x) := by
  induction hc with
  | rel a b hab =>
    obtain ⟨e, he, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := hab
    · subst h1; subst h2; exact iff_of_false (h e he).1 (h e he).2
    · subst h1; subst h2; exact iff_of_false (h e he).2 (h e he).1
  | refl a => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

theorem Iz_of_zero (f : Tab) (h0 : f 0 = 0) (h1 : f 1 = 0) (h2 : f 2 = 0) (h3 : f 3 = 0) (h4 : f 4 = 0) (h5 : f 5 = 0)
    (h6 : f 6 = 0) (h7 : f 7 = 0) (h8 : f 8 = 0) (h11 : f 11 = 0) : f = Iz (f 9) (f 10) (f 12) (f 13) (f 14) := by
  funext k
  fin_cases k <;> simp [Iz, h0, h1, h2, h3, h4, h5, h6, h7, h8, h11]

theorem tab_iso (L : Finset E) (t : Fin 4 → V) (ht : Function.Injective t)
    (h : ∀ e ∈ L, G.src e ≠ t 0 ∧ G.dst e ≠ t 0) : ∃ Q E3 E2 E1 D : ℝ, tabOn G w L t = Iz Q E3 E2 E1 D := by
  have hz : ∀ k : Fin 15, (0 ∈ cls k ∨ 2 ∈ cls k ∨ 3 ∈ cls k) → tabOn G w L t k = 0 := by
    intro k hk
    rw [tabOn_cls]
    unfold massOn
    refine Finset.sum_eq_zero fun F hF => if_neg ?_
    rintro ⟨-, hb⟩
    rw [← hb] at hk
    simp only [Full.mem_bitsF] at hk
    have hF' : ∀ e ∈ F, G.src e ≠ t 0 ∧ G.dst e ≠ t 0 := fun e he => h e (Finset.mem_powerset.1 hF he)
    have no : ∀ j : Fin 4, j ≠ 0 → ¬ Conn G F (t 0) (t j) := fun j hj hc =>
      hj (ht ((conn_isolated G hF' hc).1 rfl))
    rcases hk with hk | hk | hk
    · exact no 1 (by decide) hk
    · exact no 2 (by decide) hk
    · exact no 3 (by decide) hk
  exact ⟨_, _, _, _, _, Iz_of_zero _ (hz 0 (by decide)) (hz 1 (by decide)) (hz 2 (by decide)) (hz 3 (by decide))
    (hz 4 (by decide)) (hz 5 (by decide)) (hz 6 (by decide)) (hz 7 (by decide)) (hz 8 (by decide)) (hz 11 (by decide))⟩

end

/-! ## Relabelling -/

theorem cls_rep : ∀ (k : Fin 15) (i j : Fin 4), USF.mkR (cls k) i j = true ↔ rep k i = rep k j := by decide +kernel

theorem cls_mem : ∀ (k : Fin 15) (x : Fin 6), x ∈ cls k ↔ rep k (USF.gp4 x).1 = rep k (USF.gp4 x).2 := by
  decide +kernel

theorem rep_patl_aux : ∀ (a b c d i j : Fin 4), rep (patl id ![a, b, c, d]) i = rep (patl id ![a, b, c, d]) j ↔
    (![a, b, c, d] : Fin 4 → Fin 4) i = (![a, b, c, d] : Fin 4 → Fin 4) j := by
  decide +kernel

theorem rep_patl (l : Fin 4 → Fin 4) (i j : Fin 4) : rep (patl id l) i = rep (patl id l) j ↔ l i = l j := by
  have e : l = ![l 0, l 1, l 2, l 3] := by funext x; fin_cases x <;> rfl
  rw [e]; exact rep_patl_aux _ _ _ _ i j

section
variable {V : Type u} {E : Type v} (G : Network V E) (w : E → ℝ)

theorem bits_iff (t : Fin 4 → V) (F : Finset E) (k : Fin 15) :
    Full.bitsF G t F = cls k ↔ ∀ i j, (Conn G F (t i) (t j) ↔ rep k i = rep k j) := by
  constructor
  · intro h i j
    rw [← Full.mkR_bitsF G t F i j, h]; exact cls_rep k i j
  · intro h
    ext x
    rw [Full.mem_bitsF, h, cls_mem]

theorem tabOn_perm (σ : Equiv.Perm (Fin 4)) (L : Finset E) (t : Fin 4 → V) :
    permT σ (tabOn G w L t) = tabOn G w L (t ∘ σ) := by
  funext k
  rw [permT, tabOn_cls, tabOn_cls]
  refine massOn_congr' G w L fun F _ => ?_
  rw [bits_iff, bits_iff]
  simp only [rep_patl, Function.comp]
  constructor
  · intro h i j; simpa using h (σ i) (σ j)
  · intro h i j; simpa using h (σ.symm i) (σ.symm j)

end

theorem isolated_pf' (h_perm : perm_st) : isolated_st.{u, v} := by
  intro V E _ G w t ht hw L i hi
  have h0 : Good (tabOn G w L (t ∘ Equiv.swap 0 i)) := by
    have ht' : Function.Injective (t ∘ Equiv.swap 0 i) := ht.comp (Equiv.injective _)
    obtain ⟨Q, E3, E2, E1, D, e⟩ := tab_iso G w L (t ∘ Equiv.swap 0 i) ht' (by
      intro e he; simpa using hi e he)
    have hN := tabOn_nn G w hw L _ ht'
    have hI := tab_ineq G w hw L (t ∘ Equiv.swap 0 i)
    rw [e] at hN hI ⊢
    refine good_Iz hN.2 (hN.1 13) (hN.1 12) (hN.1 10) ?_
    simp only [Iz, Zt_eq, P12, P13, P23, H0, Matrix.cons_val] at hI
    linarith
  rw [← tabOn_perm] at h0
  exact ((h_perm _ _).2).1 h0

end Three.CorrelationAux
