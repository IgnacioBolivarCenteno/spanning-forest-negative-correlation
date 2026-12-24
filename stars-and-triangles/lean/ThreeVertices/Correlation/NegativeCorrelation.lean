import ThreeVertices.GoodTables

/-! # Negative correlation from a good table (Proposition 5.4, step 20 of `README.md`) -/

open KGW KGW.PS ForestCorrelations Finset Matrix
open scoped Classical

namespace Three.CorrelationAux
universe u v

set_option maxRecDepth 20000

/-- The pairs (numbered `01, 23, 02, 03, 12, 13`) joined in the partition number `k`. -/
def cls : Fin 15 → Finset (Fin 6) :=
  ![{0,1,2,3,4,5}, {0,2,4}, {0,3,5}, {0,1}, {0}, {1,2,3}, {2,5}, {2}, {3,4}, {1,4,5}, {4}, {3}, {5}, {1}, ∅]

theorem cls_cover : ∀ S : Finset (Fin 6), USF.transB (USF.mkR S) = true → ∃ k, S = cls k := by decide +kernel

theorem cls_inj : Function.Injective cls := by decide +kernel

section
variable {V : Type u} {E : Type v} (G : Network V E) (w : E → ℝ)

theorem tabOn_cls (L : Finset E) (t : Fin 4 → V) (k : Fin 15) :
    tabOn G w L t k = massOn G w L (fun F => Full.bitsF G t F = cls k) := by
  fin_cases k <;> rfl

theorem massOn_congr' (L : Finset E) {A B : Finset E → Prop} (h : ∀ F ⊆ L, (A F ↔ B F)) :
    massOn G w L A = massOn G w L B := by
  unfold massOn
  exact Finset.sum_congr rfl fun F hF => by rw [h F (Finset.mem_powerset.1 hF)]

theorem massOn_nn (hw : ∀ g, 0 ≤ w g) (L : Finset E) (A : Finset E → Prop) : 0 ≤ massOn G w L A := by
  unfold massOn
  refine Finset.sum_nonneg fun F _ => ?_
  split_ifs
  · exact Finset.prod_nonneg fun e _ => hw e
  · exact le_rfl

theorem massOn_pos (hw : ∀ g, 0 ≤ w g) (L : Finset E) {A : Finset E → Prop} (h : A ∅) : 0 < massOn G w L A := by
  unfold massOn
  refine Finset.sum_pos' (fun F _ => ?_) ⟨∅, Finset.empty_mem_powerset L, ?_⟩
  · split_ifs
    · exact Finset.prod_nonneg fun e _ => hw e
    · exact le_rfl
  · rw [if_pos ⟨isForest_empty G, h⟩, Finset.prod_empty]; exact one_pos

/-- An event that depends only on the class is a sum over the 15 classes. -/
theorem massOn_bits (L : Finset E) (t : Fin 4 → V) (Q : Finset (Fin 6) → Prop) :
    massOn G w L (fun F => Q (Full.bitsF G t F)) = ∑ k, if Q (cls k) then tabOn G w L t k else 0 := by
  have h1 : ∀ k, (if Q (cls k) then tabOn G w L t k else 0) = ∑ F ∈ L.powerset, if Q (cls k) then
      (if IsForest G F ∧ Full.bitsF G t F = cls k then ∏ e ∈ F, w e else 0) else 0 := by
    intro k
    split_ifs with h
    · rw [tabOn_cls]; unfold massOn; exact Finset.sum_congr rfl fun F _ => by congr
    · simp
  simp only [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun F _ => ?_
  obtain ⟨k, hk⟩ := cls_cover _ (Full.transB_bitsF G t F)
  rw [Finset.sum_eq_single k]
  · by_cases hQ : Q (cls k) <;> by_cases hF : IsForest G F <;> simp [hk, hQ, hF]
  · intro j _ hj
    have : ¬ (IsForest G F ∧ Full.bitsF G t F = cls j) := fun h => hj (cls_inj (h.2.symm.trans hk))
    rw [if_neg this, ite_self]
  · intro h; exact absurd (Finset.mem_univ k) h

theorem tabOn_nn (hw : ∀ g, 0 ≤ w g) (L : Finset E) (t : Fin 4 → V) (ht : Function.Injective t) :
    Nn (tabOn G w L t) := by
  refine ⟨fun k => by rw [tabOn_cls]; exact massOn_nn G w hw L _, ?_⟩
  rw [tabOn_cls]
  refine massOn_pos G w hw L ?_
  rw [show cls 14 = ∅ from rfl]
  ext k
  simp only [Full.mem_bitsF, conn_empty_iff, Finset.notMem_empty, iff_false]
  intro h
  have := ht h
  fin_cases k <;> simp [USF.gp4] at this

theorem mass_true (L : Finset E) (t : Fin 4 → V) : massOn G w L (fun _ => True) = Zt (tabOn G w L t) := by
  rw [massOn_bits G w L t (fun _ => True)]; simp [Zt]

theorem sum15 (f : Fin 15 → ℝ) : ∑ k, f k = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11
    + f 12 + f 13 + f 14 := by
  simp [Fin.sum_univ_succ]; ring

theorem mass_sep01 (L : Finset E) (t : Fin 4 → V) :
    massOn G w L (fun F => ¬ Conn G F (t 0) (t 1)) = Zt (tabOn G w L t) - P01 (tabOn G w L t) := by
  have e : massOn G w L (fun F => ¬ Conn G F (t 0) (t 1)) = massOn G w L (fun F => 0 ∉ Full.bitsF G t F) :=
    massOn_congr' G w L fun F _ => by simp [Full.mem_bitsF, USF.gp4]
  rw [e, massOn_bits G w L t (fun S => 0 ∉ S), sum15, Zt_eq, P01]
  simp [cls]; ring

theorem mass_sep23 (L : Finset E) (t : Fin 4 → V) :
    massOn G w L (fun F => ¬ Conn G F (t 2) (t 3)) = Zt (tabOn G w L t) - P23 (tabOn G w L t) := by
  have e : massOn G w L (fun F => ¬ Conn G F (t 2) (t 3)) = massOn G w L (fun F => 1 ∉ Full.bitsF G t F) :=
    massOn_congr' G w L fun F _ => by simp [Full.mem_bitsF, USF.gp4]
  rw [e, massOn_bits G w L t (fun S => 1 ∉ S), sum15, Zt_eq, P23]
  simp [cls]; ring

theorem mass_sepU (L : Finset E) (t : Fin 4 → V) :
    massOn G w L (fun F => ¬ Conn G F (t 2) (t 3) ∧ ¬ (Conn G F (t 0) (t 1) ∨ (Conn G F (t 0) (t 2) ∧
      Conn G F (t 1) (t 3)) ∨ (Conn G F (t 0) (t 3) ∧ Conn G F (t 1) (t 2)))) =
      tabOn G w L t 14 + tabOn G w L t 7 + tabOn G w L t 11 + tabOn G w L t 10 + tabOn G w L t 12 := by
  have e : massOn G w L (fun F => ¬ Conn G F (t 2) (t 3) ∧ ¬ (Conn G F (t 0) (t 1) ∨ (Conn G F (t 0) (t 2) ∧
      Conn G F (t 1) (t 3)) ∨ (Conn G F (t 0) (t 3) ∧ Conn G F (t 1) (t 2)))) =
      massOn G w L (fun F => (fun S : Finset (Fin 6) => 1 ∉ S ∧ ¬ (0 ∈ S ∨ (2 ∈ S ∧ 5 ∈ S) ∨ (3 ∈ S ∧ 4 ∈ S)))
        (Full.bitsF G t F)) :=
    massOn_congr' G w L fun F _ => by simp [Full.mem_bitsF, USF.gp4]
  rw [e, massOn_bits G w L t (fun S => 1 ∉ S ∧ ¬ (0 ∈ S ∨ (2 ∈ S ∧ 5 ∈ S) ∨ (3 ∈ S ∧ 4 ∈ S))), sum15]
  simp [cls]; ring

end

/-! ## `ell_1 ≥ 0` for good tables -/

theorem c_sq_le {x y c : ℝ} (hx : x ^ 2 ≤ 1) (h : 0 ≤ Mm x y c) (hy : y ^ 2 ≤ 1) : c ^ 2 ≤ 1 := by
  have e : Mm x y c = (1 - x ^ 2) * (1 - c ^ 2) - (y + x * c) ^ 2 := by simp only [Mm]; ring
  rcases hx.lt_or_eq with h1 | h1
  · rw [e] at h
    have h2 : 0 ≤ (1 - x ^ 2) * (1 - c ^ 2) := by nlinarith [sq_nonneg (y + x * c)]
    have h3 := nonneg_of_mul_nonneg_right h2 (by linarith : (0:ℝ) < 1 - x ^ 2)
    linarith
  · rw [Mm_eq, h1] at h
    have h2 : c = -(x * y) := by nlinarith [sq_nonneg (c + x * y)]
    have h3 : c ^ 2 = x ^ 2 * y ^ 2 := by rw [h2]; ring
    rw [h3, h1, one_mul]; exact hy

/-- The inequality for admissible good tables. -/
theorem ell1_adm {T : Tab} (hT : Admissible T) (hg : Good T) : Zt T * L1 T ≤ P01 T * P23 T := by
  obtain ⟨k0, k1, -, -, m, -⟩ := closure_Reg_subset
    ((allSigns_iff_closure T hT.nn hT.pos).1 ((good_iff_allSigns hT.nn).1 hg))
  have hc := c_sq_le k0 m k1
  obtain ⟨hZ, p1, p2, p3, p12, p13, p23⟩ := hT.pos
  have a2 : 0 < A2 T := mul_pos p2 p13
  have a3 : 0 < A3 T := mul_pos p3 p12
  have e : inv7 T 4 = -d1 T / (2 * √(A2 T * A3 T)) := rfl
  have hs : 0 < √(A2 T * A3 T) := Real.sqrt_pos.2 (mul_pos a2 a3)
  have hs2 : √(A2 T * A3 T) ^ 2 = A2 T * A3 T := Real.sq_sqrt (mul_pos a2 a3).le
  rw [e, div_pow, div_le_one (by positivity), mul_pow, hs2] at hc
  have h1 : d1 T ≤ A2 T + A3 T := by
    have : d1 T ^ 2 ≤ (A2 T + A3 T) ^ 2 := by nlinarith [sq_nonneg (A2 T - A3 T)]
    exact le_of_sq_le_sq this (by positivity) 
  have h2 : d1 T = A2 T + A3 T - A1 T + Zt T * L1 T := by simp only [d1]; ring
  have h3 : A1 T = P01 T * P23 T := rfl
  linarith

theorem ad_eps (ε : ℝ) (T : Tab) : ad (fun _ => ε) T = edAll ε ε ε ε ε ε T := rfl

theorem eps_entries (ε : ℝ) (T : Tab) : edAll ε ε ε ε ε ε T 4 = T 4 + ε * T 14 ∧ edAll ε ε ε ε ε ε T 7 = T 7 + ε * T 14 ∧
    edAll ε ε ε ε ε ε T 11 = T 11 + ε * T 14 ∧ edAll ε ε ε ε ε ε T 10 = T 10 + ε * T 14 ∧
    edAll ε ε ε ε ε ε T 12 = T 12 + ε * T 14 ∧ edAll ε ε ε ε ε ε T 13 = T 13 + ε * T 14 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [edAll, ed0, ed1, ed2, ed3, ed4, ed5]

attribute [local irreducible] ed0 ed1 ed2 ed3 ed4 ed5 edAll Ph inv7

theorem ell1_good {T : Tab} (hN : Nn T) (hg : Good T) : Zt T * L1 T ≤ P01 T * P23 T := by
  have key : ∀ ε : ℝ, 0 < ε → Zt (edAll ε ε ε ε ε ε T) * L1 (edAll ε ε ε ε ε ε T)
      ≤ P01 (edAll ε ε ε ε ε ε T) * P23 (edAll ε ε ε ε ε ε T) := by
    intro ε hε
    have hn : Nn (edAll ε ε ε ε ε ε T) := (Nn_edAll hN hε.le hε.le hε.le hε.le hε.le hε.le).1
    have hgood : Good (edAll ε ε ε ε ε ε T) := by
      rw [← ad_eps]; exact hg.add_edges fun _ => hε.le
    obtain ⟨e4, e7, e11, e10, e12, e13⟩ := eps_entries ε T
    have pε : 0 < ε * T 14 := mul_pos hε hN.2
    have n := hn.1
    have o := hN.1
    refine ell1_adm ⟨n, hn.2, ?_, ?_, ?_, ?_, ?_, ?_⟩ hgood
    · unfold P01; linarith [n 0, n 1, n 2, n 3, o 4]
    · unfold P02; linarith [n 0, n 1, n 5, n 6, o 7]
    · unfold P03; linarith [n 0, n 2, n 5, n 8, o 11]
    · unfold P12; linarith [n 0, n 1, n 8, n 9, o 10]
    · unfold P13; linarith [n 0, n 2, n 6, n 9, o 12]
    · unfold P23; linarith [n 0, n 3, n 5, n 9, o 13]
  have hc : Continuous fun ε : ℝ => edAll ε ε ε ε ε ε T :=
    continuous_edAll_w continuous_id continuous_id continuous_id continuous_id continuous_id
      continuous_id continuous_const
  obtain ⟨cZ, c01, -, -, -, -, c23, -, -, -, -, cL1, -, -⟩ := continuous_marg
  have h1 : Continuous fun ε : ℝ => P01 (edAll ε ε ε ε ε ε T) * P23 (edAll ε ε ε ε ε ε T)
      - Zt (edAll ε ε ε ε ε ε T) * L1 (edAll ε ε ε ε ε ε T) :=
    ((c01.comp hc).mul (c23.comp hc)).sub ((cZ.comp hc).mul (cL1.comp hc))
  have h2 := (h1.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have h3 := ge_of_tendsto h2 (Filter.eventually_of_mem self_mem_nhdsWithin fun ε hε => sub_nonneg.2 (key ε hε))
  simp only [edAll_zero] at h3
  linarith

/-! ## Negative correlation -/

theorem nc_of_good_pf' : nc_of_good_st.{u, v} := by
  intro V E _ _ G w hw e f hnd hg
  have hef : e ≠ f := by
    rintro rfl; simp at hnd
  set t : Fin 4 → V := ![G.src e, G.dst e, G.src f, G.dst f] with ht
  have htinj : Function.Injective t := by
    obtain ⟨hab, hac, had, hbc, hbd, hcd⟩ :
        G.src e ≠ G.dst e ∧ G.src e ≠ G.src f ∧ G.src e ≠ G.dst f ∧ G.dst e ≠ G.src f ∧
          G.dst e ≠ G.dst f ∧ G.src f ≠ G.dst f := by
      simpa [and_assoc] using hnd
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      simp_all [t, Ne.symm hab, Ne.symm hac, Ne.symm had, Ne.symm hbc, Ne.symm hbd, Ne.symm hcd]
  set L : Finset E := (univ.erase e).erase f with hL
  let ν := Function.update (Function.update w e 0) f 0
  have hνL : ∀ A : Finset E → Prop, mass G ν A = massOn G w L A := by
    intro A
    rw [← massOn_eq_mass_of_zero_outside G ν L A]
    · unfold massOn
      refine Finset.sum_congr rfl fun F hF => ?_
      have : ∏ g ∈ F, ν g = ∏ g ∈ F, w g := by
        refine Finset.prod_congr rfl fun g hgF => ?_
        have h1 := Finset.mem_powerset.1 hF hgF
        rw [hL, Finset.mem_erase, Finset.mem_erase] at h1
        simp [ν, Function.update_of_ne h1.1, Function.update_of_ne h1.2.1]
      rw [this]
    · intro g hgL
      rw [hL, Finset.mem_erase, Finset.mem_erase] at hgL
      by_cases h1 : g = f
      · subst h1; simp [ν]
      · have h2 : g = e := by by_contra h2; exact hgL ⟨h1, h2, Finset.mem_univ g⟩
        subst h2; simp [ν, Function.update_of_ne h1]
  obtain ⟨hn₀, hA₀, hB₀, hU₀⟩ := disjoint_sector_masses G w hw hef
  change mass G w (fun F => e ∉ F ∧ f ∉ F) = mass G ν (fun _ => True) at hn₀
  change mass G w (fun F => e ∈ F ∧ f ∉ F) = w e * mass G ν (fun F => ¬ Conn G F (t 0) (t 1)) at hA₀
  change mass G w (fun F => e ∉ F ∧ f ∈ F) = w f * mass G ν (fun F => ¬ Conn G F (t 2) (t 3)) at hB₀
  change mass G w (fun F => e ∈ F ∧ f ∈ F) = w e * (w f * mass G ν (fun F =>
        ¬ Conn G F (t 2) (t 3) ∧ ¬ Conn G (insert f F) (t 0) (t 1))) at hU₀
  have hUc : massOn G w L (fun F => ¬ Conn G F (t 2) (t 3) ∧ ¬ Conn G (insert f F) (t 0) (t 1)) =
      massOn G w L (fun F => ¬ Conn G F (t 2) (t 3) ∧ ¬ (Conn G F (t 0) (t 1) ∨ (Conn G F (t 0) (t 2) ∧
      Conn G F (t 1) (t 3)) ∨ (Conn G F (t 0) (t 3) ∧ Conn G F (t 1) (t 2)))) :=
    massOn_congr' G w L fun F _ => by rw [conn_insert_ends_iff]; exact Iff.rfl
  rw [hνL, mass_true G w L t] at hn₀
  rw [hνL, mass_sep01] at hA₀
  rw [hνL, mass_sep23] at hB₀
  rw [hνL, hUc, mass_sepU] at hU₀
  have hN := tabOn_nn G w hw L t htinj
  have hell := ell1_good hN hg
  set T := tabOn G w L t
  have hZpos := Zt_pos hN
  have hloc : Zt T * (T 14 + T 7 + T 11 + T 10 + T 12) ≤ (Zt T - P01 T) * (Zt T - P23 T) := by
    have e1 : (Zt T - P01 T) * (Zt T - P23 T) - Zt T * (T 14 + T 7 + T 11 + T 10 + T 12)
        = P01 T * P23 T - Zt T * L1 T := by
      have : T 14 + T 7 + T 11 + T 10 + T 12 = Zt T - P01 T - P23 T + L1 T := by
        simp only [Zt_eq, P01, P23, L1, Wt, F1, F2, F3]; ring
      rw [this]; ring
    linarith
  obtain ⟨hZ, hPe, hPf⟩ := two_label_sector_masses G w e f
  rw [hn₀, hA₀, hB₀, hU₀] at hZ
  rw [hA₀, hU₀] at hPe
  rw [hB₀, hU₀] at hPf
  have htot : 0 < mass G w (fun _ => True) := total_mass_pos G w hw
  unfold prob
  rw [hU₀, hPe, hPf, div_mul_div_comm, div_le_div_iff₀ htot (mul_pos htot htot), hZ]
  rw [hZ] at htot
  have h1 := mul_le_mul_of_nonneg_left hloc (mul_nonneg (hw e) (hw f))
  have h2 := mul_le_mul_of_nonneg_left h1 htot.le
  linarith [h2]

end Three.CorrelationAux
