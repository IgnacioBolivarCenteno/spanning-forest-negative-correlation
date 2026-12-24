import Stars.Statements
import ThreeVertices.Correlation.NegativeCorrelation

/-!
# Negative correlation from a nonnegative gap
-/

open KGW KGW.PS ForestCorrelations Finset Matrix
open scoped Classical

namespace Stars
open Three Three.CorrelationAux
universe u v

set_option maxRecDepth 20000

theorem gap_eq (T : Tab) : QE 0 T = P01 T * P23 T - Zt T * L1 T := by
  simp only [QE, det4, Pi.zero_apply, Zt_eq, P01, P23, L1, Wt, F1, F2, F3]; ring

theorem nc_pf : nc_st.{u, v} := by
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
  set T := tabOn G w L t
  have hell : Zt T * L1 T ≤ P01 T * P23 T := by
    have h : QE 0 T = P01 T * P23 T - Zt T * L1 T := gap_eq T
    linarith [h ▸ hg]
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

end Stars
