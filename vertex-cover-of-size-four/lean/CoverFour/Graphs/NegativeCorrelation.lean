import CoverFour.Graphs.SecondOrder

/-!
# Negative correlation from the inequality with masses (Proposition 2.2)

The inequality is used to second order in the masses at the two ends of `f`.
-/

open ForestCorrelations Finset KGW KGW.PS
open scoped Classical

namespace CoverFour
universe u v

open Three.CorrelationAux Three in
theorem nc_of_mass_ineq_pf : nc_of_mass_ineq_st.{u, v} := by
  intro V E _ _ G w hw e f hnd hF
  have hef : e ≠ f := by
    rintro rfl; simp at hnd
  set t : Fin 4 → V := ![G.src e, G.dst e, G.src f, G.dst f] with ht
  obtain ⟨hab, hac, had, hbc, hbd, hcd⟩ :
      G.src e ≠ G.dst e ∧ G.src e ≠ G.src f ∧ G.src e ≠ G.dst f ∧ G.dst e ≠ G.src f ∧
        G.dst e ≠ G.dst f ∧ G.src f ≠ G.dst f := by
    simpa [and_assoc] using hnd
  have htinj : Function.Injective t := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      simp_all [t, Ne.symm hab, Ne.symm hac, Ne.symm had, Ne.symm hbc, Ne.symm hbd, Ne.symm hcd]
  set ν := del w e f with hν
  have hν0 : ∀ g, 0 ≤ ν g := by
    intro g
    rw [hν, del, Function.update_apply, Function.update_apply]
    split_ifs
    · exact le_rfl
    · exact le_rfl
    · exact hw g
  set T := tabOn G ν univ t with hT
  have hN : Nn T := tabOn_nn G ν hν0 univ t htinj
  have hPG : ∀ α β, PG G ν (G.src e) (G.dst e) (TwoMasses.two (G.src f) (G.dst f) α β) = TwoMasses.fr T α β :=
    fun α β => TwoMasses.PG_fr G ν t hcd α β
  have hP0 : PG G ν (G.src e) (G.dst e) 0 = TwoMasses.c0 T := by
    rw [← TwoMasses.two_zero (G.src f) (G.dst f), hPG]
    funext k; simp [TwoMasses.fr]
  have hloc : Zt T * (T 14 + T 7 + T 11 + T 10 + T 12) ≤ (Zt T - P01 T) * (Zt T - P23 T) := by
    refine TwoMasses.table_nc hN fun α β => ?_
    have := hF (TwoMasses.two (G.src f) (G.dst f) α β) (by simp [TwoMasses.two, hac, had]) (by simp [TwoMasses.two, hbc, hbd])
    rwa [hPG, hP0] at this
  have hνL : ∀ A : Finset E → Prop, mass G ν A = massOn G ν univ A := fun A => (massOn_univ G ν A).symm
  obtain ⟨hn₀, hA₀, hB₀, hU₀⟩ := disjoint_sector_masses G w hw hef
  change mass G w (fun F => e ∉ F ∧ f ∉ F) = mass G ν (fun _ => True) at hn₀
  change mass G w (fun F => e ∈ F ∧ f ∉ F) = w e * mass G ν (fun F => ¬ Conn G F (t 0) (t 1)) at hA₀
  change mass G w (fun F => e ∉ F ∧ f ∈ F) = w f * mass G ν (fun F => ¬ Conn G F (t 2) (t 3)) at hB₀
  change mass G w (fun F => e ∈ F ∧ f ∈ F) = w e * (w f * mass G ν (fun F =>
        ¬ Conn G F (t 2) (t 3) ∧ ¬ Conn G (insert f F) (t 0) (t 1))) at hU₀
  have hUc : massOn G ν univ (fun F => ¬ Conn G F (t 2) (t 3) ∧ ¬ Conn G (insert f F) (t 0) (t 1)) =
      massOn G ν univ (fun F => ¬ Conn G F (t 2) (t 3) ∧ ¬ (Conn G F (t 0) (t 1) ∨ (Conn G F (t 0) (t 2) ∧
      Conn G F (t 1) (t 3)) ∨ (Conn G F (t 0) (t 3) ∧ Conn G F (t 1) (t 2)))) :=
    massOn_congr' G ν univ fun F _ => by rw [conn_insert_ends_iff]; exact Iff.rfl
  rw [hνL, mass_true G ν univ t] at hn₀
  rw [hνL, mass_sep01] at hA₀
  rw [hνL, mass_sep23] at hB₀
  rw [hνL, hUc, mass_sepU] at hU₀
  obtain ⟨hZ, hPe, hPf⟩ := two_label_sector_masses G w e f
  rw [hn₀, hA₀, hB₀, hU₀] at hZ
  rw [hA₀, hU₀] at hPe
  rw [hB₀, hU₀] at hPf
  have htot : 0 < mass G w (fun _ => True) := total_mass_pos G w hw
  unfold NC prob
  rw [hU₀, hPe, hPf, div_mul_div_comm, div_le_div_iff₀ htot (mul_pos htot htot), hZ]
  rw [hZ] at htot
  have h1 := mul_le_mul_of_nonneg_left hloc (mul_nonneg (hw e) (hw f))
  have h2 := mul_le_mul_of_nonneg_left h1 htot.le
  linarith [h2]

end CoverFour
