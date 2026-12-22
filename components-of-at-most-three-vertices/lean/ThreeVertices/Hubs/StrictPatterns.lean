import ThreeVertices.Hubs.TwoHubs

/-! # The strict tables `S1`, `S2` and the patterns `D` of step 18 of `README.md` -/

open KGW KGW.PS Finset

namespace Three.HubAux

set_option maxRecDepth 20000
set_option maxHeartbeats 1000000

/-- Terminals 0 and 2 exchanged. -/
def sw2 (T : Tab) : Tab := ![T 0, T 1, T 9, T 8, T 10, T 5, T 6, T 7, T 3, T 2, T 4, T 13, T 12, T 11, T 14]

theorem sw2_eq (T : Tab) : permT (Equiv.swap 0 2) T = sw2 T := by
  funext k
  have e : ∀ k : Fin 15, patl id (rep k ∘ (Equiv.swap (0 : Fin 4) 2).symm) =
    (![0, 1, 9, 8, 10, 5, 6, 7, 3, 2, 4, 13, 12, 11, 14] : Fin 15 → Fin 15) k := by decide
  unfold permT
  rw [e]
  fin_cases k <;> rfl

theorem Ph_sw2 (T : Tab) : Ph (sw2 T) = Ph T := by
  have a1 : Zt (sw2 T) = Zt T := by simp only [Zt_eq, sw2, Matrix.cons_val]; ring
  have a2 : P01 (sw2 T) = P12 T := by simp only [P01, P12, sw2, Matrix.cons_val]; ring
  have a3 : P02 (sw2 T) = P02 T := by simp only [P02, sw2, Matrix.cons_val]
  have a4 : P03 (sw2 T) = P23 T := by simp only [P03, P23, sw2, Matrix.cons_val]; ring
  have a5 : P12 (sw2 T) = P01 T := by simp only [P01, P12, sw2, Matrix.cons_val]; ring
  have a6 : P13 (sw2 T) = P13 T := by simp only [P13, sw2, Matrix.cons_val]; ring
  have a7 : P23 (sw2 T) = P03 T := by simp only [P03, P23, sw2, Matrix.cons_val]; ring
  have b0 : H0 (sw2 T) = H2 T := by simp only [H0, H2, sw2, Matrix.cons_val]
  have b1 : H1 (sw2 T) = H1 T := by simp only [H1, sw2, Matrix.cons_val]
  have b2 : H2 (sw2 T) = H0 T := by simp only [H0, H2, sw2, Matrix.cons_val]
  have b3 : H3 (sw2 T) = H3 T := by simp only [H3, sw2, Matrix.cons_val]
  have c1 : L1 (sw2 T) = L3 T := by simp only [L1, L3, Wt, F1, F2, F3, sw2, Matrix.cons_val]; ring
  have c2 : L2 (sw2 T) = L2 T := by simp only [L2, Wt, F1, F2, F3, sw2, Matrix.cons_val]; ring
  have c3 : L3 (sw2 T) = L1 T := by simp only [L1, L3, Wt, F1, F2, F3, sw2, Matrix.cons_val]; ring
  unfold Ph
  rw [a1, a2, a3, a4, a5, a6, a7, b0, b1, b2, b3, c1, c2, c3]
  simp only [PhiP]; ring

theorem ad_one (x0 x1 x2 x3 x4 x5 : ℝ) : ad ![x0, x1, x2, x3, x4, x5] one =
    ![x0*x1*x2 + x0*x1*x4 + x0*x1*x5 + x0*x2*x3 + x0*x2*x5 + x0*x3*x4 + x0*x3*x5 + x0*x4*x5 + x1*x2*x3 + x1*x2*x4 + x1*x3*x4 + x1*x3*x5 + x1*x4*x5 + x2*x3*x4 + x2*x3*x5 + x2*x4*x5, x0*x1 + x0*x3 + x1*x3, x0*x2 + x0*x4 + x2*x4, x0*x5, x0, x1*x2 + x1*x5 + x2*x5, x1*x4, x1, x2*x3, x3*x4 + x3*x5 + x4*x5, x3, x2, x4, x5, 1] := by
  funext k; fin_cases k <;> simp [ad, edAll, ed0, ed1, ed2, ed3, ed4, ed5, one] <;> ring

theorem ad_024 (p q r : ℝ) (T : Tab) : ad ![p, 0, q, 0, r, 0] T = ed4 r (ed2 q (ed0 p T)) := by
  simp only [ad, edAll, Matrix.cons_val, ed1_zero, ed3_zero, ed5_zero]

/-- The star with the triangle on 0, 1, 3: terminal 2 is pendant at the inner vertex. -/
theorem star_id (a0 a1 a2 a3 p q r : ℝ) :
    sw2 (ad ![p, 0, q, 0, r, 0] (iso0 (ad ![a1, a2, a3, 0, 0, 0] one) + a0 • ad ![a1, a2, a3, 0, 0, 0] one)) =
      iso0 (ad ![a1, a0, a3, p, r, q] one) + a2 • ad ![a1, a0, a3, p, r, q] one := by
  rw [ad_024, ad_one, ad_one]
  tabext [sw2, iso0, ed0, ed2, ed4]

theorem sw2_ad (z : ℝ) (T : Tab) : sw2 (ad ![0, 0, z, 0, 0, 0] T) = ad ![0, 0, 0, 0, 0, z] (sw2 T) := by
  simp only [ad, edAll, Matrix.cons_val, ed0_zero, ed1_zero, ed2_zero, ed3_zero, ed4_zero, ed5_zero]
  tabext [sw2, ed2, ed5]

attribute [local irreducible] Ph iso0 sw2 ed0 ed1 ed2 ed3 ed4 ed5 edAll ad one PT TH

theorem S1_end (h_one : link_one_st) (h_iso : iso_scale_st) (h_pendant : pendant_st) : S1_st := by
  intro a v ha hv h0 h2 h4
  obtain ⟨hN, hG⟩ := one_of h_one h_pendant a fun i => (ha i).le
  refine ⟨hG.add_edges hv, ?_⟩
  have e := h_one a 0 0 0
  have z : (![0, 0, 0, 0, 0, 0] : Fin 6 → ℝ) = 0 := by funext k; fin_cases k <;> rfl
  rw [z, ad_zero] at e
  have hv' : ∀ i, 0 ≤ (![v 0, 0, v 2, 0, v 4, 0] : Fin 6 → ℝ) i := by intro i; fin_cases i <;> simp [hv]
  have hv'' : ∀ i, 0 ≤ (![0, v 1, 0, v 3, 0, v 5] : Fin 6 → ℝ) i := by intro i; fin_cases i <;> simp [hv]
  have ev : v = ![0, v 1, 0, v 3, 0, v 5] + ![v 0, 0, v 2, 0, v 4, 0] := by funext i; fin_cases i <;> simp
  rw [ev, ad_add]
  refine lt_of_lt_of_le ?_ (good_ph_mono (hG.add_edges hv') hv'')
  rw [← Ph_sw2, e, star_id]
  generalize hK : ad ![a 1, a 0, a 3, v 0, v 4, v 2] one = K
  have hp : 0 < Ph K := by
    rw [← hK]; apply good_one.ph_ad_pos
    intro i; fin_cases i <;> simp [ha, h0, h2, h4]
  have e2 : iso0 K + a 2 • K = (1 + a 2) • iso0 K + a 2 • (K - iso0 K) := by
    rw [add_smul, one_smul, smul_sub]; abel
  rw [e2, h_iso]
  have := ha 2
  positivity

theorem run_zero {U L : Type*} [DecidableEq L] (t : Fin 4 → U) (es : List (U × U × ℝ)) (h : ∀ e ∈ es, e.2.2 = 0) (l : U → L) :
    run t es l = fun k => if patl t l = k then 1 else 0 := by
  induction es generalizing l with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨x, y, c⟩ := e
    have hc : c = 0 := h (x, y, c) List.mem_cons_self
    funext k
    simp only [run]
    rw [ih (fun e he => h e (List.mem_cons_of_mem _ he)), hc]
    simp

theorem PT_zero : PT 0 0 = one := by
  unfold PT
  rw [run_zero]
  · funext k
    have e : patl ![0, 1, 2, 3] (id : Fin 7 → Fin 7) = 14 := by decide
    rw [e]; unfold one
    simp only [eq_comm]
  · intro e he
    simp only [PTedges, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> rw [h] <;> rfl

theorem S2_end (h_hubs : link_hubs_st) (h_hubs2 : hubs2_st) (h_perm : perm_st) (h_PTperm : PT_perm_st) : S2_st := by
  intro a b c v ha hb hc hv h2
  have key : Strict (ad ![0, 0, v 2, 0, 0, 0] (PT ![a, b, 0] ![0, 0, c])) := by
    have hp := h_perm (Equiv.swap 0 2) (ad ![0, 0, v 2, 0, 0, 0] (PT ![a, b, 0] ![0, 0, c]))
    rw [sw2_eq, sw2_ad, ← sw2_eq, ← h_PTperm.2] at hp
    have hh := h_hubs (fun i x => (![a, b, 0] : Fin 3 → Fin 4 → ℝ) i (Equiv.swap 0 2 x)) ![0, 0, c] (v 2) rfl rfl
    have z : (![![(![0, 0, c] : Fin 3 → ℝ) 1, (![0, 0, c] : Fin 3 → ℝ) 0, (![a, b, 0] : Fin 3 → Fin 4 → ℝ) 2 (Equiv.swap 0 2 2),
        (![a, b, 0] : Fin 3 → Fin 4 → ℝ) 2 (Equiv.swap 0 2 3)], 0, 0] : Fin 3 → Fin 4 → ℝ) = 0 := by
      funext i x; fin_cases i
      · fin_cases x <;> rfl
      · rfl
      · rfl
    rw [hh] at hp
    rw [z, PT_zero] at hp
    have hs := h_hubs2 (ad ![(![0, 0, c] : Fin 3 → ℝ) 2, (![a, b, 0] : Fin 3 → Fin 4 → ℝ) 0 (Equiv.swap 0 2 2),
      (![a, b, 0] : Fin 3 → Fin 4 → ℝ) 0 (Equiv.swap 0 2 3), (![a, b, 0] : Fin 3 → Fin 4 → ℝ) 1 (Equiv.swap 0 2 2),
      (![a, b, 0] : Fin 3 → Fin 4 → ℝ) 1 (Equiv.swap 0 2 3), v 2] one)
      ![(![a, b, 0] : Fin 3 → Fin 4 → ℝ) 0 (Equiv.swap 0 2 0), (![a, b, 0] : Fin 3 → Fin 4 → ℝ) 1 (Equiv.swap 0 2 0)]
      ![(![a, b, 0] : Fin 3 → Fin 4 → ℝ) 0 (Equiv.swap 0 2 1), (![a, b, 0] : Fin 3 → Fin 4 → ℝ) 1 (Equiv.swap 0 2 1)]
    have hw : ∀ i, 0 < (![(![0, 0, c] : Fin 3 → ℝ) 2, (![a, b, 0] : Fin 3 → Fin 4 → ℝ) 0 (Equiv.swap 0 2 2),
      (![a, b, 0] : Fin 3 → Fin 4 → ℝ) 0 (Equiv.swap 0 2 3), (![a, b, 0] : Fin 3 → Fin 4 → ℝ) 1 (Equiv.swap 0 2 2),
      (![a, b, 0] : Fin 3 → Fin 4 → ℝ) 1 (Equiv.swap 0 2 3), v 2] : Fin 6 → ℝ) i := by
      intro i; fin_cases i
      · exact hc
      · exact ha _
      · exact ha _
      · exact hb _
      · exact hb _
      · exact h2
    have hs2 := hs (adm_of_pos Nn_one hw) ⟨good_one.add_edges fun i => (hw i).le, good_one.ph_ad_pos hw⟩
      (by intro i; fin_cases i; exacts [ha _, hb _]) (by intro i; fin_cases i; exacts [ha _, hb _])
    exact ⟨hp.2.1 hs2.1, by rw [← hp.1]; exact hs2.2⟩
  have hv'' : ∀ i, 0 ≤ (![v 0, v 1, 0, v 3, v 4, v 5] : Fin 6 → ℝ) i := by intro i; fin_cases i <;> simp [hv]
  have ev : v = ![v 0, v 1, 0, v 3, v 4, v 5] + ![0, 0, v 2, 0, 0, 0] := by funext i; fin_cases i <;> simp
  rw [ev, ad_add]
  exact strict_add key hv''

theorem D_end (h_hubs : link_hubs_st) (h_hubs2 : hubs2_st) (h_S1 : S1_st) (h_adm : PT_adm_st) : D_st := by
  intro s r hn hr h0 h1 hs
  have e := h_hubs s r 0 h0 h1
  have z : (![0, 0, 0, 0, 0, 0] : Fin 6 → ℝ) = 0 := by funext k; fin_cases k <;> rfl
  rw [z, ad_zero] at e
  rw [e]
  have ha : ∀ i, 0 < (![r 1, r 0, s 2 2, s 2 3] : Fin 4 → ℝ) i := by
    intro i; fin_cases i
    · exact hr 1
    · exact hr 0
    · exact hs 2 2 (by decide) (by decide)
    · exact hs 2 3 (by decide) (by decide)
  have hv : ∀ i, 0 ≤ (![r 2, s 0 2, s 0 3, s 1 2, s 1 3, 0] : Fin 6 → ℝ) i := by
    intro i; fin_cases i
    exacts [(hr 2).le, hn.1 _ _, hn.1 _ _, hn.1 _ _, hn.1 _ _, le_refl _]
  have hS := h_S1 ![r 1, r 0, s 2 2, s 2 3] ![r 2, s 0 2, s 0 3, s 1 2, s 1 3, 0] ha hv (hr 2)
    (hs 0 3 (by decide) (by decide)) (hs 1 3 (by decide) (by decide))
  have hA : Admissible (PT ![![r 1, r 0, s 2 2, s 2 3], 0, 0] 0) := by
    refine h_adm _ _ ⟨fun i a => ?_, fun _ => le_refl _⟩ ⟨0, fun a => ⟨0, ha a, ha 0⟩⟩
    fin_cases i
    · exact (ha a).le
    · exact le_refl _
    · exact le_refl _
  exact h_hubs2 _ _ _ (adm_add hA hv) hS
    (by intro i; fin_cases i; exacts [hs 0 0 (by decide) (by decide), hs 1 0 (by decide) (by decide)])
    (by intro i; fin_cases i; exacts [hs 0 1 (by decide) (by decide), hs 1 1 (by decide) (by decide)])

end Three.HubAux
