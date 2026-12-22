import ThreeVertices.Path.RegularTables

/-! # Regular tables at the pivot 0: closed where `Ph > 0`, stable under the edge 12, and good tables are regular -/

open KGW KGW.PS Finset Matrix Filter Topology

namespace Three.PathAux

set_option maxRecDepth 20000

section
attribute [local irreducible] dat Dat.gU Dat.gS Dat.gr cof

theorem Rg_open {T : Tab} (h : Rg (dat T)) : ∀ᶠ S in 𝓝 T, Rg (dat S) := by
  have hd : (dat T).B.det ≠ 0 := h.1.det_pos.ne'
  have c1 : ContinuousAt (fun S => cof ((dat S).gU 1) 2 2) T :=
    ContinuousAt.comp (g := fun M : M3 => cof M 2 2) c22_cont.continuousAt (gU_cont hd)
  have c2 : ContinuousAt (fun S => ((dat S).gr * (dat S).gS 1 * (dat S).gr.transpose) 2 2) T :=
    ContinuousAt.comp (g := fun M : M3 => M 2 2) (elt_cont 2 2).continuousAt (gM_cont hd)
  have e3 : ∀ᶠ S in 𝓝 T, 0 < cof ((dat S).gU 1) 2 2 - ((dat S).gr * (dat S).gS 1 * (dat S).gr.transpose) 2 2 :=
    pos_ev (f := fun S => cof ((dat S).gU 1) 2 2 - ((dat S).gr * (dat S).gS 1 * (dat S).gr.transpose) 2 2)
      (c1.sub c2) (sub_pos.2 h.2.2)
  have i1 : ∀ᶠ S in 𝓝 T, (dat S).B.PosDef :=
    pd_open (f := fun S => (dat S).B) dat_cont.2.1.continuousAt (fun S => datB_sym S) h.1
  have i2 : ∀ᶠ S in 𝓝 T, ((dat S).gU 1).PosDef :=
    pd_open (f := fun S => (dat S).gU 1) (gU_cont hd) (fun S => gU_sym (datA_sym S) (datB_sym S) 1) h.2.1
  exact (i1.and (i2.and e3)).mono fun S hS => ⟨hS.1, hS.2.1, sub_pos.1 hS.2.2⟩

end

/-! ## Limits -/

theorem gS_det (d : Dat) (j : V3) : (d.gS j).det = d.gka j ^ 2 := cof_dt _

theorem psd_lim {ι : Type*} {l : Filter ι} [l.NeBot] {f : ι → M3} {M : M3} (hf : Tendsto f l (𝓝 M))
    (hs : ∀ i j, M i j = M j i) (h : ∀ᶠ i in l, (f i).PosSemidef) : M.PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · ext i j; simp [Matrix.conjTranspose_apply, hs i j]
  · have hc : Continuous fun N : M3 => star x ⬝ᵥ (N *ᵥ x) := by fun_prop
    exact ge_of_tendsto ((hc.tendsto M).comp hf) (h.mono fun i hi => hi.dotProduct_mulVec_nonneg x)

section
attribute [local irreducible] Ph dat Dat.gU Dat.gS Dat.gr Dat.gh Dat.gka cof Dat.gPsi PsiF ad

theorem Rg.ph_le (h_nf : nf_st) {S : Tab} (h1 : S 14 = 1) (h : Rg (dat S)) :
    Ph S ≤ 4 * (dat S).B.det * ((dat S).A 0 0 * (dat S).A 1 1 * (dat S).A 2 2) ∧
    Ph S ≤ 4 * (dat S).B.det * ((dat S).gU 1).det := by
  have hd := h.1.det_pos
  have h4 : 0 ≤ 4 * (dat S).B.det := by linarith
  have a := h.psi_le'
  have b := h.psi_le
  rw [h_nf S h1 hd.ne']
  exact ⟨mul_le_mul_of_nonneg_left a h4, mul_le_mul_of_nonneg_left b h4⟩

theorem lim_B (h_nf : nf_st) {ι : Type*} {l : Filter ι} [l.NeBot] {f : ι → Tab} {T : Tab} (hf : Tendsto f l (𝓝 T))
    (h : ∀ᶠ i in l, f i 14 = 1 ∧ Rg (dat (f i))) (hP : 0 < Ph T) : (dat T).B.PosDef := by
  have cP : Tendsto (fun i => Ph (f i)) l (𝓝 (Ph T)) := (continuous_Ph.tendsto T).comp hf
  have cB : Tendsto (fun i => (dat (f i)).B) l (𝓝 (dat T).B) := (dat_cont.2.1.tendsto T).comp hf
  have cdB : Tendsto (fun i => (dat (f i)).B.det) l (𝓝 (dat T).B.det) := (dat_cont.2.1.matrix_det.tendsto T).comp hf
  have cAi : ∀ k : Fin 3, Tendsto (fun i => (dat (f i)).A k k) l (𝓝 ((dat T).A k k)) := fun k =>
    ((dat_cont.1.matrix_elem k k).tendsto T).comp hf
  have hBs : (dat T).B.PosSemidef := psd_lim cB (datB_sym T) (h.mono fun i hi => hi.2.1.posSemidef)
  have e1 : Ph T ≤ 4 * (dat T).B.det * ((dat T).A 0 0 * (dat T).A 1 1 * (dat T).A 2 2) :=
    le_of_tendsto_of_tendsto cP ((cdB.const_mul 4).mul (((cAi 0).mul (cAi 1)).mul (cAi 2)))
      (h.mono fun i hi => (hi.2.ph_le h_nf hi.1).1)
  refine (hBs.posDef_iff_det_ne_zero).2 fun e => ?_
  rw [e, mul_zero, zero_mul] at e1
  exact absurd e1 (not_le.2 hP)

theorem lim_U (h_nf : nf_st) {ι : Type*} {l : Filter ι} [l.NeBot] {f : ι → Tab} {T : Tab} (hf : Tendsto f l (𝓝 T))
    (h : ∀ᶠ i in l, f i 14 = 1 ∧ Rg (dat (f i))) (hP : 0 < Ph T) (hB : (dat T).B.PosDef) :
    ((dat T).gU 1).PosDef ∧ ((dat T).gr * (dat T).gS 1 * (dat T).gr.transpose) 2 2 ≤ cof ((dat T).gU 1) 2 2 := by
  have hdB : (dat T).B.det ≠ 0 := hB.det_pos.ne'
  have cP : Tendsto (fun i => Ph (f i)) l (𝓝 (Ph T)) := (continuous_Ph.tendsto T).comp hf
  have cdB : Tendsto (fun i => (dat (f i)).B.det) l (𝓝 (dat T).B.det) := (dat_cont.2.1.matrix_det.tendsto T).comp hf
  have cU : Tendsto (fun i => (dat (f i)).gU 1) l (𝓝 ((dat T).gU 1)) := (gU_cont hdB).tendsto.comp hf
  have cM : Tendsto (fun i => (dat (f i)).gr * (dat (f i)).gS 1 * (dat (f i)).gr.transpose) l
      (𝓝 ((dat T).gr * (dat T).gS 1 * (dat T).gr.transpose)) := (gM_cont hdB).tendsto.comp hf
  have cdU : Tendsto (fun i => ((dat (f i)).gU 1).det) l (𝓝 ((dat T).gU 1).det) := (det_cont.tendsto _).comp cU
  have cc : Tendsto (fun i => cof ((dat (f i)).gU 1) 2 2) l (𝓝 (cof ((dat T).gU 1) 2 2)) := (c22_cont.tendsto _).comp cU
  have cm : Tendsto (fun i => ((dat (f i)).gr * (dat (f i)).gS 1 * (dat (f i)).gr.transpose) 2 2) l
      (𝓝 (((dat T).gr * (dat T).gS 1 * (dat T).gr.transpose) 2 2)) := ((elt_cont 2 2).tendsto _).comp cM
  have hUs : ((dat T).gU 1).PosSemidef := psd_lim cU (gU_sym (datA_sym T) (datB_sym T) 1) (h.mono fun i hi => hi.2.2.1.posSemidef)
  have e2 : Ph T ≤ 4 * (dat T).B.det * ((dat T).gU 1).det :=
    le_of_tendsto_of_tendsto cP ((cdB.const_mul 4).mul cdU) (h.mono fun i hi => (hi.2.ph_le h_nf hi.1).2)
  refine ⟨(hUs.posDef_iff_det_ne_zero).2 fun e => ?_, le_of_tendsto_of_tendsto cm cc (h.mono fun i hi => hi.2.2.2.le)⟩
  rw [e, mul_zero] at e2
  exact absurd e2 (not_le.2 hP)

theorem Rg_lim (h_nf : nf_st) {ι : Type*} {l : Filter ι} [l.NeBot] {f : ι → Tab} {T : Tab} (hf : Tendsto f l (𝓝 T))
    (h : ∀ᶠ i in l, f i 14 = 1 ∧ Rg (dat (f i))) (h1 : T 14 = 1) (hP : 0 < Ph T) : Rg (dat T) := by
  have hB := lim_B h_nf hf h hP
  obtain ⟨hU, e3⟩ := lim_U h_nf hf h hP hB
  refine ⟨hB, hU, ?_⟩
  have hd := hB.det_pos
  have hs : ((dat T).gS 1).det = (dat T).gka 1 ^ 2 := gS_det _ _
  obtain ⟨k1, k2⟩ := psi_key (h := (dat T).gh 1) hU (gS_pd hB 1) hs e3
  rw [h_nf T h1 hd.ne', gPsi_def] at hP
  have h4 : 0 ≤ 4 * (dat T).B.det := by linarith
  have hΨ := pos_of_mul_pos_right hP h4
  have := pos_of_mul_pos_right (lt_of_lt_of_le (mul_pos k1 hΨ) k2) hU.det_pos.le
  exact sub_pos.1 this

theorem Rg_edge (h_nf : nf_st) {T : Tab} (h1 : T 14 = 1) (hP : 0 < Ph T) (h : Rg (dat T)) {s : ℝ} (hs : 0 ≤ s) :
    0 < Ph (ad ![0, 0, 0, s, 0, 0] T) := by
  have hd := h.1.det_pos
  have e : dat (ad ![0, 0, 0, s, 0, 0] T) = shA (shB (dat T) 0) ![0, 0, s] := by
    rw [dat_ad _ _ h1]
    congr 2
    · funext i; fin_cases i <;> rfl
  have e0 : shB (dat T) 0 = dat T := by
    unfold shB; rw [show (Matrix.diagonal (0 : V3)) = (0 : M3) from Matrix.diagonal_zero, add_zero]
  rw [e0] at e
  rw [h_nf _ (by rw [ad_14, h1]) (by rw [e, B_shA]; exact hd.ne'), e, B_shA, gPsi_shA, psi_shift, ← gPsi_def]
  rw [h_nf _ h1 hd.ne'] at hP
  have h3 := h.2.2
  have h4 : 0 ≤ s * (cof ((dat T).gU 1) 2 2 - ((dat T).gr * (dat T).gS 1 * (dat T).gr.transpose) 2 2) :=
    mul_nonneg hs (by linarith)
  have h5 := mul_nonneg (by positivity : 0 ≤ 4 * (dat T).B.det) h4
  rw [mul_add]; linarith

/-! ## Good tables with `Ph > 0` are regular -/

theorem B_good (h_nf : nf_st) {T : Tab} (h1 : T 14 = 1) (hG : Good T) {v : V3} (hv : ∀ i, 0 < v i) :
    ((dat T).B + Matrix.diagonal v).PosDef := by
  refine pd_of_shifts (datB_sym T) (fun x hx => ?_) hv
  by_contra hneg
  rw [not_le] at hneg
  have hB : (shB (dat T) x).B.det < 0 := hneg
  obtain ⟨z, hz, h0⟩ := ((psi_ev ((shB (dat T) x).gU 1) ((shB (dat T) x).gS 1) (shB (dat T) x).gr ((shB (dat T) x).gh 1)
    ((shB (dat T) x).gka 1)).and (eventually_ge_atTop (0:ℝ))).exists
  have e : dat (ad ![x 0, x 1, x 2, z, z, z] T) = shA (shB (dat T) x) ![z, z, z] := by
    rw [dat_ad _ _ h1]
    congr 2
    · funext i; fin_cases i <;> rfl
  have ez : (Matrix.diagonal ![z, z, z] : M3) = z • 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal]
  have hp : 0 ≤ Ph (ad ![x 0, x 1, x 2, z, z, z] T) := by
    refine ((good_iff T).1 hG).2 _ fun i => ?_
    fin_cases i
    · exact hx 0
    · exact hx 1
    · exact hx 2
    · exact h0
    · exact h0
    · exact h0
  rw [h_nf _ (by rw [ad_14, h1]) (by rw [e, B_shA]; exact hB.ne), e, B_shA, gPsi_shA, ez] at hp
  have := mul_neg_of_neg_of_pos (by linarith : 4 * (shB (dat T) x).B.det < 0) hz
  linarith

theorem dat_sum (T : Tab) : (1 : V3) ⬝ᵥ ((dat T).B *ᵥ 1) = T 4 + T 7 + T 11 := by
  unfold dat; generalize red T = R
  simp [dotProduct, mulVec, Fin.sum_univ_three]; ring

theorem sum_nn1 (h_nf : nf_st) {T : Tab} (h1 : T 14 = 1) (hG : Good T) : 0 ≤ T 4 + T 7 + T 11 := by
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  have h := (B_good h_nf h1 hG (v := fun _ => ε / 3) fun _ => by positivity).dotProduct_mulVec_pos (x := (1 : V3))
    (by intro e; have := congrFun e 0; simp at this)
  rw [star_trivial, Matrix.add_mulVec, dotProduct_add, dat_sum] at h
  have : (1 : V3) ⬝ᵥ ((Matrix.diagonal fun _ => ε / 3 : M3) *ᵥ 1) = ε := by
    simp [dotProduct, mulVec, Matrix.diagonal]; ring
  rw [this] at h; exact h

/-! ## Paths -/

/-- A property that is open and closed among the tables with entry 14 equal to 1 and `Ph > 0` is constant on paths. -/
theorem path_inv {C : Tab → Prop} (ho : ∀ T : Tab, C T → ∀ᶠ S in 𝓝 T, C S)
    (hc : ∀ (l : Filter (Set.Icc (0:ℝ) 1)) [l.NeBot] (f : Set.Icc (0:ℝ) 1 → Tab) (T : Tab), Tendsto f l (𝓝 T) →
      (∀ᶠ i in l, f i 14 = 1 ∧ C (f i)) → T 14 = 1 → 0 < Ph T → C T)
    {γ : ℝ → Tab} (hγ : ContinuousOn γ (Set.Icc 0 1)) (h1 : ∀ s ∈ Set.Icc (0:ℝ) 1, γ s 14 = 1)
    (hP : ∀ s ∈ Set.Icc (0:ℝ) 1, 0 < Ph (γ s)) {a b : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1) (hb : b ∈ Set.Icc (0:ℝ) 1)
    (h : C (γ a)) : C (γ b) := by
  let g : Set.Icc (0:ℝ) 1 → Tab := fun s => γ s
  have hg : Continuous g := continuousOn_iff_continuous_domRestrict.1 hγ
  have hcl : IsClopen {s | C (g s)} := by
    constructor
    · rw [isClosed_iff_clusterPt]
      intro s hs
      have : (𝓝 s ⊓ 𝓟 {s | C (g s)}).NeBot := hs
      refine hc (𝓝 s ⊓ 𝓟 {s | C (g s)}) g (g s) ((hg.tendsto s).mono_left inf_le_left) ?_ (h1 s s.2) (hP s s.2)
      have hm : ∀ᶠ i in 𝓝 s ⊓ 𝓟 {s | C (g s)}, C (g i) := mem_inf_of_right (mem_principal_self _)
      exact hm.mono fun i hi => ⟨h1 i i.2, hi⟩
    · rw [isOpen_iff_mem_nhds]
      intro s hs
      exact (hg.tendsto s).eventually (ho _ hs)
  have hu := hcl.eq_univ ⟨⟨a, ha⟩, h⟩
  have : (⟨b, hb⟩ : Set.Icc (0:ℝ) 1) ∈ {s | C (g s)} := by rw [hu]; trivial
  exact this

theorem Rg_path (h_nf : nf_st) {γ : ℝ → Tab} (hγ : ContinuousOn γ (Set.Icc 0 1)) (h1 : ∀ s ∈ Set.Icc (0:ℝ) 1, γ s 14 = 1)
    (hP : ∀ s ∈ Set.Icc (0:ℝ) 1, 0 < Ph (γ s)) {a b : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1) (hb : b ∈ Set.Icc (0:ℝ) 1)
    (h : Rg (dat (γ a))) : Rg (dat (γ b)) :=
  path_inv (C := fun T => Rg (dat T)) (fun _ => Rg_open) (fun l _ f T hf hi ht hp => Rg_lim h_nf hf hi ht hp) hγ h1 hP ha hb h

theorem ad_path_cont (u v : Fin 6 → ℝ) (T : Tab) : Continuous fun s : ℝ => ad (fun i => u i + s * v i) T := by
  have h : ∀ i, Continuous fun s : ℝ => u i + s * v i := fun i => by fun_prop
  simp only [ad]
  exact continuous_edAll_w (h 0) (h 1) (h 2) (h 3) (h 4) (h 5) continuous_const

theorem good_Rg (h_nf : nf_st) {T : Tab} (h1 : T 14 = 1) (hG : Good T) (hP : 0 < Ph T) : Rg (dat T) := by
  have key : Rg (dat (ad (fun _ => 1) T)) := by
    set d := shB (dat T) ![1, 1, 1] with hd
    have hB : d.B.PosDef := B_good h_nf h1 hG (v := ![1, 1, 1]) (by intro i; fin_cases i <;> norm_num)
    have hs := gU_sym (d := d) (datA_sym T) (sym_of_pd hB.posSemidef) 1
    obtain ⟨z, hz, h0⟩ := ((pd_ev (d.gU 1) hs ((d.gr * d.gS 1 * d.gr.transpose) 2 2)).and (eventually_ge_atTop (1:ℝ))).exists
    have ez : (Matrix.diagonal ![z, z, z] : M3) = z • 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal]
    let u : Fin 6 → ℝ := fun _ => 1
    let v : Fin 6 → ℝ := ![0, 0, 0, z - 1, z - 1, z - 1]
    have hv : ∀ i, 0 ≤ v i := by intro i; fin_cases i <;> simp [v, h0]
    have e : dat (ad (fun i => u i + 1 * v i) T) = shA d ![z, z, z] := by
      rw [dat_ad _ _ h1, hd]
      congr 1
      · congr 1; funext i; fin_cases i <;> simp [u, v]
      · funext i; fin_cases i <;> simp [u, v]
    have := Rg_path h_nf (γ := fun s => ad (fun i => u i + s * v i) T) (ad_path_cont u v T).continuousOn
      (fun s _ => by rw [ad_14, h1])
      (fun s hs => hG.ph_ad_pos fun i => add_pos_of_pos_of_nonneg one_pos (mul_nonneg hs.1 (hv i)))
      (a := 1) (b := 0) (by simp) (by simp) (by
        show Rg (dat (ad (fun i => u i + 1 * v i) T))
        rw [e]
        refine ⟨hB, ?_, ?_⟩
        · rw [gU_shA, ez]; exact hz.1
        · rw [gU_shA, ez, gS_shA, gr_shA]; exact hz.2)
    simpa [u] using this
  have := Rg_path h_nf (γ := fun s => ad (fun i => (0 : Fin 6 → ℝ) i + s * (fun _ => (1:ℝ)) i) T) (ad_path_cont _ _ T).continuousOn
      (fun s _ => by rw [ad_14, h1])
      (fun s hs => by
        rcases hs.1.eq_or_lt with h | h
        · subst h
          have : (fun i => (0 : Fin 6 → ℝ) i + 0 * (fun _ => (1:ℝ)) i) = 0 := by funext i; simp
          rw [this, ad_zero]; exact hP
        · exact hG.ph_ad_pos fun i => by simpa using h)
      (a := 1) (b := 0) (by simp) (by simp) (by simpa using key)
  have e0 : (fun i => (0 : Fin 6 → ℝ) i + 0 * (fun _ => (1:ℝ)) i) = 0 := by funext i; simp
  simp only [e0, ad_zero] at this
  exact this

end

end Three.PathAux
