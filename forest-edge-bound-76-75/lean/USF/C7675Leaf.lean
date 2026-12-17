import Mathlib
import USF.C7675Poly
import USF.C7675Aff_a
import USF.C7675Aff_b
import USF.C7675Aff_i
import USF.C7675Aff_j
import USF.C7675Aff_e
import USF.C7675Aff_th

/-! Soundness of the box test and of the tree checker. -/

namespace USF.C7675

lemma chkLeaf_sound (ul uh al ah bl bh m Z v lam : ℚ)
    (hc : chkLeaf ul uh al ah bl bh m Z v lam = true) (u a b : ℝ)
    (hu1 : (ul : ℝ) ≤ u) (hu2 : u ≤ uh) (ha1 : (al : ℝ) ≤ a) (ha2 : a ≤ ah)
    (hb1 : (bl : ℝ) ≤ b) (hb2 : b ≤ bh) : Good u a b := by
  simp only [chkLeaf, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨hm0, hm1⟩, hZ0⟩, hZ1⟩, hv0⟩, hv1⟩, hl0⟩, hcor⟩ := hc
  have hR : (((76/75 : ℚ)) : ℝ) = 76/75 := by norm_num
  have corner : ∀ a' ∈ [al, ah].map RC, ∀ b' ∈ [bl, bh].map RC, ∀ i ∈ zo.map RC,
      ∀ j ∈ zo.map RC, ∀ e ∈ zo.map RC, ∀ th ∈ zo.map RC,
      0 ≤ coreR m Z v lam (76/75) u a' b' i j e th := by
    intro a' ha' b' hb' i hi j hj e he th hth
    obtain ⟨qa, hqa, rfl⟩ := List.mem_map.mp ha'
    obtain ⟨qb, hqb, rfl⟩ := List.mem_map.mp hb'
    obtain ⟨qi, hqi, rfl⟩ := List.mem_map.mp hi
    obtain ⟨qj, hqj, rfl⟩ := List.mem_map.mp hj
    obtain ⟨qe, hqe, rfl⟩ := List.mem_map.mp he
    obtain ⟨qt, hqt, rfl⟩ := List.mem_map.mp hth
    have := chkPoly_sound _ _ _ (hcor qa hqa qb hqb qi hqi qj hqj qe hqe qt hqt) u hu1 hu2
    rw [peval_coreL, hR] at this
    exact this
  have z0 : RC 0 ∈ zo.map RC := List.mem_map_of_mem (by simp [zo])
  have z1 : RC 1 ∈ zo.map RC := List.mem_map_of_mem (by simp [zo])
  have c0 : (RC 0 : ℝ) = 0 := by simp [RC]
  have c1 : (RC 1 : ℝ) = 1 := by simp [RC]
  refine ⟨m, Z, v, lam, by exact_mod_cast hm0,
    by rw [show (7/20 : ℝ) = ((7/20 : ℚ) : ℝ) by norm_num]; exact_mod_cast hm1, by exact_mod_cast hZ0, ?_,
    by exact_mod_cast hv0, by exact_mod_cast hv1, by exact_mod_cast hl0, ?_⟩
  · have : (Z : ℝ) * (uh - 1) ≤ 1/2 := by
      rw [show (1/2 : ℝ) = ((1/2 : ℚ) : ℝ) by norm_num]; exact_mod_cast hZ1
    have hZ : (0 : ℝ) ≤ Z := by exact_mod_cast hZ0
    nlinarith
  intro i j e th hi0 hi1 hj0 hj1 he0 he1 hth0 hth1
  have s5 : ∀ a' ∈ [al, ah].map RC, ∀ b' ∈ [bl, bh].map RC, ∀ i ∈ zo.map RC,
      ∀ j ∈ zo.map RC, ∀ e ∈ zo.map RC, 0 ≤ coreR m Z v lam (76/75) u a' b' i j e th :=
    fun a' ha b' hb i hi j hj e he =>
      affine_nonneg (fun x => coreR m Z v lam (76/75) u a' b' i j e x)
        (fun x => aff_th _ _ _ _ _ _ _ _ _ _ _ x) (RC 0) (RC 1) th (by rw [c0]; exact hth0)
        (by rw [c1]; exact hth1) (corner _ ha _ hb _ hi _ hj _ he _ z0)
        (corner _ ha _ hb _ hi _ hj _ he _ z1)
  have s4 : ∀ a' ∈ [al, ah].map RC, ∀ b' ∈ [bl, bh].map RC, ∀ i ∈ zo.map RC,
      ∀ j ∈ zo.map RC, 0 ≤ coreR m Z v lam (76/75) u a' b' i j e th :=
    fun a' ha b' hb i hi j hj =>
      affine_nonneg (fun x => coreR m Z v lam (76/75) u a' b' i j x th)
        (fun x => aff_e _ _ _ _ _ _ _ _ _ _ x _) (RC 0) (RC 1) e (by rw [c0]; exact he0)
        (by rw [c1]; exact he1) (s5 _ ha _ hb _ hi _ hj _ z0) (s5 _ ha _ hb _ hi _ hj _ z1)
  have s3 : ∀ a' ∈ [al, ah].map RC, ∀ b' ∈ [bl, bh].map RC, ∀ i ∈ zo.map RC,
      0 ≤ coreR m Z v lam (76/75) u a' b' i j e th :=
    fun a' ha b' hb i hi =>
      affine_nonneg (fun x => coreR m Z v lam (76/75) u a' b' i x e th)
        (fun x => aff_j _ _ _ _ _ _ _ _ _ x _ _) (RC 0) (RC 1) j (by rw [c0]; exact hj0)
        (by rw [c1]; exact hj1) (s4 _ ha _ hb _ hi _ z0) (s4 _ ha _ hb _ hi _ z1)
  have s2 : ∀ a' ∈ [al, ah].map RC, ∀ b' ∈ [bl, bh].map RC,
      0 ≤ coreR m Z v lam (76/75) u a' b' i j e th :=
    fun a' ha b' hb =>
      affine_nonneg (fun x => coreR m Z v lam (76/75) u a' b' x j e th)
        (fun x => aff_i _ _ _ _ _ _ _ _ x _ _ _) (RC 0) (RC 1) i (by rw [c0]; exact hi0)
        (by rw [c1]; exact hi1) (s3 _ ha _ hb _ z0) (s3 _ ha _ hb _ z1)
  have hbl : RC bl ∈ [bl, bh].map RC := List.mem_map_of_mem (by simp)
  have hbh : RC bh ∈ [bl, bh].map RC := List.mem_map_of_mem (by simp)
  have hal : RC al ∈ [al, ah].map RC := List.mem_map_of_mem (by simp)
  have hah : RC ah ∈ [al, ah].map RC := List.mem_map_of_mem (by simp)
  have s1 : ∀ a' ∈ [al, ah].map RC, 0 ≤ coreR m Z v lam (76/75) u a' b i j e th :=
    fun a' ha =>
      affine_nonneg (fun x => coreR m Z v lam (76/75) u a' x i j e th)
        (fun x => aff_b _ _ _ _ _ _ _ x _ _ _ _) (RC bl) (RC bh) b hb1 hb2
        (s2 _ ha _ hbl) (s2 _ ha _ hbh)
  exact affine_nonneg (fun x => coreR m Z v lam (76/75) u x b i j e th)
    (fun x => aff_a _ _ _ _ _ _ x _ _ _ _ _) (RC al) (RC ah) a ha1 ha2 (s1 _ hal) (s1 _ hah)

def Box.mem (bx : Box) (u a b : ℝ) : Prop :=
  (bx.ul : ℝ) ≤ u ∧ u ≤ bx.uh ∧ (bx.al : ℝ) ≤ a ∧ a ≤ bx.ah ∧ (bx.bl : ℝ) ≤ b ∧ b ≤ bx.bh

lemma mem_half (bx : Box) (d : ℕ) (u a b : ℝ) (h : bx.mem u a b) :
    (bx.half d false).mem u a b ∨ (bx.half d true).mem u a b := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  simp only [Box.half, Bool.false_eq_true, ite_false, ite_true]
  split_ifs
  · rcases le_total u (((bx.ul + bx.uh) / 2 : ℚ) : ℝ) with hh | hh
    · exact Or.inl ⟨h1, hh, h3, h4, h5, h6⟩
    · exact Or.inr ⟨hh, h2, h3, h4, h5, h6⟩
  · rcases le_total a (((bx.al + bx.ah) / 2 : ℚ) : ℝ) with hh | hh
    · exact Or.inl ⟨h1, h2, h3, hh, h5, h6⟩
    · exact Or.inr ⟨h1, h2, hh, h4, h5, h6⟩
  · rcases le_total b (((bx.bl + bx.bh) / 2 : ℚ) : ℝ) with hh | hh
    · exact Or.inl ⟨h1, h2, h3, h4, h5, hh⟩
    · exact Or.inr ⟨h1, h2, h3, h4, hh, h6⟩

lemma chk_sound (t : Cert) : ∀ (d : ℕ) (bx : Box), chk t d bx = true →
    ∀ u a b, bx.mem u a b → Good u a b := by
  induction t with
  | leaf m Z v w =>
    intro d bx h u a b hm
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hm
    exact chkLeaf_sound _ _ _ _ _ _ _ _ _ _ h u a b h1 h2 h3 h4 h5 h6
  | node l r ihl ihr =>
    intro d bx h u a b hm
    simp only [chk, Bool.and_eq_true] at h
    rcases mem_half bx d u a b hm with hh | hh
    · exact ihl _ _ h.1 u a b hh
    · exact ihr _ _ h.2 u a b hh

end USF.C7675
