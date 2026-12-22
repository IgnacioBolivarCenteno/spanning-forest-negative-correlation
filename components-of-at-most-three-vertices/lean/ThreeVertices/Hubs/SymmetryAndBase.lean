import ThreeVertices.CubeStatements
import ThreeVertices.GluingStatements
import ThreeVertices.TableProduct

/-!
# Symmetry of the quintic, isolation of a terminal, and the base graph

Proposition 2.2(a), (c), (d), Lemma 6.1, and step 11 of `README.md`. The helper lemmas are in the namespace
`Three.SymmetryAux`; the five statements are at the end.
-/

open KGW KGW.PS ForestCorrelations Finset Matrix
open scoped Classical

namespace Three.SymmetryAux
set_option maxRecDepth 20000
set_option linter.unusedSimpArgs false

/-! ## Direction `J`, scaling, order four -/

theorem J_pf : J_st := by
  intro T c
  rw [← Ph_nu (-c) T]
  congr 1
  funext k
  fin_cases k <;> simp [nu]

theorem PhiP_iso (lam mu Z p01 p02 p03 p12 p13 p23 h0 h1 h2 h3 l1 l2 l3 : ℝ) :
    PhiP (lam*Z) (mu*p01) (mu*p02) (mu*p03) (lam*p12) (lam*p13) (lam*p23) (lam*h0) (mu*h1) (mu*h2) (mu*h3)
      (mu*l1) (mu*l2) (mu*l3) = lam^2 * mu^3 * PhiP Z p01 p02 p03 p12 p13 p23 h0 h1 h2 h3 l1 l2 l3 := by
  simp only [PhiP]; ring

theorem iso_scale_pf : iso_scale_st := by
  intro T lam mu
  unfold Ph
  rw [← PhiP_iso]
  congr 1 <;> simp only [Zt_eq, P01, P02, P03, P12, P13, P23, H0, H1, H2, H3, L1, L2, L3, Wt, F1, F2, F3, iso0,
    Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val] <;> ring

/-- `Ph / s^4` in the coordinates of `order_four`. -/
def qq {K : Type*} [CommRing K] (s Z A C E G B D K' N g al be ga de : K) : K :=
  s^2*Z^2*ga*de^2 + s^2*Z*E*g*ga^2 - 2*s^2*Z*E*g*ga*de - s^2*Z*E*g*de^2 - 4*s^2*Z*E*al*be*ga +
    4*s^2*Z*B*D*de^2 + 8*s^2*Z*B*K'*be*de + 8*s^2*Z*D*K'*al*de - 4*s^2*Z*K'^2*g*ga + 16*s^2*Z*K'^2*al*be
    - s^2*E^2*g^2*ga + 2*s^2*E^2*g^2*de + 4*s^2*E^2*g*al*be + 4*s^2*E*B^2*be^2 + 4*s^2*E*B*D*g*ga -
    8*s^2*E*B*D*g*de - 8*s^2*E*B*D*al*be - 8*s^2*E*B*K'*g*be + 4*s^2*E*D^2*al^2 - 8*s^2*E*D*K'*g*al +
    4*s^2*E*K'^2*g^2 - Z^2*E*ga^2 + 4*Z^2*G*ga*de + 4*Z^2*K'^2*ga - Z^2*N^2*ga - 4*Z*A*C*de^2 +
    4*Z*A*E*be*ga - 8*Z*A*G*be*de - 8*Z*A*D*K'*de - 4*Z*A*D*N*ga + 4*Z*A*D*N*de - 16*Z*A*K'^2*be +
    8*Z*A*K'*N*be + 4*Z*C*E*al*ga - 8*Z*C*G*al*de - 8*Z*C*B*K'*de + 4*Z*C*B*N*ga - 4*Z*C*B*N*de -
    16*Z*C*K'^2*al - 8*Z*C*K'*N*al + 2*Z*E^2*g*ga - 4*Z*E*G*g*ga - 4*Z*E*G*g*de - 4*Z*E*B*D*ga -
    4*Z*E*K'^2*g + Z*E*N^2*g + 4*Z*G^2*g*ga - 16*Z*G^2*al*be + 16*Z*G*B*D*de + 16*Z*G*B*K'*be -
    8*Z*G*B*N*be + 16*Z*G*D*K'*al + 8*Z*G*D*N*al - 4*A^2*E*be^2 - 4*A^2*D^2*ga + 8*A^2*D^2*de +
    16*A^2*D*K'*be - 4*A*C*E*g*ga + 8*A*C*E*g*de + 8*A*C*E*al*be + 8*A*C*B*D*ga - 16*A*C*B*D*de -
    16*A*C*B*K'*be - 16*A*C*D*K'*al + 16*A*C*K'^2*g - 4*A*E^2*g*be + 8*A*E*G*g*be + 8*A*E*B*D*be -
    8*A*E*D^2*al + 8*A*E*D*K'*g - 16*A*G*B*D*be + 16*A*G*D^2*al - 16*A*G*D*K'*g - 4*C^2*E*al^2 -
    4*C^2*B^2*ga + 8*C^2*B^2*de + 16*C^2*B*K'*al - 4*C*E^2*g*al + 8*C*E*G*g*al - 8*C*E*B^2*be +
    8*C*E*B*D*al + 8*C*E*B*K'*g + 16*C*G*B^2*be - 16*C*G*B*D*al - 16*C*G*B*K'*g - E^3*g^2 +
    4*E^2*G*g^2 + 4*E^2*B*D*g - 4*E*G^2*g^2 - 16*E*G*B*D*g + 16*G^2*B*D*g

theorem PhiP_o4 (s Z A C E G B D K N g al be ga de : ℝ) :
    PhiP Z (Z - s^2*g) (A + s*B) (C + s*D) (A - s*B) (C - s*D) E (G - s*K) (G + s*K) (C - s^2*be) (A - s^2*al)
      (E - s^2*ga) (2*G - E + s^2*de + s*N) (2*G - E + s^2*de - s*N) = s^4 * qq s Z A C E G B D K N g al be ga de := by
  simp only [PhiP, qq]; ring

open Polynomial in
theorem qq_deg (Z A C' E G Z1 A1 C1 E1 G1 B D K N g al be ga de : ℝ) :
    (qq (X : ℝ[X]) (C Z + C Z1 * X^2) (C A + C A1 * X^2) (C C' + C C1 * X^2) (C E + C E1 * X^2) (C G + C G1 * X^2)
      (C B) (C D) (C K) (C N) (C g) (C al) (C be) (C ga) (C de)).natDegree ≤ 6 := by
  unfold qq
  compute_degree

open Polynomial in
theorem qq_coeff (Z A C' E G Z1 A1 C1 E1 G1 B D K N g al be ga de : ℝ) : ∃ c : Fin 7 → ℝ, ∀ s : ℝ,
    qq s (Z + Z1 * s^2) (A + A1 * s^2) (C' + C1 * s^2) (E + E1 * s^2) (G + G1 * s^2) B D K N g al be ga de
      = ∑ i, c i * s ^ (i : ℕ) := by
  let P : ℝ[X] := qq (X : ℝ[X]) (C Z + C Z1 * X^2) (C A + C A1 * X^2) (C C' + C C1 * X^2) (C E + C E1 * X^2)
      (C G + C G1 * X^2) (C B) (C D) (C K) (C N) (C g) (C al) (C be) (C ga) (C de)
  refine ⟨fun i => P.coeff i, fun s => ?_⟩
  have h := Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (qq_deg Z A C' E G Z1 A1 C1 E1 G1 B D K N g al be ga de)) s
  rw [Finset.sum_range] at h
  rw [← show P.eval s = _ from h]
  simp [P, qq]

theorem order_four_pf : order_four_st := by
  intro R W S hR hW w9 w8 w10 w12 w13 w14 s9 s8 s10 s12
  have r5 := hR 5 (by decide)
  have r6 := hR 6 (by decide)
  have r7 := hR 7 (by decide)
  have r8 := hR 8 (by decide)
  have r9 := hR 9 (by decide)
  have r10 := hR 10 (by decide)
  have r11 := hR 11 (by decide)
  have r12 := hR 12 (by decide)
  have r13 := hR 13 (by decide)
  have r14 := hR 14 (by decide)
  have w0 := hW 0 (by decide)
  have w1 := hW 1 (by decide)
  have w2 := hW 2 (by decide)
  have w3 := hW 3 (by decide)
  have w4 := hW 4 (by decide)
  obtain ⟨c, hc⟩ := qq_coeff (R 0 + R 1 + R 2 + R 3 + R 4) (R 0 + R 1) (R 0 + R 2) (R 0 + R 3) (R 0)
    (S 0 + S 1 + S 2 + S 3 + S 4 + 2 * S 5 + 2 * S 6 + 2 * S 7 + 2 * S 11 + S 13 + S 14)
    (S 0 + S 1 + S 5 + S 6 + S 7) (S 0 + S 2 + S 5 + S 6 + S 11) (S 0 + S 3 + 2 * S 5 + S 13) (S 0 + S 5)
    (W 5 + W 6 + W 7) (W 5 - W 6 + W 11) (W 5) (2 * W 6) (2 * S 5 + 2 * S 6 + 2 * S 7 + 2 * S 11 + S 13 + S 14)
    (S 5 + S 6 + S 7) (S 5 + S 6 + S 11) (2 * S 5 + S 13 + 2 * S 6) (S 13)
  refine ⟨c, fun s => ?_⟩
  rw [← hc s, ← PhiP_o4]
  unfold Ph
  congr 1 <;> simp only [Zt_eq, P01, P02, P03, P12, P13, P23, H0, H1, H2, H3, L1, L2, L3, Wt, F1, F2, F3,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, w0, w1, w2, w3, w4,
    w9, w8, w10, w12, w13, w14, s9, s8, s10, s12] <;> ring

/-! ## Permutations of the terminals -/

theorem patl_comp : ∀ (i : Fin 3) (τ : Equiv.Perm (Fin 4)) (k : Fin 15),
    patl id (rep (patl id (rep k ∘ τ.symm)) ∘ (Equiv.swap i.castSucc i.succ).symm)
      = patl id (rep k ∘ (Equiv.swap i.castSucc i.succ * τ).symm) := by
  decide +kernel

theorem permT_mul (i : Fin 3) (τ : Equiv.Perm (Fin 4)) (T : Tab) :
    permT (Equiv.swap i.castSucc i.succ * τ) T = permT τ (permT (Equiv.swap i.castSucc i.succ) T) := by
  funext k; simp only [permT]; rw [patl_comp]

theorem permT_one (T : Tab) : permT 1 T = T := by
  have h : ∀ k : Fin 15, patl id (rep k ∘ (1 : Equiv.Perm (Fin 4)).symm) = k := by decide +kernel
  funext k; simp only [permT]; rw [h]

/-- The index map of a transposition. -/
def ix (i : Fin 3) : Fin 15 → Fin 15 := ![![0,1,2,3,4,9,8,10,6,5,7,12,11,13,14], ![0,1,5,6,7,2,3,4,8,9,10,11,13,12,14],
  ![0,2,1,3,4,5,8,11,6,9,12,7,10,13,14]] i

theorem ix_eq : ∀ (i : Fin 3) (k : Fin 15),
    patl id (rep k ∘ (Equiv.swap i.castSucc i.succ).symm) = ix i k := by decide +kernel

theorem permT_swap (i : Fin 3) (T : Tab) : permT (Equiv.swap i.castSucc i.succ) T = fun k => T (ix i k) := by
  funext k; simp only [permT]; rw [ix_eq]

theorem Ph_swap (i : Fin 3) (T : Tab) : Ph (fun k => T (ix i k)) = Ph T := by
  fin_cases i
  · trans PhiP (Zt T) (P01 T) (P12 T) (P13 T) (P02 T) (P03 T) (P23 T) (H1 T) (H0 T) (H2 T) (H3 T) (L1 T) (L3 T) (L2 T)
    · unfold Ph
      congr 1 <;> simp [Zt_eq, P01, P02, P03, P12, P13, P23, H0, H1, H2, H3, L1, L2, L3, Wt, F1, F2, F3, ix] <;> ring
    · simp only [Ph, PhiP]; ring
  · trans PhiP (Zt T) (P02 T) (P01 T) (P03 T) (P12 T) (P23 T) (P13 T) (H0 T) (H2 T) (H1 T) (H3 T) (L2 T) (L1 T) (L3 T)
    · unfold Ph
      congr 1 <;> simp [Zt_eq, P01, P02, P03, P12, P13, P23, H0, H1, H2, H3, L1, L2, L3, Wt, F1, F2, F3, ix] <;> ring
    · simp only [Ph, PhiP]; ring
  · trans PhiP (Zt T) (P01 T) (P03 T) (P02 T) (P13 T) (P12 T) (P23 T) (H0 T) (H1 T) (H3 T) (H2 T) (L1 T) (L3 T) (L2 T)
    · unfold Ph
      congr 1 <;> simp [Zt_eq, P01, P02, P03, P12, P13, P23, H0, H1, H2, H3, L1, L2, L3, Wt, F1, F2, F3, ix] <;> ring
    · simp only [Ph, PhiP]; ring

/-- The weights after the exchange of two terminals. -/
def vx (i : Fin 3) : Fin 6 → Fin 6 := ![![0,3,4,1,2,5], ![1,0,2,3,5,4], ![0,2,1,4,3,5]] i

theorem ad_one_eq (v : Fin 6 → ℝ) : ad v one = ![v 0 * v 1 * v 2 + v 0 * v 1 * v 4 + v 0 * v 1 * v 5 + v 0 * v 2 * v 3
    + v 0 * v 2 * v 5 + v 0 * v 3 * v 4 + v 0 * v 3 * v 5 + v 0 * v 4 * v 5 + v 1 * v 2 * v 3 + v 1 * v 2 * v 4
    + v 1 * v 3 * v 4 + v 1 * v 3 * v 5 + v 1 * v 4 * v 5 + v 2 * v 3 * v 4 + v 2 * v 3 * v 5 + v 2 * v 4 * v 5,
    v 0 * v 1 + v 0 * v 3 + v 1 * v 3, v 0 * v 2 + v 0 * v 4 + v 2 * v 4, v 0 * v 5, v 0,
    v 1 * v 2 + v 1 * v 5 + v 2 * v 5, v 1 * v 4, v 1, v 2 * v 3, v 3 * v 4 + v 3 * v 5 + v 4 * v 5, v 3, v 2, v 4, v 5, 1] := by
  simp only [ad, edAll, ed0, ed1, ed2, ed3, ed4, ed5, one, Matrix.cons_val]
  norm_num [Fin.ext_iff]
  repeat refine ⟨by ring, ?_⟩
  ring

theorem tmul_one (T : Tab) : tmul T one = T := by
  rw [tmul_eq]; funext k; fin_cases k <;> simp [one]

theorem tmul_swap (i : Fin 3) (T S : Tab) : tmul (fun k => T (ix i k)) (fun k => S (ix i k)) = fun k => tmul T S (ix i k) := by
  rw [tmul_eq, tmul_eq]
  funext k
  fin_cases i <;> fin_cases k <;> simp only [ix, Matrix.cons_val] <;> simp <;> ring

theorem ad_swap (i : Fin 3) (v : Fin 6 → ℝ) (T : Tab) :
    ad v (fun k => T (ix i k)) = fun k => ad (v ∘ vx i) T (ix i k) := by
  have h1 : ad v one = fun k => ad (v ∘ vx i) one (ix i k) := by
    rw [ad_one_eq, ad_one_eq]
    funext k
    fin_cases i <;> fin_cases k <;> simp [ix, vx] <;> ring
  have h2 : ad v (fun k => T (ix i k)) = tmul (fun k => T (ix i k)) (ad v one) := by rw [tmul_ad, tmul_one]
  rw [h2, h1, tmul_swap, tmul_ad, tmul_one]

theorem good_swap (i : Fin 3) (T : Tab) (h : Good T) : Good (fun k => T (ix i k)) := by
  rw [good_iff] at h ⊢
  refine ⟨?_, fun v hv => ?_⟩
  · have : ix i 14 = 14 := by fin_cases i <;> rfl
    simp only [this]; exact h.1
  · rw [ad_swap, Ph_swap]; exact h.2 _ fun j => hv _

theorem ix_ix : ∀ (i : Fin 3) (k : Fin 15), ix i (ix i k) = k := by decide +kernel

theorem good_swap_inv (i : Fin 3) (T : Tab) (h : Good fun k => T (ix i k)) : Good T := by
  have := good_swap i _ h
  simpa only [ix_ix] using this

theorem perm_pf : perm_st := by
  intro σ
  have hσ : σ ∈ Submonoid.closure (Set.range fun i : Fin 3 => Equiv.swap i.castSucc i.succ) := by
    rw [Equiv.Perm.mclosure_swap_castSucc_succ]; trivial
  induction hσ using Submonoid.closure_induction_left with
  | one => intro T; rw [permT_one]; exact ⟨rfl, Iff.rfl⟩
  | mul_left x hx y _ hy =>
    obtain ⟨i, rfl⟩ := hx
    intro T
    simp only [permT_mul, permT_swap]
    exact ⟨(hy _).1.trans (Ph_swap i T), (hy _).2.trans ⟨good_swap_inv i T, good_swap i T⟩⟩

/-! ## The base graph -/

/-- `Ph` of a table with the entries `t0, t1, t2` at `123, 023, 013` and terminal edges, in shifted weights. -/
def GG (A0 A1 A2 B0 B1 B2 t0 t1 t2 : ℝ) : ℝ :=
  4 * (A0*A1*A2*(B0*B1*B2 - B0*t0^2 - B1*t1^2 - B2*t2^2 + 2*t0*t1*t2)
    + A0*A1*(t2^2*(t0^2 + 2*t0*t1 + t1^2 - B0*B2 - B1*B2 - 2*B2*t2 - B2))
    + A0*A2*(t1^2*(t0^2 + 2*t0*t2 + t2^2 - B0*B1 - B1*B2 - 2*B1*t1 - B1))
    + A1*A2*(t0^2*(t1^2 + 2*t1*t2 + t2^2 - B0*B1 - B0*B2 - 2*B0*t0 - B0))
    + (A0*(t1^2*t2^2) + A1*(t0^2*t2^2) + A2*(t0^2*t1^2))*(B0 + B1 + B2 + 2*t0 + 2*t1 + 2*t2 + 2))

/-- One hub, joined to the terminals `i, j, 3` with weights `x, y, z`. -/
theorem hub (x y z w w1 w2 : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hw : 0 ≤ w) (h1 : 0 ≤ w1) (h2 : 0 ≤ w2)
    (s t A p q r : ℝ) (hs : s = 1 + x + y + z) (ht : t = x*y*z/s^2) (hA : A = w + x*y/s - t)
    (hp : p = w1 + x*z/s - t) (hq : q = w2 + y*z/s - t) (hr : r = t^2/A) :
    0 < t ∧ 0 < A ∧ r < p ∧ r < q ∧ (t + r)^2 + r ≤ (p - r)*(q - r) := by
  obtain ⟨m, hm⟩ : ∃ m, m = 1 + x + y := ⟨_, rfl⟩
  have hm0 : 0 < m := by rw [hm]; positivity
  have hs' : s = m + z := by rw [hs, hm]
  have hs0 : 0 < s := by rw [hs']; positivity
  have t0 : 0 < t := by rw [ht]; positivity
  obtain ⟨A', hA'⟩ : ∃ A', A' = x*y*m/s^2 := ⟨_, rfl⟩
  have A'0 : 0 < A' := by rw [hA']; positivity
  have eA : A = w + A' := by rw [hA, hA', ht]; field_simp; rw [hs']; ring
  have A0 : 0 < A := by rw [eA]; positivity
  obtain ⟨r', hr'⟩ : ∃ r', r' = t^2/A' := ⟨_, rfl⟩
  have rr : r ≤ r' := by
    rw [hr, hr']; exact div_le_div_of_nonneg_left (by positivity) A'0 (by rw [eA]; linarith)
  have r0 : 0 < r := by rw [hr]; positivity
  have er : r' = x*y*z^2/(s^2*m) := by rw [hr', hA', ht]; field_simp
  have e1 : x*z/s - t - r' = x*(1+x)*z/(s*m) := by
    rw [er, ht]; field_simp; rw [hs', hm]; ring
  have e2 : y*z/s - t - r' = y*(1+y)*z/(s*m) := by
    rw [er, ht]; field_simp; rw [hs', hm]; ring
  have p1 : 0 < x*z/s - t - r' := by rw [e1]; positivity
  have p2 : 0 < y*z/s - t - r' := by rw [e2]; positivity
  have e3 : (x*z/s - t - r')*(y*z/s - t - r') = (t + r')^2 + r' := by
    rw [e1, e2, er, ht]; field_simp; rw [hs', hm]; ring
  have q1 : x*z/s - t - r' ≤ p - r := by rw [hp]; linarith
  have q2 : y*z/s - t - r' ≤ q - r := by rw [hq]; linarith
  refine ⟨t0, A0, by linarith, by linarith, ?_⟩
  calc (t + r)^2 + r ≤ (t + r')^2 + r' := by gcongr
    _ = _ := e3.symm
    _ ≤ _ := mul_le_mul q1 q2 p2.le (by linarith)

theorem GG_pos (A0 A1 A2 t0 t1 t2 r0 r1 r2 p01 p02 p10 p12 p20 p21 : ℝ)
    (e0 : r0 = t0^2/A0) (e1 : r1 = t1^2/A1) (e2 : r2 = t2^2/A2)
    (h0 : 0 < t0 ∧ 0 < A0 ∧ r0 < p01 ∧ r0 < p02 ∧ (t0 + r0)^2 + r0 ≤ (p01 - r0)*(p02 - r0))
    (h1 : 0 < t1 ∧ 0 < A1 ∧ r1 < p10 ∧ r1 < p12 ∧ (t1 + r1)^2 + r1 ≤ (p10 - r1)*(p12 - r1))
    (h2 : 0 < t2 ∧ 0 < A2 ∧ r2 < p20 ∧ r2 < p21 ∧ (t2 + r2)^2 + r2 ≤ (p20 - r2)*(p21 - r2)) :
    0 < GG A0 A1 A2 (p10 + p20) (p01 + p21) (p02 + p12) t0 t1 t2 := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := h0
  obtain ⟨b1, b2, b3, b4, b5⟩ := h1
  obtain ⟨c1, c2, c3, c4, c5⟩ := h2
  have key : GG A0 A1 A2 (p10 + p20) (p01 + p21) (p02 + p12) t0 t1 t2 = 4*(A0*A1*A2)*(
      ((p01 - r0)*(p02 - r0) - ((t0 + r0)^2 + r0))*((p10 - r1) + (p20 - r2))
      + ((p10 - r1)*(p12 - r1) - ((t1 + r1)^2 + r1))*((p01 - r0) + (p21 - r2))
      + ((p20 - r2)*(p21 - r2) - ((t2 + r2)^2 + r2))*((p02 - r0) + (p12 - r1))
      + (p01 - r0)*(p12 - r1)*(p20 - r2) + (p02 - r0)*(p10 - r1)*(p21 - r2)
      + 2*(t0 + r0)*(t1 + r1)*(t2 + r2)) := by
    have n0 := a2.ne'
    have n1 := b2.ne'
    have n2 := c2.ne'
    have f0 : t0^2 = A0*r0 := by rw [e0]; field_simp
    have f1 : t1^2 = A1*r1 := by rw [e1]; field_simp
    have f2 : t2^2 = A2*r2 := by rw [e2]; field_simp
    simp only [GG, add_sq, f0, f1, f2]
    ring
  rw [key]
  have r00 : 0 < r0 := by rw [e0]; positivity
  have r10 : 0 < r1 := by rw [e1]; positivity
  have r20 : 0 < r2 := by rw [e2]; positivity
  have x1 := sub_pos.2 a3
  have x2 := sub_pos.2 a4
  have x3 := sub_pos.2 b3
  have x4 := sub_pos.2 b4
  have x5 := sub_pos.2 c3
  have x6 := sub_pos.2 c4
  have y1 := sub_nonneg.2 a5
  have y2 := sub_nonneg.2 b5
  have y3 := sub_nonneg.2 c5
  positivity

/-! ### The identity -/

def kb (b : Bool) : ℝ := if b then 1 else 0

theorem MA_ext {F G : Fn6} (hF : MA F) (hG : MA G)
    (h : ∀ b0 b1 b2 b3 b4 b5 : Bool, F (kb b0) (kb b1) (kb b2) (kb b3) (kb b4) (kb b5)
      = G (kb b0) (kb b1) (kb b2) (kb b3) (kb b4) (kb b5)) (x0 x1 x2 x3 x4 x5 : ℝ) :
    F x0 x1 x2 x3 x4 x5 = G x0 x1 x2 x3 x4 x5 := by
  obtain ⟨f0, f1, f2, f3, f4, f5⟩ := hF
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := hG
  have k0 : (0:ℝ) = kb false := by simp [kb]
  have k1 : (1:ℝ) = kb true := by simp [kb]
  have e5 : ∀ (b0 b1 b2 b3 b4 : Bool) x5, F (kb b0) (kb b1) (kb b2) (kb b3) (kb b4) x5 = G (kb b0) (kb b1) (kb b2) (kb b3) (kb b4) x5 := by
    intro b0 b1 b2 b3 b4 x5
    rw [f5 _ _ _ _ _ x5, g5 _ _ _ _ _ x5, k0, k1, h, h]
  have e4 : ∀ (b0 b1 b2 b3 : Bool) x4 x5, F (kb b0) (kb b1) (kb b2) (kb b3) x4 x5 = G (kb b0) (kb b1) (kb b2) (kb b3) x4 x5 := by
    intro b0 b1 b2 b3 x4 x5
    rw [f4 _ _ _ _ x4 _, g4 _ _ _ _ x4 _, k0, k1, e5, e5]
  have e3 : ∀ (b0 b1 b2 : Bool) x3 x4 x5, F (kb b0) (kb b1) (kb b2) x3 x4 x5 = G (kb b0) (kb b1) (kb b2) x3 x4 x5 := by
    intro b0 b1 b2 x3 x4 x5
    rw [f3 _ _ _ x3 _ _, g3 _ _ _ x3 _ _, k0, k1, e4, e4]
  have e2 : ∀ (b0 b1 : Bool) x2 x3 x4 x5, F (kb b0) (kb b1) x2 x3 x4 x5 = G (kb b0) (kb b1) x2 x3 x4 x5 := by
    intro b0 b1 x2 x3 x4 x5
    rw [f2 _ _ x2 _ _ _, g2 _ _ x2 _ _ _, k0, k1, e3, e3]
  have e1 : ∀ (b0 : Bool) x1 x2 x3 x4 x5, F (kb b0) x1 x2 x3 x4 x5 = G (kb b0) x1 x2 x3 x4 x5 := by
    intro b0 x1 x2 x3 x4 x5
    rw [f1 _ x1 _ _ _ _, g1 _ x1 _ _ _ _, k0, k1, e2, e2]
  rw [f0 x0, g0 x0, k0, k1, e1, e1]

/-- The right side as a function of the six edge weights. -/
def Gf (t0 t1 t2 : ℝ) : Fn6 := fun x0 x1 x2 x3 x4 x5 =>
  GG (x3 - t0) (x1 - t1) (x0 - t2) (x2 - t1 - t2) (x4 - t0 - t2) (x5 - t0 - t1) t0 t1 t2

theorem MA_Gf (t0 t1 t2 : ℝ) : MA (Gf t0 t1 t2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro x0 x1 x2 x3 x4 x5 <;> simp only [Gf, GG] <;>
    generalize t0^2 = q0 <;> generalize t1^2 = q1 <;> generalize t2^2 = q2 <;> ring

/-- `GG` for expressions. -/
def gE (A0 A1 A2 B0 B1 B2 t0 t1 t2 : Ex) : Ex :=
  let m := fun x : Ex => Ex.mul (.con (-1)) x
  let S := fun l : List Ex => l.foldr Ex.add (.con 0)
  let P := fun l : List Ex => l.foldr Ex.mul (.con 1)
  .mul (.con 4) (S [
    P [A0, A1, A2, S [P [B0, B1, B2], m (P [B0, t0, t0]), m (P [B1, t1, t1]), m (P [B2, t2, t2]), P [.con 2, t0, t1, t2]]],
    P [A0, A1, t2, t2, S [P [t0, t0], P [.con 2, t0, t1], P [t1, t1], m (P [B0, B2]), m (P [B1, B2]), P [.con (-2), B2, t2], m B2]],
    P [A0, A2, t1, t1, S [P [t0, t0], P [.con 2, t0, t2], P [t2, t2], m (P [B0, B1]), m (P [B1, B2]), P [.con (-2), B1, t1], m B1]],
    P [A1, A2, t0, t0, S [P [t1, t1], P [.con 2, t1, t2], P [t2, t2], m (P [B0, B1]), m (P [B0, B2]), P [.con (-2), B0, t0], m B0]],
    P [S [P [A0, t1, t1, t2, t2], P [A1, t0, t0, t2, t2], P [A2, t0, t0, t1, t1]],
      S [B0, B1, B2, P [.con 2, t0], P [.con 2, t1], P [.con 2, t2], .con 2]]])

theorem ev_gE (v : ℕ → ℝ) (A0 A1 A2 B0 B1 B2 t0 t1 t2 : Ex) : (gE A0 A1 A2 B0 B1 B2 t0 t1 t2).r v =
    GG (A0.r v) (A1.r v) (A2.r v) (B0.r v) (B1.r v) (B2.r v) (t0.r v) (t1.r v) (t2.r v) := by
  simp only [gE, List.foldr, Ex.r, GG]; push_cast; ring

def cb (b : Bool) : Ex := .con (if b then 1 else 0)
theorem ev_cb (v : ℕ → ℝ) (b : Bool) : (cb b).r v = kb b := by cases b <;> simp [cb, kb, Ex.r]

def sbE (a b : Ex) : Ex := .add a (.mul (.con (-1)) b)
theorem ev_sbE (v : ℕ → ℝ) (a b : Ex) : (sbE a b).r v = a.r v - b.r v := by simp [sbE, Ex.r]; ring

def T3E : TE := ⟨.con 0, .con 0, .var 2, .con 0, .con 0, .var 1, .con 0, .con 0, .con 0, .var 0, .con 0, .con 0, .con 0, .con 0, .con 1⟩

/-- Left side minus right side at a corner. -/
def crn (b0 b1 b2 b3 b4 b5 : Bool) : Ex :=
  sbE (phT ((bif b5 then edE5 else id) ((bif b4 then edE4 else id) ((bif b3 then edE3 else id)
      ((bif b2 then edE2 else id) ((bif b1 then edE1 else id) ((bif b0 then edE0 else id) T3E)))))))
    (gE (sbE (cb b3) (.var 0)) (sbE (cb b1) (.var 1)) (sbE (cb b0) (.var 2)) (sbE (sbE (cb b2) (.var 1)) (.var 2))
      (sbE (sbE (cb b4) (.var 0)) (.var 2)) (sbE (sbE (cb b5) (.var 0)) (.var 1)) (.var 0) (.var 1) (.var 2))

def p3 : ℕ → ℕ
  | 0 => 2^50
  | 1 => 2^310
  | 2 => 2^2000
  | _ => 0

theorem crn_n : ∀ b0 b1 b2 b3 b4 b5 : Bool, ∀ j < 3,
    (crn b0 b1 b2 b3 b4 b5).n (fun i => if i < 3 then tr p3 j i else p3 i) < p3 j := by decide +kernel

theorem crn_z : ∀ b0 b1 b2 b3 b4 b5 : Bool, (crn b0 b1 b2 b3 b4 b5).z (fun i => (p3 i : ℤ)) = 0 := by decide +kernel

theorem evT_b0 (v : ℕ → ℝ) (b : Bool) (T : TE) : evT v ((bif b then edE0 else id) T) = ed0 (kb b) (evT v T) := by
  cases b <;> simp [kb, evT_ed0, ed0_zero]
theorem evT_b1 (v : ℕ → ℝ) (b : Bool) (T : TE) : evT v ((bif b then edE1 else id) T) = ed1 (kb b) (evT v T) := by
  cases b <;> simp [kb, evT_ed1, ed1_zero]
theorem evT_b2 (v : ℕ → ℝ) (b : Bool) (T : TE) : evT v ((bif b then edE2 else id) T) = ed2 (kb b) (evT v T) := by
  cases b <;> simp [kb, evT_ed2, ed2_zero]
theorem evT_b3 (v : ℕ → ℝ) (b : Bool) (T : TE) : evT v ((bif b then edE3 else id) T) = ed3 (kb b) (evT v T) := by
  cases b <;> simp [kb, evT_ed3, ed3_zero]
theorem evT_b4 (v : ℕ → ℝ) (b : Bool) (T : TE) : evT v ((bif b then edE4 else id) T) = ed4 (kb b) (evT v T) := by
  cases b <;> simp [kb, evT_ed4, ed4_zero]
theorem evT_b5 (v : ℕ → ℝ) (b : Bool) (T : TE) : evT v ((bif b then edE5 else id) T) = ed5 (kb b) (evT v T) := by
  cases b <;> simp [kb, evT_ed5, ed5_zero]

/-- The table with three triples. -/
def T3 (t0 t1 t2 : ℝ) : Tab := ![0, 0, t2, 0, 0, t1, 0, 0, 0, t0, 0, 0, 0, 0, 1]

/-- The closed formula of step 11. -/
theorem base_id (t0 t1 t2 : ℝ) (x0 x1 x2 x3 x4 x5 : ℝ) :
    Fw (T3 t0 t1 t2) x0 x1 x2 x3 x4 x5 = Gf t0 t1 t2 x0 x1 x2 x3 x4 x5 := by
  refine MA_ext (MA_Fw _) (MA_Gf _ _ _) (fun b0 b1 b2 b3 b4 b5 => ?_) _ _ _ _ _ _
  let v : ℕ → ℝ := fun i => if i = 0 then t0 else if i = 1 then t1 else if i = 2 then t2 else 0
  have h := Ex.test 3 (crn b0 b1 b2 b3 b4 b5) p3 (crn_n b0 b1 b2 b3 b4 b5) (crn_z b0 b1 b2 b3 b4 b5) v (by
    intro i hi
    obtain ⟨m, rfl⟩ : ∃ m, i = m + 3 := ⟨i - 3, by omega⟩
    simp [v, p3])
  have hT : evT v T3E = T3 t0 t1 t2 := by simp [evT, T3E, Ex.r, T3, v]
  rw [crn, ev_sbE, ev_phT, evT_b5, evT_b4, evT_b3, evT_b2, evT_b1, evT_b0, hT, ev_gE] at h
  simp only [ev_sbE, ev_cb] at h
  have h2 := sub_eq_zero.1 h
  simpa [Fw, edAll, Gf, Ex.r, v] using h2

/-! ### The table of the base graph -/

def lkN (L : List ℕ) (i : ℕ) : ℕ := L.getD i 0

def mrgN (L : List ℕ) (x y : ℕ) : List ℕ := L.map fun c => if c = lkN L y then lkN L x else c

def patN (L : List ℕ) : Fin 15 :=
  pat (lkN L 0 = lkN L 1) (lkN L 0 = lkN L 2) (lkN L 0 = lkN L 3) (lkN L 1 = lkN L 2) (lkN L 1 = lkN L 3) (lkN L 2 = lkN L 3)

/-- `run` for expressions. -/
def runE : List (Fin 7 × Fin 7 × Ex) → List ℕ → Fin 15 → Ex
  | [], L, k => if patN L = k then .con 1 else .con 0
  | (x, y, c) :: es, L, k =>
      .add (runE es L k) (if lkN L x = lkN L y then .con 0 else .mul c (runE es (mrgN L x y) k))

theorem ev_runE (v : ℕ → ℝ) (k : Fin 15) (es : List (Fin 7 × Fin 7 × Ex)) : ∀ (L : List ℕ) (l : Fin 7 → Fin 7),
    L.length = 7 → (∀ i : Fin 7, (l i).val = lkN L i) →
    (runE es L k).r v = run ![0, 1, 2, 3] (es.map fun e => (e.1, e.2.1, e.2.2.r v)) l k := by
  induction es with
  | nil =>
    intro L l _ h
    have e : ∀ i j : Fin 7, (l i = l j) = (lkN L i = lkN L j) := by
      intro i j; rw [Fin.ext_iff, h, h]
    have hp : patl ![0, 1, 2, 3] l = patN L := by
      simp only [patl, patN]
      congr 1
      · exact decide_eq_decide.2 (Iff.of_eq (e 0 1))
      · exact decide_eq_decide.2 (Iff.of_eq (e 0 2))
      · exact decide_eq_decide.2 (Iff.of_eq (e 0 3))
      · exact decide_eq_decide.2 (Iff.of_eq (e 1 2))
      · exact decide_eq_decide.2 (Iff.of_eq (e 1 3))
      · exact decide_eq_decide.2 (Iff.of_eq (e 2 3))
    simp only [runE, List.map_nil, run, hp]
    split_ifs <;> simp [Ex.r]
  | cons a es ih =>
    obtain ⟨x, y, c⟩ := a
    intro L l hL h
    have e : ∀ i j : Fin 7, (l i = l j) ↔ (lkN L i = lkN L j) := by
      intro i j; rw [Fin.ext_iff, h, h]
    simp only [runE, List.map_cons, run, Ex.r]
    rw [ih L l hL h]
    congr 1
    by_cases hxy : l x = l y
    · rw [ite_eq_left hxy, ite_eq_left ((e x y).1 hxy)]; simp [Ex.r]
    · rw [ite_eq_right hxy, ite_eq_right (fun q => hxy ((e x y).2 q))]
      simp only [Ex.r]
      rw [ih (mrgN L x y) (mergeL l x y) (by simp [mrgN, hL]) ?_]
      intro i
      have hi : (i : ℕ) < L.length := by rw [hL]; exact i.isLt
      have : lkN (mrgN L x y) i = if lkN L i = lkN L y then lkN L x else lkN L i := by
        simp [lkN, mrgN, List.getD_eq_getElem?_getD, hi]
      rw [this, mergeL]
      by_cases hi2 : l i = l y
      · rw [ite_eq_left hi2, ite_eq_left ((e i y).1 hi2), h]
      · rw [ite_eq_right hi2, ite_eq_right (fun q => hi2 ((e i y).2 q)), h]

theorem run_z {U L : Type*} [DecidableEq L] {t : Fin 4 → U} {x y : U} {es es' : List (U × U × ℝ)}
    (h : ∀ l : U → L, run t es l = run t es' l) (l : U → L) : run t ((x, y, 0) :: es) l = run t es' l := by
  rw [← h]; funext k; simp [run]

theorem run_c {U L : Type*} [DecidableEq L] {t : Fin 4 → U} (x y : U) (c : ℝ) {es es' : List (U × U × ℝ)}
    (h : ∀ l : U → L, run t es l = run t es' l) (l : U → L) :
    run t ((x, y, c) :: es) l = run t ((x, y, c) :: es') l := by
  funext k; simp only [run, h]

/-- `tmul` for expressions. -/
def tmE (T S : Fin 15 → Ex) : Fin 15 → Ex := fun k =>
  ((mulList.filter (fun t => t.2.2 = k.val)).map
    (fun t => Ex.mul (T ⟨t.1 % 15, Nat.mod_lt _ (by decide)⟩) (S ⟨t.2.1 % 15, Nat.mod_lt _ (by decide)⟩))).foldr Ex.add (.con 0)

theorem ev_tmE (v : ℕ → ℝ) (T S : Fin 15 → Ex) (k : Fin 15) :
    (tmE T S k).r v = tmul (fun k => (T k).r v) (fun k => (S k).r v) k := by
  unfold tmE tmul
  induction (mulList.filter (fun t => t.2.2 = k.val)) with
  | nil => simp [Ex.r]
  | cons a l ih => simp only [List.map_cons, List.foldr_cons, List.sum_cons, Ex.r, ih]; rfl

/-- One hub joined to `1, 2, 3`, to `0, 2, 3`, to `0, 1, 3`. -/
def HA (x y z : ℝ) : Tab := ![0, 0, 0, 0, 0, 0, 0, 0, 0, x*y*z, x*y, 0, x*z, y*z, 1 + x + y + z]
def HB (x y z : ℝ) : Tab := ![0, 0, 0, 0, 0, x*y*z, 0, x*y, 0, 0, 0, x*z, 0, y*z, 1 + x + y + z]
def HC (x y z : ℝ) : Tab := ![0, 0, x*y*z, 0, x*y, 0, 0, 0, 0, 0, 0, x*z, y*z, 0, 1 + x + y + z]

def m3 (x y z : Ex) : Ex := .mul x (.mul y z)
def s3 (x y z : Ex) : Ex := .add (.con 1) (.add x (.add y z))
def HAE (x y z : Ex) : Fin 15 → Ex := ![.con 0, .con 0, .con 0, .con 0, .con 0, .con 0, .con 0, .con 0, .con 0,
  m3 x y z, .mul x y, .con 0, .mul x z, .mul y z, s3 x y z]
def HBE (x y z : Ex) : Fin 15 → Ex := ![.con 0, .con 0, .con 0, .con 0, .con 0, m3 x y z, .con 0, .mul x y, .con 0,
  .con 0, .con 0, .mul x z, .con 0, .mul y z, s3 x y z]
def HCE (x y z : Ex) : Fin 15 → Ex := ![.con 0, .con 0, m3 x y z, .con 0, .mul x y, .con 0, .con 0, .con 0, .con 0,
  .con 0, .con 0, .mul x z, .mul y z, .con 0, s3 x y z]

theorem ev_HA (v : ℕ → ℝ) (x y z : Ex) : (fun k => (HAE x y z k).r v) = HA (x.r v) (y.r v) (z.r v) := by
  funext k; fin_cases k <;> simp [HAE, HA, m3, s3, Ex.r] <;> ring
theorem ev_HB (v : ℕ → ℝ) (x y z : Ex) : (fun k => (HBE x y z k).r v) = HB (x.r v) (y.r v) (z.r v) := by
  funext k; fin_cases k <;> simp [HBE, HB, m3, s3, Ex.r] <;> ring
theorem ev_HC (v : ℕ → ℝ) (x y z : Ex) : (fun k => (HCE x y z k).r v) = HC (x.r v) (y.r v) (z.r v) := by
  funext k; fin_cases k <;> simp [HCE, HC, m3, s3, Ex.r] <;> ring

/-- The nine edges; the weights `x0 .. x8` are those at the hubs 4, 5, 6, terminals in increasing order. -/
def bed : List (Fin 7 × Fin 7 × Ex) :=
  [(3, 4, .var 2), (3, 5, .var 5), (3, 6, .var 8), (2, 4, .var 1), (2, 5, .var 4), (1, 4, .var 0), (1, 6, .var 7),
   (0, 5, .var 3), (0, 6, .var 6)]

def bE (k : Fin 15) : Ex := .add (runE bed [0, 1, 2, 3, 4, 5, 6] k) (.mul (.con (-1))
  (tmE (tmE (HAE (.var 0) (.var 1) (.var 2)) (HBE (.var 3) (.var 4) (.var 5))) (HCE (.var 6) (.var 7) (.var 8)) k))

def p9 (i : ℕ) : ℕ := if i < 9 then 2^(12 * 2^i) else 0

theorem bE_n : ∀ k : Fin 15, ∀ j < 9, (bE k).n (fun i => if i < 9 then tr p9 j i else p9 i) < p9 j := by decide +kernel
theorem bE_z : ∀ k : Fin 15, (bE k).z (fun i => (p9 i : ℤ)) = 0 := by decide +kernel

theorem PT_nine (x : Fin 9 → ℝ) : PT ![![0, x 0, x 1, x 2], ![x 3, 0, x 4, x 5], ![x 6, x 7, 0, x 8]] 0 =
    run ![0, 1, 2, 3] [(3, 4, x 2), (3, 5, x 5), (3, 6, x 8), (2, 4, x 1), (2, 5, x 4), (1, 4, x 0), (1, 6, x 7),
      (0, 5, x 3), (0, 6, x 6)] id := by
  unfold PT PTedges
  simp only [Pi.zero_apply, Matrix.cons_val]
  exact run_z (run_z (run_z (run_c _ _ _ (run_c _ _ _ (run_c _ _ _ (run_c _ _ _ (run_c _ _ _ (run_z (run_c _ _ _
    (run_z (run_c _ _ _ (run_z fun _ => rfl)))))))))))) id

theorem bed_map (v : ℕ → ℝ) : bed.map (fun e => (e.1, e.2.1, e.2.2.r v)) = [(3, 4, v 2), (3, 5, v 5), (3, 6, v 8),
    (2, 4, v 1), (2, 5, v 4), (1, 4, v 0), (1, 6, v 7), (0, 5, v 3), (0, 6, v 6)] := by
  simp only [bed, List.map_cons, List.map_nil, Ex.r]

theorem PT_base (x : Fin 9 → ℝ) : PT ![![0, x 0, x 1, x 2], ![x 3, 0, x 4, x 5], ![x 6, x 7, 0, x 8]] 0 =
    tmul (tmul (HA (x 0) (x 1) (x 2)) (HB (x 3) (x 4) (x 5))) (HC (x 6) (x 7) (x 8)) := by
  funext k
  let v : ℕ → ℝ := fun i => if h : i < 9 then x ⟨i, h⟩ else 0
  have h := Ex.test 9 (bE k) p9 (bE_n k) (bE_z k) v (by
    intro i hi
    simp [v, p9, Nat.not_lt.2 hi])
  have h1 : (runE bed [0, 1, 2, 3, 4, 5, 6] k).r v = PT ![![0, x 0, x 1, x 2], ![x 3, 0, x 4, x 5], ![x 6, x 7, 0, x 8]] 0 k := by
    rw [ev_runE v k bed _ id rfl (by decide), bed_map, PT_nine]
    have e0 : v 0 = x 0 := rfl
    have e1 : v 1 = x 1 := rfl
    have e2 : v 2 = x 2 := rfl
    have e3 : v 3 = x 3 := rfl
    have e4 : v 4 = x 4 := rfl
    have e5 : v 5 = x 5 := rfl
    have e6 : v 6 = x 6 := rfl
    have e7 : v 7 = x 7 := rfl
    have e8 : v 8 = x 8 := rfl
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8]
    clear_value v
    congr! 1
  rw [bE, Ex.r, Ex.r, h1, ev_tmE] at h
  have h2 : (fun k => (tmE (HAE (.var 0) (.var 1) (.var 2)) (HBE (.var 3) (.var 4) (.var 5)) k).r v)
      = tmul (HA (x 0) (x 1) (x 2)) (HB (x 3) (x 4) (x 5)) := by
    funext k; rw [ev_tmE, ev_HA, ev_HB]; rfl
  rw [h2, ev_HC] at h
  have h3 : HC ((Ex.var 6).r v) ((Ex.var 7).r v) ((Ex.var 8).r v) = HC (x 6) (x 7) (x 8) := rfl
  rw [h3] at h
  simp only [Ex.r] at h
  push_cast at h
  linarith

/-! ### Assembly -/

theorem HA_eq (x y z s : ℝ) (hs : s = 1 + x + y + z) (h : s ≠ 0) :
    HA x y z = s • ad ![0, 0, 0, x*y/s, x*z/s, y*z/s] (T3 (x*y*z/s^2) 0 0) := by
  funext k
  fin_cases k <;> simp [HA, ad, edAll, ed0, ed1, ed2, ed3, ed4, ed5, T3] <;> first | exact hs.symm | (field_simp; done) | (field_simp; rw [hs]; ring)

theorem HB_eq (x y z s : ℝ) (hs : s = 1 + x + y + z) (h : s ≠ 0) :
    HB x y z = s • ad ![0, x*y/s, x*z/s, 0, 0, y*z/s] (T3 0 (x*y*z/s^2) 0) := by
  funext k
  fin_cases k <;> simp [HB, ad, edAll, ed0, ed1, ed2, ed3, ed4, ed5, T3] <;> first | exact hs.symm | (field_simp; done) | (field_simp; rw [hs]; ring)

theorem HC_eq (x y z s : ℝ) (hs : s = 1 + x + y + z) (h : s ≠ 0) :
    HC x y z = s • ad ![x*y/s, 0, x*z/s, 0, y*z/s, 0] (T3 0 0 (x*y*z/s^2)) := by
  funext k
  fin_cases k <;> simp [HC, ad, edAll, ed0, ed1, ed2, ed3, ed4, ed5, T3] <;> first | exact hs.symm | (field_simp; done) | (field_simp; rw [hs]; ring)

theorem T3_mul (t0 t1 t2 : ℝ) : tmul (tmul (T3 t0 0 0) (T3 0 t1 0)) (T3 0 0 t2) = T3 t0 t1 t2 := by
  rw [tmul_eq, tmul_eq]; funext k; fin_cases k <;> simp [T3]

theorem tmul_ad_ad (u v : Fin 6 → ℝ) (T S : Tab) : tmul (ad u T) (ad v S) = ad (v + u) (tmul T S) := by
  rw [tmul_ad, tmul_comm', tmul_ad, tmul_comm', ad_add]

theorem ad_smul' (v : Fin 6 → ℝ) (c : ℝ) (T : Tab) : ad v (c • T) = c • ad v T := edAll_smul c _ _ _ _ _ _ T

theorem Ph_smul' (c : ℝ) (T : Tab) : Ph (c • T) = c^5 * Ph T := Ph_smul c T

theorem Ph_ad_T3 (t0 t1 t2 : ℝ) (u : Fin 6 → ℝ) :
    Ph (ad u (T3 t0 t1 t2)) = Gf t0 t1 t2 (u 0) (u 1) (u 2) (u 3) (u 4) (u 5) := base_id _ _ _ _ _ _ _ _ _

theorem T3_14 (t0 t1 t2 : ℝ) : T3 t0 t1 t2 14 = 1 := rfl

attribute [local irreducible] Ph ad T3 GG HA HB HC tmul in
theorem base_nine (x : Fin 9 → ℝ) (hx : ∀ i, 0 < x i) (v : Fin 6 → ℝ) (hv : ∀ k, 0 ≤ v k) (s0 s1 s2 : ℝ)
    (h0 : s0 = 1 + x 0 + x 1 + x 2) (h1 : s1 = 1 + x 3 + x 4 + x 5) (h2 : s2 = 1 + x 6 + x 7 + x 8) :
    let P := tmul (tmul (HA (x 0) (x 1) (x 2)) (HB (x 3) (x 4) (x 5))) (HC (x 6) (x 7) (x 8))
    0 < P 14 ∧ 0 < Ph (ad v P) := by
  intro P
  have p0 : 0 < s0 := by have := hx 0; have := hx 1; have := hx 2; rw [h0]; positivity
  have p1 : 0 < s1 := by have := hx 3; have := hx 4; have := hx 5; rw [h1]; positivity
  have p2 : 0 < s2 := by have := hx 6; have := hx 7; have := hx 8; rw [h2]; positivity
  obtain ⟨t0, ht0⟩ : ∃ t, t = x 0 * x 1 * x 2 / s0^2 := ⟨_, rfl⟩
  obtain ⟨t1, ht1⟩ : ∃ t, t = x 3 * x 4 * x 5 / s1^2 := ⟨_, rfl⟩
  obtain ⟨t2, ht2⟩ : ∃ t, t = x 6 * x 7 * x 8 / s2^2 := ⟨_, rfl⟩
  have eP : P = (s0*s1*s2) • ad (![x 6 * x 7/s2, 0, x 6 * x 8/s2, 0, x 7 * x 8/s2, 0] + (![0, x 3 * x 4/s1, x 3 * x 5/s1, 0, 0, x 4 * x 5/s1]
      + ![0, 0, 0, x 0 * x 1/s0, x 0 * x 2/s0, x 1 * x 2/s0])) (T3 t0 t1 t2) := by
    simp only [P]
    rw [HA_eq _ _ _ s0 h0 p0.ne', HB_eq _ _ _ s1 h1 p1.ne', HC_eq _ _ _ s2 h2 p2.ne', tmul_smul', tmul_smul',
      tmul_ad_ad, tmul_ad_ad, T3_mul, ← ht0, ← ht1, ← ht2]
  constructor
  · rw [eP, Pi.smul_apply, ad_14, T3_14, smul_eq_mul, mul_one]
    exact mul_pos (mul_pos p0 p1) p2
  · rw [eP, ad_smul', ← ad_add]
    generalize hu : v + _ = u
    rw [Ph_smul', Ph_ad_T3]
    refine mul_pos (pow_pos (mul_pos (mul_pos p0 p1) p2) 5) ?_
    have k0 := hub (x 0) (x 1) (x 2) (v 3) (v 4) (v 5) (hx _) (hx _) (hx _) (hv _) (hv _) (hv _) s0 t0 _ _ _ _ h0 ht0 rfl rfl rfl rfl
    have k1 := hub (x 3) (x 4) (x 5) (v 1) (v 2) 0 (hx _) (hx _) (hx _) (hv _) (hv _) le_rfl s1 t1 _ _ _ _ h1 ht1 rfl rfl rfl rfl
    have k2 := hub (x 6) (x 7) (x 8) (v 0) 0 0 (hx _) (hx _) (hx _) (hv _) le_rfl le_rfl s2 t2 _ _ _ _ h2 ht2 rfl rfl rfl rfl
    have k := GG_pos _ _ _ t0 t1 t2 _ _ _ _ _ _ _ _ _ rfl rfl rfl k0 k1 k2
    refine lt_of_lt_of_eq k ?_
    simp only [Gf]
    subst hu
    congr 1 <;> simp only [Pi.add_apply, Matrix.cons_val] <;> ring

theorem base_pf : base_st := by
  intro s v h0 hp hv
  obtain ⟨x, hx⟩ : ∃ x : Fin 9 → ℝ, x = ![s 0 1, s 0 2, s 0 3, s 1 0, s 1 2, s 1 3, s 2 0, s 2 1, s 2 3] := ⟨_, rfl⟩
  have hs : s = ![![0, x 0, x 1, x 2], ![x 3, 0, x 4, x 5], ![x 6, x 7, 0, x 8]] := by
    funext i a
    rw [hx]
    fin_cases i <;> fin_cases a <;> first | rfl | exact h0 _ _ rfl
  have hx0 : ∀ i, 0 < x i := by
    intro i; rw [hx]
    fin_cases i <;> exact hp _ _ (by decide)
  rw [hs, PT_base]
  exact base_nine x hx0 v hv _ _ _ rfl rfl rfl

end Three.SymmetryAux

namespace Three
universe u v

theorem perm_pf : perm_st := SymmetryAux.perm_pf

theorem J_pf : J_st := SymmetryAux.J_pf

theorem iso_scale_pf : iso_scale_st := SymmetryAux.iso_scale_pf

theorem order_four_pf : order_four_st := SymmetryAux.order_four_pf

theorem base_pf : base_st := SymmetryAux.base_pf

end Three
