import Dense.Core

/-!
# The correlation gap is nonnegative for large graphs, under the standing bounds
-/

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Finset Matrix Equiv

namespace Dense
universe u

theorem small (x ε : ℝ) (hx : 0 ≤ x) (hε : 0 < ε) : ∃ ν0 : ℝ, 0 < ν0 ∧ ∀ ν : ℝ, 0 < ν → ν ≤ ν0 → x * ν ≤ ε := by
  refine ⟨ε / (x + 1), by positivity, fun ν hν h => ?_⟩
  rw [le_div_iff₀ (by positivity)] at h
  nlinarith

noncomputable def CR (B D M P A0 W : ℝ) : ℝ :=
  2 * (R0 B D A0 * (B ^ 2 * (48 * A0))) + R0 B D A0 ^ 2 + 2 * (R0 B D A0 * CU B D A0) + 48 * A0 * (B ^ 2 * R0 B D A0) +
    48 * A0 * Kr B D A0 (2 * W * B) + 2 * (48 * A0 * R2 B D A0 W)

noncomputable def CT (B D M P A0 W : ℝ) : ℝ :=
  CR B D M P A0 W + K4 B D M P A0 + 2 * (K3 B D M P A0 * (B ^ 2 + 2 * M * W ^ 2)) + K2 B D M P A0 * B ^ 4 + (48 * A0 * Kr B D A0 (2 * W * B)) ^ 2

set_option maxHeartbeats 2000000 in
theorem gap_nonneg {B D M P A0 W c1 : ℝ} (hB : 1 ≤ B) (hD : 0 ≤ D) (hM : 0 ≤ M) (hP : 0 ≤ P) (hA0 : 0 ≤ A0) (hW : 0 ≤ W) (hc1 : 0 < c1) :
    ∃ ν0 : ℝ, 0 < ν0 ∧ ∃ C0 : ℝ, 0 ≤ C0 ∧ ∀ {V : Type u} [DecidableEq V] [Fintype V] (p : V → ℝ) (L : List (Ed V))
      (h : Matrix (Option V) (Option V) ℝ) (a b c d : V), a ≠ b → c ≠ d → Disjoint ({a, b} : Finset V) {c, d} →
      Ctx L p (Gh h a b c d) B D M P A0 → (∀ i j, 0 ≤ wL L i j) → (∀ i, wL L i i = 0) → (∀ i, 0 ≤ Gh h a b c d (.inl i) (.inl i)) →
      1 ≤ Xi L p (Gh h a b c d) 2 ∅ →
      (∀ k ∉ ({a, b} : Finset V), |Gh h a b c d (.inr 0) (.inl k)| ≤ W * nu V ^ 2) →
      (∀ k ∉ ({c, d} : Finset V), |Gh h a b c d (.inr 1) (.inl k)| ≤ W * nu V ^ 2) →
      (∀ k ∈ ({c, d} : Finset V), Gh h a b c d (.inr 0) (.inl k) ^ 2 ≤ Gh h a b c d (.inr 0) (.inr 1) ^ 2) →
      (∀ k ∈ ({a, b} : Finset V), Gh h a b c d (.inr 1) (.inl k) ^ 2 ≤ Gh h a b c d (.inr 0) (.inr 1) ^ 2) →
      (∀ j ∈ ({a, b} : Finset V), (c1 * nu V) ^ 2 ≤ Gh h a b c d (.inr 0) (.inl j) ^ 2) →
      (∀ k ∈ ({c, d} : Finset V), (c1 * nu V) ^ 2 ≤ Gh h a b c d (.inr 1) (.inl k) ^ 2) →
      C0 * nu V ^ 2 ≤ ∑ j ∈ ({a, b} : Finset V), ∑ k ∈ ({c, d} : Finset V), (wL L k j + ∑ m, wL L j m * wL L k m * Gh h a b c d (.inl m) (.inl m) ^ 2) →
      nu V ≤ ν0 → 0 ≤ qe p L h a b c d * qf p L h a b c d - q0 p L h a b c d * qef p L h a b c d := by
  have hE : 0 ≤ D ^ 2 + D ^ 3 := by positivity
  have hK1 : 0 ≤ K1 B D M P A0 := by unfold K1; positivity
  have hK2 : 0 ≤ K2 B D M P A0 := by unfold K2; positivity
  have hC2 : 0 ≤ C2 B D A0 := by unfold C2; positivity
  have hC4 : 0 ≤ C4 B D A0 := by unfold C4; positivity
  have hK3 : 0 ≤ K3 B D M P A0 := by unfold K3; positivity
  have hK4 : 0 ≤ K4 B D M P A0 := by unfold K4; positivity
  have hCU : 0 ≤ CU B D A0 := by unfold CU; positivity
  have hK5 : 0 ≤ K5 B D A0 := by unfold K5; positivity
  have hR0 : 0 ≤ R0 B D A0 := by unfold R0; positivity
  have hR2 : 0 ≤ R2 B D A0 W := by unfold R2; positivity
  have hKr : 0 ≤ Kr B D A0 (2 * W * B) := by unfold Kr; positivity
  have hCR : 0 ≤ CR B D M P A0 W := by unfold CR; positivity
  have hCT : 0 ≤ CT B D M P A0 W := by unfold CT; positivity
  obtain ⟨n1, p1, s1⟩ := small (K2 B D M P A0) (1 / 2) hK2 (by norm_num)
  obtain ⟨n2, p2, s2⟩ := small (4 * K5 B D A0) (1 / 2) (by positivity) (by norm_num)
  obtain ⟨n3, p3, s3⟩ := small (2 * (K3 B D M P A0 * B ^ 2)) (c1 ^ 4 / 4) (by positivity) (by positivity)
  refine ⟨min (min n1 n2) n3, by positivity, 4 * CT B D M P A0 W / c1 ^ 4, by positivity, ?_⟩
  intro V _ _ p L h a b c d hab hcd hdis H h0 hii hd hX hu0 hu1 hK0 hK1' hal hga hov hν0
  have hν := H.nu_pos; have hν1 := H.nu_le
  have q1 := s1 _ hν (hν0.trans ((min_le_left _ _).trans (min_le_left _ _)))
  have q2 := s2 _ hν (hν0.trans ((min_le_left _ _).trans (min_le_right _ _)))
  have q3 := s3 _ hν (hν0.trans (min_le_right _ _))
  have key := gap_eq p L h hab hcd hdis H.sym
  have t1 := main_total H h0 hii hd hK2 q1 hX hc1.le hdis hal hga
  have t2 := U_total H h0 hd hK3 1 hW hab hcd hu1 hK1'
  have t3 := U_total H h0 hd hK3 0 hW hcd hab hu0 hK0
  have ne : a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d := by
    simp only [Finset.disjoint_left, mem_insert, mem_singleton, not_or, forall_eq_or_imp, forall_eq] at hdis
    exact ⟨hdis.1.1, hdis.1.2, hdis.2.1, hdis.2.2⟩
  have t4 := U_four H hab hcd ne.1 ne.2.1 ne.2.2.1 ne.2.2.2
  have hag : ∑ i, ua (Gh h a b c d) 0 i * ua (Gh h a b c d) 1 i ≤ (2 * W * B) * nu V ^ 3 := by
    have e1 : ∀ i, ua (Gh h a b c d) 0 i * ua (Gh h a b c d) 1 i ≤ W * nu V ^ 2 * (ua (Gh h a b c d) 0 i + ua (Gh h a b c d) 1 i) := by
      intro i
      have x0 := ua_nonneg (A := Gh h a b c d) 0 i; have x1 := ua_nonneg (A := Gh h a b c d) 1 i
      have y : 0 ≤ W * nu V ^ 2 := by positivity
      by_cases hi : i ∈ ({a, b} : Finset V)
      · have := hu1 i (Finset.disjoint_left.1 hdis hi)
        change ua (Gh h a b c d) 1 i ≤ _ at this
        linarith [mul_le_mul_of_nonneg_left this x0, mul_nonneg y x1]
      · have := hu0 i hi
        change ua (Gh h a b c d) 0 i ≤ _ at this
        linarith [mul_le_mul_of_nonneg_left this x1, mul_nonneg y x0]
    refine (Finset.sum_le_sum fun i _ => e1 i).trans ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib]
    have := ua_sum H 0; have := ua_sum H 1
    calc _ ≤ W * nu V ^ 2 * (B * nu V + B * nu V) := by gcongr
      _ = _ := by ring
  have t5 := rho_le H (by positivity) hag
  have r0 := rr0 H 0 (Q := ∅) (by simp) ∅
  have r1 := rr0 H 1 (Q := ∅) (by simp) ∅
  have rj : ∀ j : V, _ := fun j => rr0 H 1 (Q := {j}) (by simp) {j}
  have rc := rr2 H 0 hW hcd (hu0 c (by simp [ne.1.symm, ne.2.2.1.symm])) (hu0 d (by simp [ne.2.1.symm, ne.2.2.2.symm]))
  have ra := rr2 H 1 hW hab (hu1 a (by simp [ne.1, ne.2.1])) (hu1 b (by simp [ne.2.2.1, ne.2.2.2]))
  have ua' := Ua_le H hab
  have uc' := Ua_le H hcd
  have b0 := Xi_le H (r := 2) (by norm_num) (∅ : Finset V)
  have sA : ∀ (ρ : Fin 2) (z : V → ℝ) (m : ℝ), 0 ≤ m → (∀ j, |z j| ≤ m) →
      |∑ j, Gh h a b c d (.inr ρ) (.inl j) ^ 2 * z j| ≤ B ^ 2 * nu V ^ 2 * m := by
    intro ρ z m hm hz
    calc _ ≤ ∑ j, Gh h a b c d (.inr ρ) (.inl j) ^ 2 * m := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => by
            rw [abs_mul, abs_of_nonneg (sq_nonneg _)]; have := hz j; gcongr)
      _ ≤ _ := by rw [← Finset.sum_mul]; have := sq_sum H ρ; gcongr
  have ae := sA 0 (fun j => Fi L p (Gh h a b c d) 2 j {j}) (48 * A0) (by positivity) fun j => Fi_le H (by norm_num) _ _
  have af := sA 1 (fun j => Fi L p (Gh h a b c d) 2 j {j}) (48 * A0) (by positivity) fun j => Fi_le H (by norm_num) _ _
  have aj := sA 0 (fun j => rr L p (Gh h a b c d) 1 {j} ∅ {j}) (R0 B D A0 * nu V ^ 4) (by positivity) rj
  change |rr L p (Gh h a b c d) 0 ∅ ∅ ∅| ≤ R0 B D A0 * _ at r0
  change |rr L p (Gh h a b c d) 1 ∅ ∅ ∅| ≤ R0 B D A0 * _ at r1
  change |rr L p (Gh h a b c d) 0 ∅ {c, d} {c, d}| ≤ R2 B D A0 W * _ at rc
  change |rr L p (Gh h a b c d) 1 ∅ {a, b} {a, b}| ≤ R2 B D A0 W * _ at ra
  dsimp only at key
  rw [Finset.sum_pair hab, Finset.sum_pair hcd, Finset.sum_pair hcd] at t1 hov
  rw [Finset.sum_pair hcd (f := fun k => wL L k a + wL L k b)] at t2
  rw [Finset.sum_pair hab (f := fun k => wL L k c + wL L k d), wL_symm L a c, wL_symm L a d, wL_symm L b c, wL_symm L b d] at t3
  set A := Gh h a b c d
  set ν := nu V
  set X0 := Xi L p A 2 ∅
  set T := A (.inr 0) (.inr 1)
  set Ae := ∑ j, A (.inr 0) (.inl j) ^ 2 * Fi L p A 2 j {j}
  set Af := ∑ j, A (.inr 1) (.inl j) ^ 2 * Fi L p A 2 j {j}
  set Rj := ∑ j, A (.inr 0) (.inl j) ^ 2 * rr L p A 1 {j} ∅ {j}
  set Ua := G L p A 2 ∅ {a, b} {a, b}
  set Uc := G L p A 2 ∅ {c, d} {c, d}
  set ρ0 := rr L p A 0 ∅ ∅ ∅
  set ρ1 := rr L p A 1 ∅ ∅ ∅
  set ω := wL L c a + wL L c b + (wL L d a + wL L d b) with hω
  have ω0 : 0 ≤ ω := by have := h0 c a; have := h0 c b; have := h0 d a; have := h0 d b; positivity
  have hν6 : ν ^ 8 ≤ ν ^ 6 := pow_le_pow_of_le_one hν.le hν1 (by norm_num)
  have m : ∀ {x y u v : ℝ}, |x| ≤ u → |y| ≤ v → |x * y| ≤ u * v := fun hx hy => by
    rw [abs_mul]; exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)
  have z1 := m r0 af
  have z2 := m r0 r1
  have z3 := m r0 uc'
  have z4 := m r1 ae
  have z5 := m r1 ua'
  have z6 := m b0 aj
  have z7 := m b0 t5
  have z8 := m b0 rc
  have z9 := m b0 ra
  have z2' : R0 B D A0 * ν ^ 4 * (R0 B D A0 * ν ^ 4) ≤ R0 B D A0 ^ 2 * ν ^ 6 := by
    calc _ = R0 B D A0 ^ 2 * ν ^ 8 := by ring
      _ ≤ _ := by gcongr
  have res : -(CR B D M P A0 W * ν ^ 6 + 48 * A0 * Kr B D A0 (2 * W * B) * (|T| * ν ^ 3)) ≤
      -(ρ0 * Af) + ρ0 * ρ1 - ρ0 * Uc - ρ1 * Ae - ρ1 * Ua + X0 * Rj - X0 * rho L p A + X0 * rr L p A 0 ∅ {c, d} {c, d} + X0 * rr L p A 1 ∅ {a, b} {a, b} := by
    unfold CR
    linarith [(abs_le.1 z1).2, (abs_le.1 z2).1, (abs_le.1 z3).2, (abs_le.1 z4).2, (abs_le.1 z5).2, (abs_le.1 z6).1, (abs_le.1 z7).2, (abs_le.1 z8).1,
      (abs_le.1 z9).1]
  have amgm : 48 * A0 * Kr B D A0 (2 * W * B) * (|T| * ν ^ 3) ≤ T ^ 2 / 4 + (48 * A0 * Kr B D A0 (2 * W * B)) ^ 2 * ν ^ 6 := by
    have := sq_nonneg (|T| / 2 - 48 * A0 * Kr B D A0 (2 * W * B) * ν ^ 3)
    have e : |T| ^ 2 = T ^ 2 := sq_abs T
    linarith
  have hXsq : 1 ≤ X0 ^ 2 := one_le_pow₀ hX
  have g1 : T ^ 2 ≤ T ^ 2 * X0 ^ 2 := le_mul_of_one_le_right (sq_nonneg _) hXsq
  have g2 : 4 * T ^ 2 * K5 B D A0 * ν ≤ T ^ 2 / 2 := by
    have := mul_le_mul_of_nonneg_left q2 (sq_nonneg T); linarith
  have g3 : 2 * (K3 B D M P A0 * B ^ 2) * ω * ν ^ 5 ≤ c1 ^ 4 / 4 * ω * ν ^ 4 := by
    have := mul_le_mul_of_nonneg_left q3 (by positivity : 0 ≤ ω * ν ^ 4); linarith
  set sac := ∑ m, wL L a m * wL L c m * A (.inl m) (.inl m) ^ 2
  set sad := ∑ m, wL L a m * wL L d m * A (.inl m) (.inl m) ^ 2
  set sbc := ∑ m, wL L b m * wL L c m * A (.inl m) (.inl m) ^ 2
  set sbd := ∑ m, wL L b m * wL L d m * A (.inl m) (.inl m) ^ 2
  have pos : ∀ x y : V, 0 ≤ ∑ m, wL L x m * wL L y m * A (.inl m) (.inl m) ^ 2 := fun x y =>
    Finset.sum_nonneg fun m _ => mul_nonneg (mul_nonneg (h0 _ _) (h0 _ _)) (sq_nonneg _)
  have g5 : 0 ≤ c1 ^ 4 * ν ^ 4 * (sac + sad + (sbc + sbd)) :=
    mul_nonneg (by positivity) (add_nonneg (add_nonneg (pos _ _) (pos _ _)) (add_nonneg (pos _ _) (pos _ _)))
  have g4 : CT B D M P A0 W * ν ^ 6 ≤ c1 ^ 4 / 4 * ν ^ 4 * (ω + (sac + sad + (sbc + sbd))) := by
    calc CT B D M P A0 W * ν ^ 6 = c1 ^ 4 / 4 * ν ^ 4 * (4 * CT B D M P A0 W / c1 ^ 4 * ν ^ 2) := by field_simp
      _ ≤ c1 ^ 4 / 4 * ν ^ 4 * (wL L c a + sac + (wL L d a + sad) + (wL L c b + sbc + (wL L d b + sbd))) := by gcongr
      _ = _ := by rw [hω]; ring
  have g7 : c1 ^ 4 * ν ^ 4 * (wL L c a / 2 + sac) + c1 ^ 4 * ν ^ 4 * (wL L d a / 2 + sad) +
      (c1 ^ 4 * ν ^ 4 * (wL L c b / 2 + sbc) + c1 ^ 4 * ν ^ 4 * (wL L d b / 2 + sbd)) =
      c1 ^ 4 / 2 * ω * ν ^ 4 + c1 ^ 4 * ν ^ 4 * (sac + sad + (sbc + sbd)) := by rw [hω]; ring
  rw [g7] at t1
  have g6 : wL L c a + wL L d a + (wL L c b + wL L d b) = ω := by rw [hω]; ring
  rw [g6] at t3
  rw [key]
  unfold CT at g4
  linarith [(abs_le.1 t4).1, sq_nonneg T]

end Dense
