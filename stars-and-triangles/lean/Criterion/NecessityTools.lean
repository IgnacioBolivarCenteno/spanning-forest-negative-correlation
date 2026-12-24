import Criterion.TopCoefficient

/-! # Tools for the necessity of the criterion: complete graphs with equal weights, and large weights -/

namespace KGW.PS

set_option maxRecDepth 20000
set_option linter.all false

open Filter Topology

/-! ### Tables with equal weights -/

theorem Mm_gen (Z H P L : ℝ) (hP : P ≠ 0) :
    1 - 2*(H^2 * (Z / (P*P*P))) - (-(P^2 + Z*L) / (2*(P*P)))^2
      - 2*(H^2 * (Z / (P*P*P))) * (-(P^2 + Z*L) / (2*(P*P)))
    = (4*P^5 - 8*Z*H^2*P^2 - P*(P^2 + Z*L)^2 + 4*Z*H^2*(P^2 + Z*L)) / (4*P^5) := by
  field_simp
  ring

/-- The complete graph with equal weights `t` lies in the region. -/
theorem base_reg (t : ℝ) (ht : 0 < t) (hP : 0 < Ph (edAll t t t t t t (Ry 0 0 0 0 0 0 0 0))) :
    inv7 (edAll t t t t t t (Ry 0 0 0 0 0 0 0 0)) ∈ Reg := by
  obtain ⟨R, hR⟩ : ∃ R, R = edAll t t t t t t (Ry 0 0 0 0 0 0 0 0) := ⟨_, rfl⟩
  rw [← hR] at hP ⊢
  have mZ : Zt R = 1 + 6*t + 15*t^2 + 16*t^3 := by
    rw [hR]; simp only [Zt_eq, edAll, ed0, ed1, ed2, ed3, ed4, ed5, Ry, Matrix.cons_val]; ring
  have mP01 : P01 R = t + 7*t^2 + 16*t^3 := by
    rw [hR]; simp only [P01, edAll, ed0, ed1, ed2, ed3, ed4, ed5, Ry, Matrix.cons_val]; ring
  have mP02 : P02 R = t + 7*t^2 + 16*t^3 := by
    rw [hR]; simp only [P02, edAll, ed0, ed1, ed2, ed3, ed4, ed5, Ry, Matrix.cons_val]; ring
  have mP03 : P03 R = t + 7*t^2 + 16*t^3 := by
    rw [hR]; simp only [P03, edAll, ed0, ed1, ed2, ed3, ed4, ed5, Ry, Matrix.cons_val]; ring
  have mP12 : P12 R = t + 7*t^2 + 16*t^3 := by
    rw [hR]; simp only [P12, edAll, ed0, ed1, ed2, ed3, ed4, ed5, Ry, Matrix.cons_val]; ring
  have mP13 : P13 R = t + 7*t^2 + 16*t^3 := by
    rw [hR]; simp only [P13, edAll, ed0, ed1, ed2, ed3, ed4, ed5, Ry, Matrix.cons_val]; ring
  have mP23 : P23 R = t + 7*t^2 + 16*t^3 := by
    rw [hR]; simp only [P23, edAll, ed0, ed1, ed2, ed3, ed4, ed5, Ry, Matrix.cons_val]; ring
  have mH0 : H0 R = 3*t^2 + 16*t^3 := by
    rw [hR]; simp only [H0, edAll, ed0, ed1, ed2, ed3, ed4, ed5, Ry, Matrix.cons_val]; ring
  have mH1 : H1 R = 3*t^2 + 16*t^3 := by
    rw [hR]; simp only [H1, edAll, ed0, ed1, ed2, ed3, ed4, ed5, Ry, Matrix.cons_val]; ring
  have mH2 : H2 R = 3*t^2 + 16*t^3 := by
    rw [hR]; simp only [H2, edAll, ed0, ed1, ed2, ed3, ed4, ed5, Ry, Matrix.cons_val]; ring
  have mH3 : H3 R = 3*t^2 + 16*t^3 := by
    rw [hR]; simp only [H3, edAll, ed0, ed1, ed2, ed3, ed4, ed5, Ry, Matrix.cons_val]; ring
  have mL1 : L1 R = 16*t^3 - t^2 := by
    rw [hR]; simp only [L1, Wt, F1, F2, F3, edAll, ed0, ed1, ed2, ed3, ed4, ed5, Ry, Matrix.cons_val]; ring
  have mL2 : L2 R = 16*t^3 - t^2 := by
    rw [hR]; simp only [L2, Wt, F1, F2, F3, edAll, ed0, ed1, ed2, ed3, ed4, ed5, Ry, Matrix.cons_val]; ring
  have mL3 : L3 R = 16*t^3 - t^2 := by
    rw [hR]; simp only [L3, Wt, F1, F2, F3, edAll, ed0, ed1, ed2, ed3, ed4, ed5, Ry, Matrix.cons_val]; ring
  have hp : Pos R := by
    unfold Pos; rw [mZ, mP01, mP02, mP03, mP12, mP13, mP23]
    exact ⟨by positivity, by positivity, by positivity, by positivity, by positivity, by positivity,
      by positivity⟩
  have hO := (Ph_pos_iff R hp).1 hP
  have hZ0 : 0 < 1 + 6*t + 15*t^2 + 16*t^3 := by positivity
  have hP0 : 0 < t + 7*t^2 + 16*t^3 := by positivity
  have eh : ∀ Z H P : ℝ, 0 < Z → 0 < P → (hh Z H P P P)^2 = H^2 * (Z / (P*P*P)) := by
    intro Z H P hZ hP
    rw [hh, mul_pow, Real.sq_sqrt (by positivity)]
  have ec : ∀ d P : ℝ, 0 < P → cc d (P*P) (P*P) = -d / (2*(P*P)) := by
    intro d P hP
    rw [cc, Real.sqrt_mul_self (by positivity)]
  have v0 : inv7 R 0 = hh (1 + 6*t + 15*t^2 + 16*t^3) (3*t^2 + 16*t^3) (t + 7*t^2 + 16*t^3)
      (t + 7*t^2 + 16*t^3) (t + 7*t^2 + 16*t^3) := by
    change hh (Zt R) (H0 R) (P12 R) (P13 R) (P23 R) = _
    rw [mZ, mH0, mP12, mP13, mP23]
  have v3 : inv7 R 3 = hh (1 + 6*t + 15*t^2 + 16*t^3) (3*t^2 + 16*t^3) (t + 7*t^2 + 16*t^3)
      (t + 7*t^2 + 16*t^3) (t + 7*t^2 + 16*t^3) := by
    change hh (Zt R) (H3 R) (P01 R) (P02 R) (P12 R) = _
    rw [mZ, mH3, mP01, mP02, mP12]
  have v6 : inv7 R 6 = -((t + 7*t^2 + 16*t^3)^2 + (1 + 6*t + 15*t^2 + 16*t^3)*(16*t^3 - t^2))
      / (2*((t + 7*t^2 + 16*t^3)*(t + 7*t^2 + 16*t^3))) := by
    change cc (d3 R) (A1 R) (A2 R) = _
    rw [d3, A1, A2, A3, mZ, mL3, mP01, mP02, mP03, mP12, mP13, mP23, ec _ _ hP0]
    congr 2; ring
  have hq := eh _ (3*t^2 + 16*t^3) _ hZ0 hP0
  refine reg_of_chain _ ?_ ?_ hO
  · rw [v0, hq, ← mul_div_assoc, div_lt_one (by positivity), ← sub_pos]
    have : (t + 7*t^2 + 16*t^3)*(t + 7*t^2 + 16*t^3)*(t + 7*t^2 + 16*t^3)
        - (3*t^2 + 16*t^3)^2*(1 + 6*t + 15*t^2 + 16*t^3) = t^3*(48*t^3 + 45*t^2 + 12*t + 1) := by ring
    rw [this]; positivity
  · have e : Mm (inv7 R 0) (inv7 R 3) (inv7 R 6) = 1 - 2*(inv7 R 0)^2 - (inv7 R 6)^2
        - 2*(inv7 R 0)^2*(inv7 R 6) := by rw [v0, v3]; simp only [Mm]; ring
    rw [e, v0, v6, hq]
    rw [Mm_gen _ _ _ _ hP0.ne']
    have num : 4*(t + 7*t^2 + 16*t^3)^5 - 8*(1 + 6*t + 15*t^2 + 16*t^3)*(3*t^2 + 16*t^3)^2*(t + 7*t^2 + 16*t^3)^2
        - (t + 7*t^2 + 16*t^3)*((t + 7*t^2 + 16*t^3)^2 + (1 + 6*t + 15*t^2 + 16*t^3)*(16*t^3 - t^2))^2
        + 4*(1 + 6*t + 15*t^2 + 16*t^3)*(3*t^2 + 16*t^3)^2*((t + 7*t^2 + 16*t^3)^2 + (1 + 6*t + 15*t^2 + 16*t^3)*(16*t^3 - t^2))
        = 4*t^5*(2*t + 1)*(4*t + 1)*(16*t^2 + 11*t + 1) := by ring
    rw [num]; positivity

theorem Pos_of_le (t : ℝ) (h0 : 0 ≤ t) (S T : Table ℝ) (h : ∀ i, S i ≤ T i)
    (hS : Pos (edAll t t t t t t S)) : Pos (edAll t t t t t t T) :=
  Pos_mono (edAll_mono h0 h0 h0 h0 h0 h0 h) hS

/-- Marginals are positive at large equal weights. -/
theorem large_pos (M t : ℝ) (hM : 0 ≤ M) (ht : 2*M + 1 ≤ t) (y0 y1 y2 y3 y5 y6 y8 y9 : ℝ)
    (k0 : -M ≤ y0) (k1 : -M ≤ y1) (k2 : -M ≤ y2) (k3 : -M ≤ y3) (k5 : -M ≤ y5) (k6 : -M ≤ y6) (k8 : -M ≤ y8) (k9 : -M ≤ y9) :
    Pos (edAll t t t t t t (Ry y0 y1 y2 y3 y5 y6 y8 y9)) := by
  have h0 : 0 ≤ t := by linarith
  have hZ : 0 < 16*t^3 + 15*t^2 + 6*t + 1 - 24*t*M - 8*M := by
    obtain ⟨r, hr, rfl⟩ : ∃ r : ℝ, 0 ≤ r ∧ t = 2*M + 1 + r := ⟨t - (2*M+1), by linarith, by ring⟩
    ring_nf; positivity
  have hQ : 0 < 16*t^3 + 7*t^2 + t - 24*t*M - 4*M := by
    obtain ⟨r, hr, rfl⟩ : ∃ r : ℝ, 0 ≤ r ∧ t = 2*M + 1 + r := ⟨t - (2*M+1), by linarith, by ring⟩
    ring_nf; positivity
  have hle : ∀ i, Ry (-M) (-M) (-M) (-M) (-M) (-M) (-M) (-M) i ≤ Ry y0 y1 y2 y3 y5 y6 y8 y9 i := by
    intro i
    fin_cases i
    · exact k0
    · exact k1
    · exact k2
    · exact k3
    · exact le_refl (0:ℝ)
    · exact k5
    · exact k6
    · exact le_refl (0:ℝ)
    · exact k8
    · exact k9
    · exact le_refl (0:ℝ)
    · exact le_refl (0:ℝ)
    · exact le_refl (0:ℝ)
    · exact le_refl (0:ℝ)
    · exact le_refl (1:ℝ)
  have hP : Pos (edAll t t t t t t (Ry (-M) (-M) (-M) (-M) (-M) (-M) (-M) (-M))) := by
    refine ⟨lt_of_lt_of_eq hZ ?_, lt_of_lt_of_eq hQ ?_, lt_of_lt_of_eq hQ ?_, lt_of_lt_of_eq hQ ?_,
      lt_of_lt_of_eq hQ ?_, lt_of_lt_of_eq hQ ?_, lt_of_lt_of_eq hQ ?_⟩ <;>
      simp only [Zt_eq, P01, P02, P03, P12, P13, P23, edAll, ed0, ed1, ed2, ed3, ed4, ed5, Ry, Matrix.cons_val] <;>
      ring
  exact Pos_of_le t h0 _ _ hle hP

theorem Ry_of (U : Table ℝ) (h4 : U 4 = 0) (h7 : U 7 = 0) (h10 : U 10 = 0) (h11 : U 11 = 0)
    (h12 : U 12 = 0) (h13 : U 13 = 0) (h14 : U 14 = 1) :
    U = Ry (U 0) (U 1) (U 2) (U 3) (U 5) (U 6) (U 8) (U 9) := by
  funext k
  fin_cases k
  all_goals first | rfl | exact h4 | exact h7 | exact h10 | exact h11 | exact h12 | exact h13 | exact h14

theorem R0_eq (S : Table ℝ) (hS : S 14 = 1) :
    ∃ y0 y1 y2 y3 y5 y6 y8 y9 : ℝ, edAll (-S 4) (-S 7) (-S 11) (-S 10) (-S 12) (-S 13) S = Ry y0 y1 y2 y3 y5 y6 y8 y9 := by
  refine ⟨_, _, _, _, _, _, _, _, Ry_of _ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
  · simp only [edAll, ed0, ed1, ed2, ed3, ed4, ed5, Matrix.cons_val, hS]; ring
  · simp only [edAll, ed0, ed1, ed2, ed3, ed4, ed5, Matrix.cons_val, hS]; ring
  · simp only [edAll, ed0, ed1, ed2, ed3, ed4, ed5, Matrix.cons_val, hS]; ring
  · simp only [edAll, ed0, ed1, ed2, ed3, ed4, ed5, Matrix.cons_val, hS]; ring
  · simp only [edAll, ed0, ed1, ed2, ed3, ed4, ed5, Matrix.cons_val, hS]; ring
  · simp only [edAll, ed0, ed1, ed2, ed3, ed4, ed5, Matrix.cons_val, hS]; ring
  · simp only [edAll, ed0, ed1, ed2, ed3, ed4, ed5, Matrix.cons_val, hS]

attribute [local irreducible] ed0 ed1 ed2 ed3 ed4 ed5

theorem continuous_edAll_w {f0 f1 f2 f3 f4 f5 : ℝ → ℝ} {g : ℝ → Table ℝ} (c0 : Continuous f0)
    (c1 : Continuous f1) (c2 : Continuous f2) (c3 : Continuous f3) (c4 : Continuous f4)
    (c5 : Continuous f5) (cg : Continuous g) :
    Continuous (fun x => edAll (f0 x) (f1 x) (f2 x) (f3 x) (f4 x) (f5 x) (g x)) := by
  unfold edAll
  have d0 : Continuous (fun x => ed0 (f0 x) (g x)) := continuous_ed0.comp (c0.prodMk cg)
  have d1 : Continuous (fun x => ed1 (f1 x) (ed0 (f0 x) (g x))) := continuous_ed1.comp (c1.prodMk d0)
  have d2 : Continuous (fun x => ed2 (f2 x) (ed1 (f1 x) (ed0 (f0 x) (g x)))) :=
    continuous_ed2.comp (c2.prodMk d1)
  have d3 : Continuous (fun x => ed3 (f3 x) (ed2 (f2 x) (ed1 (f1 x) (ed0 (f0 x) (g x))))) :=
    continuous_ed3.comp (c3.prodMk d2)
  have d4 : Continuous (fun x => ed4 (f4 x) (ed3 (f3 x) (ed2 (f2 x) (ed1 (f1 x) (ed0 (f0 x) (g x)))))) :=
    continuous_ed4.comp (c4.prodMk d3)
  exact continuous_ed5.comp (c5.prodMk d4)

end KGW.PS
