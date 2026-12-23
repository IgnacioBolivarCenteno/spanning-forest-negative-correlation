import CoverFour.Graphs.TwoMasses

/-!
# The second order at mass zero

`T` is the table of `G - e - f` with terminals `c, d` (ends of `e`) and `a, b` (ends of `f`). The partition sums of `{c, d, g}`
with masses `α` at `a` and `β` at `b` are `fr T α β`. On the line `s (α, β)` the polynomial `A(0) Z² - 2 Z(0) Z A + Z(0) R` has no
terms of order 0 and 1 in `s`, and the inequality with masses makes it nonnegative, so its coefficient of `s²` is nonnegative.
-/

open ForestCorrelations Finset KGW KGW.PS
open scoped Classical

namespace CoverFour.TwoMasses
universe u v

/-- The coefficients of `1`, `α`, `β`, `α β` in the five partition sums. -/
def c0 (T : Three.Tab) : Fin 5 → ℝ :=
  ![T 5 + T 6 + T 7 + T 8 + T 9 + T 10 + T 11 + T 12 + T 13 + T 14, T 0 + T 1 + T 2 + T 3 + T 4, 0, 0, 0]
def ca (T : Three.Tab) : Fin 5 → ℝ :=
  ![T 11 + T 12 + T 13 + T 14, T 2 + T 3 + T 4, T 5 + T 6 + T 7, T 8 + T 9 + T 10, T 0 + T 1]
def cb (T : Three.Tab) : Fin 5 → ℝ :=
  ![T 7 + T 10 + T 13 + T 14, T 1 + T 3 + T 4, T 5 + T 8 + T 11, T 6 + T 9 + T 12, T 0 + T 2]
def cab (T : Three.Tab) : Fin 5 → ℝ :=
  ![T 14, T 4, T 7 + T 11, T 10 + T 12, T 1 + T 2 + T 6 + T 8]
def fr (T : Three.Tab) (α β : ℝ) (k : Fin 5) : ℝ := c0 T k + α * ca T k + β * (cb T k + α * cab T k)

section
variable {V : Type u} {E : Type v} (G : Network V E) (w : E → ℝ)
open Three Three.CorrelationAux

theorem tab0 (L : Finset E) (t : Fin 4 → V) (k : Fin 5) :
    massOn G w L (fun F => evQ (Conn G F (t 0) (t 1)) False False k) = c0 (tabOn G w L t) k := by
  have e : massOn G w L (fun F => evQ (Conn G F (t 0) (t 1)) False False k) =
      massOn G w L (fun F => (fun S : Finset (Fin 6) => evQ (0 ∈ S) False False k) (Full.bitsF G t F)) :=
    massOn_congr' G w L fun F _ => by simp [Full.mem_bitsF, USF.gp4]
  rw [e, massOn_bits G w L t (fun S => evQ (0 ∈ S) False False k), sum15]
  fin_cases k <;> simp [cls, evQ, c0]

theorem taba (L : Finset E) (t : Fin 4 → V) (k : Fin 5) :
    massOn G w L (fun F => evQ (Conn G F (t 0) (t 1)) (Conn G F (t 0) (t 2)) (Conn G F (t 1) (t 2)) k)
      = ca (tabOn G w L t) k := by
  have e : massOn G w L (fun F => evQ (Conn G F (t 0) (t 1)) (Conn G F (t 0) (t 2)) (Conn G F (t 1) (t 2)) k) =
      massOn G w L (fun F => (fun S : Finset (Fin 6) => evQ (0 ∈ S) (2 ∈ S) (4 ∈ S) k) (Full.bitsF G t F)) :=
    massOn_congr' G w L fun F _ => by simp [Full.mem_bitsF, USF.gp4]
  rw [e, massOn_bits G w L t (fun S => evQ (0 ∈ S) (2 ∈ S) (4 ∈ S) k), sum15]
  fin_cases k <;> simp [cls, evQ, ca]

theorem tabb (L : Finset E) (t : Fin 4 → V) (k : Fin 5) :
    massOn G w L (fun F => evQ (Conn G F (t 0) (t 1)) (Conn G F (t 0) (t 3)) (Conn G F (t 1) (t 3)) k)
      = cb (tabOn G w L t) k := by
  have e : massOn G w L (fun F => evQ (Conn G F (t 0) (t 1)) (Conn G F (t 0) (t 3)) (Conn G F (t 1) (t 3)) k) =
      massOn G w L (fun F => (fun S : Finset (Fin 6) => evQ (0 ∈ S) (3 ∈ S) (5 ∈ S) k) (Full.bitsF G t F)) :=
    massOn_congr' G w L fun F _ => by simp [Full.mem_bitsF, USF.gp4]
  rw [e, massOn_bits G w L t (fun S => evQ (0 ∈ S) (3 ∈ S) (5 ∈ S) k), sum15]
  fin_cases k <;> simp [cls, evQ, cb]

theorem tabab (L : Finset E) (t : Fin 4 → V) (k : Fin 5) :
    massOn G w L (fun F => ¬ Conn G F (t 2) (t 3) ∧ evQ (Conn G F (t 0) (t 1) ∨ (Conn G F (t 0) (t 3) ∧
      Conn G F (t 1) (t 2)) ∨ (Conn G F (t 0) (t 2) ∧ Conn G F (t 1) (t 3))) (Conn G F (t 0) (t 2) ∨ Conn G F (t 0) (t 3))
      (Conn G F (t 1) (t 2) ∨ Conn G F (t 1) (t 3)) k) = cab (tabOn G w L t) k := by
  have e : massOn G w L (fun F => ¬ Conn G F (t 2) (t 3) ∧ evQ (Conn G F (t 0) (t 1) ∨ (Conn G F (t 0) (t 3) ∧
      Conn G F (t 1) (t 2)) ∨ (Conn G F (t 0) (t 2) ∧ Conn G F (t 1) (t 3))) (Conn G F (t 0) (t 2) ∨ Conn G F (t 0) (t 3))
      (Conn G F (t 1) (t 2) ∨ Conn G F (t 1) (t 3)) k) =
      massOn G w L (fun F => (fun S : Finset (Fin 6) => 1 ∉ S ∧ evQ (0 ∈ S ∨ (3 ∈ S ∧ 4 ∈ S) ∨ (2 ∈ S ∧ 5 ∈ S))
        (2 ∈ S ∨ 3 ∈ S) (4 ∈ S ∨ 5 ∈ S) k) (Full.bitsF G t F)) :=
    massOn_congr' G w L fun F _ => by simp [Full.mem_bitsF, USF.gp4]
  rw [e, massOn_bits G w L t (fun S => 1 ∉ S ∧ evQ (0 ∈ S ∨ (3 ∈ S ∧ 4 ∈ S) ∨ (2 ∈ S ∧ 5 ∈ S))
        (2 ∈ S ∨ 3 ∈ S) (4 ∈ S ∨ 5 ∈ S) k), sum15]
  fin_cases k <;> simp [cls, evQ, cab]

theorem PG_fr [Fintype V] [Fintype E] (t : Fin 4 → V) (h : t 2 ≠ t 3) (α β : ℝ) :
    PG G w (t 0) (t 1) (two (t 2) (t 3) α β) = fr (tabOn G w univ t) α β := by
  funext k
  rw [PG_two G w _ _ _ _ h, tab0, taba, tabb, tabab]; rfl
end

/-! ## Algebra -/

theorem second_order {q c d : ℝ} (h : ∀ s : ℝ, 0 ≤ s ^ 2 * (q + s * c + s ^ 2 * d)) : 0 ≤ q := by
  have hc : Continuous fun s : ℝ => q + s * c + s ^ 2 * d := by fun_prop
  have h2 := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have h3 := ge_of_tendsto h2 (Filter.eventually_of_mem self_mem_nhdsWithin fun s (hs : (0:ℝ) < s) =>
    nonneg_of_mul_nonneg_right (h s) (by positivity : (0:ℝ) < s ^ 2))
  simpa using h3

/-- `A₀ (A₀ Z² - 2 Z₀ Z B + Z₀ R)` is a square plus `Z₀ (A₀ R - Z₀ B²)`. -/
theorem h_nonneg {Z₀ A₀ Z B R : ℝ} (hZ : 0 < Z₀) (hA : 0 < A₀) (h : Z₀ * B ^ 2 ≤ A₀ * R) :
    0 ≤ A₀ * Z ^ 2 - 2 * Z₀ * Z * B + Z₀ * R := by
  have h1 : 0 ≤ A₀ * (A₀ * Z ^ 2 - 2 * Z₀ * Z * B + Z₀ * R) := by
    have : A₀ * (A₀ * Z ^ 2 - 2 * Z₀ * Z * B + Z₀ * R) = (A₀ * Z - Z₀ * B) ^ 2 + Z₀ * (A₀ * R - Z₀ * B ^ 2) := by ring
    rw [this]
    have := mul_nonneg hZ.le (sub_nonneg.2 h)
    positivity
  exact nonneg_of_mul_nonneg_right h1 hA

/-- The expansion in `s`; `l` and `q` are the coefficients of order 1 and 2 of the partition sums, `σ = α + β`. -/
theorem expand (Z₀ A₀ σ l₁ l₂ l₃ l₄ q₀ q₁ q₂ q₃ q₄ : ℝ) (h14 : l₁ = σ * A₀ - l₄) (p : ℝ → Fin 5 → ℝ)
    (h0 : ∀ s, p s 0 = Z₀ - A₀ + s * (σ * Z₀ - σ * A₀ - l₂ - l₃) + s ^ 2 * q₀)
    (h1 : ∀ s, p s 1 = A₀ + s * l₁ + s ^ 2 * q₁) (h2 : ∀ s, p s 2 = s * l₂ + s ^ 2 * q₂)
    (h3 : ∀ s, p s 3 = s * l₃ + s ^ 2 * q₃) (h4 : ∀ s, p s 4 = s * l₄ + s ^ 2 * q₄) :
    ∃ c d : ℝ, ∀ s, A₀ * Zf (p s) ^ 2 - 2 * Z₀ * Zf (p s) * p s 1 + Z₀ * Rf (p s) = s ^ 2 *
      (Z₀ * ((l₂ + l₄) * (l₃ + l₄) + A₀ * (q₀ + q₁ + q₂ + q₃ + q₄) - Z₀ * (q₁ + q₄)) + s * c + s ^ 2 * d) := by
  subst h14
  refine ⟨2 * A₀ * σ * Z₀ * (q₀ + q₁ + q₂ + q₃ + q₄) - 2 * Z₀ * ((q₀ + q₁ + q₂ + q₃ + q₄) * (σ * A₀ - l₄) + σ * Z₀ * q₁)
      + Z₀ * ((σ * A₀ - l₄) * (q₀ + q₁ + q₂ + q₃) + q₁ * (σ * Z₀ - l₄) + l₂ * q₃ + q₂ * l₃
        - q₀ * l₄ - (σ * Z₀ - σ * A₀ - l₂ - l₃) * q₄),
    A₀ * (q₀ + q₁ + q₂ + q₃ + q₄) ^ 2 - 2 * Z₀ * (q₀ + q₁ + q₂ + q₃ + q₄) * q₁
      + Z₀ * (q₁ * (q₀ + q₁ + q₂ + q₃) + q₂ * q₃ - q₀ * q₄), fun s => ?_⟩
  simp only [Zf, Rf, h0, h1, h2, h3, h4]
  ring

/-- A nonnegative quadratic form with product `u v` of the outer coefficients, `u = x y`, `v = z t`. -/
theorem cross_le {x y z t N : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (ht : 0 ≤ t)
    (h : ∀ α β : ℝ, 0 ≤ α ^ 2 * (x * y) + β ^ 2 * (z * t) + α * β * N) : N ≤ x * t + z * y := by
  have hd : N ^ 2 ≤ 4 * ((x * y) * (z * t)) := by
    have h1 := discrim_le_zero (a := x * y) (b := N) (c := z * t) fun α => by have := h α 1; nlinarith [this]
    unfold discrim at h1; linarith
  have h2 : N ^ 2 ≤ (x * t + z * y) ^ 2 := by nlinarith [sq_nonneg (x * t - z * y)]
  exact le_of_sq_le_sq h2 (by positivity) 

theorem table_nc {T : Three.Tab} (hT : Nn T) (h : ∀ α β : ℝ, Fd (c0 T) (fr T α β)) :
    Zt T * (T 14 + T 7 + T 11 + T 10 + T 12) ≤ (Zt T - P01 T) * (Zt T - P23 T) := by
  have n := hT.1
  have hZ : 0 < Zt T := Zt_pos hT
  have hA : 0 ≤ P01 T := by unfold P01; linarith [n 0, n 1, n 2, n 3, n 4]
  have eZ : Zf (c0 T) = Zt T := by simp [Zf, c0, Zt_eq]; ring
  have eA : c0 T 1 = P01 T := by simp [c0, P01]
  rcases hA.eq_or_lt with h0 | hA
  · rw [← h0, sub_zero]
    refine mul_le_mul_of_nonneg_left ?_ hZ.le
    rw [Zt_eq]; unfold P23
    linarith [n 1, n 2, n 4, n 6, n 8]
  · have key : ∀ α β : ℝ, 0 ≤ α ^ 2 * (P02 T * P12 T) + β ^ 2 * (P03 T * P13 T) + α * β *
        (P02 T * P13 T + P03 T * P12 T - ((Zt T - P01 T) * (Zt T - P23 T) - Zt T * (T 14 + T 7 + T 11 + T 10 + T 12))) := by
      intro α β
      have h1 : 0 ≤ Zt T * ((α * P02 T + β * P03 T) * (α * P12 T + β * P13 T) + P01 T * (α * β * (Zt T - P23 T))
          - Zt T * (α * β * (Zt T - P23 T - (T 14 + T 7 + T 11 + T 10 + T 12)))) := by
        have hs : ∀ s : ℝ, 0 ≤ P01 T * Zf (fr T (s * α) (s * β)) ^ 2 - 2 * Zt T * Zf (fr T (s * α) (s * β)) *
            fr T (s * α) (s * β) 1 + Zt T * Rf (fr T (s * α) (s * β)) := fun s => by
          have := h (s * α) (s * β)
          unfold Fd at this
          rw [eZ, eA] at this
          exact h_nonneg hZ hA this
        have hx : ∃ c d : ℝ, ∀ s : ℝ, P01 T * Zf (fr T (s * α) (s * β)) ^ 2 - 2 * Zt T * Zf (fr T (s * α) (s * β)) *
            fr T (s * α) (s * β) 1 + Zt T * Rf (fr T (s * α) (s * β)) = s ^ 2 * (Zt T * ((α * P02 T + β * P03 T) *
            (α * P12 T + β * P13 T) + P01 T * (α * β * (Zt T - P23 T))
          - Zt T * (α * β * (Zt T - P23 T - (T 14 + T 7 + T 11 + T 10 + T 12)))) + s * c + s ^ 2 * d) := by
          obtain ⟨c, d, hx⟩ := expand (Zt T) (P01 T) (α + β) (α * ca T 1 + β * cb T 1) (α * ca T 2 + β * cb T 2)
            (α * ca T 3 + β * cb T 3) (α * ca T 4 + β * cb T 4) (α * β * cab T 0) (α * β * cab T 1) (α * β * cab T 2)
            (α * β * cab T 3) (α * β * cab T 4) (by simp [ca, cb, P01]; ring) (fun s => fr T (s * α) (s * β))
            (fun s => by simp [fr, c0, ca, cb, cab, P01, Zt_eq]; ring) (fun s => by simp [fr, c0, ca, cb, cab, P01]; ring)
            (fun s => by simp [fr, c0]; ring) (fun s => by simp [fr, c0]; ring) (fun s => by simp [fr, c0]; ring)
          refine ⟨c, d, fun s => (hx s).trans ?_⟩
          have e1 : α * ca T 2 + β * cb T 2 + (α * ca T 4 + β * cb T 4) = α * P02 T + β * P03 T := by
            simp [ca, cb, P02, P03]; ring
          have e2 : α * ca T 3 + β * cb T 3 + (α * ca T 4 + β * cb T 4) = α * P12 T + β * P13 T := by
            simp [ca, cb, P12, P13]; ring
          have e3 : α * β * cab T 0 + α * β * cab T 1 + α * β * cab T 2 + α * β * cab T 3 + α * β * cab T 4
              = α * β * (Zt T - P23 T) := by
            simp [cab, P23, Zt_eq]; ring
          have e4 : α * β * cab T 1 + α * β * cab T 4 = α * β * (Zt T - P23 T - (T 14 + T 7 + T 11 + T 10 + T 12)) := by
            simp [cab, P23, Zt_eq]; ring
          rw [e1, e2, e3, e4]
        obtain ⟨c, d, hx⟩ := hx
        exact second_order (c := c) (d := d) fun s => by rw [← hx]; exact hs s
      have h2 := nonneg_of_mul_nonneg_right h1 hZ
      linarith [h2]
    have hn : ∀ {x y : ℝ}, 0 ≤ x → 0 ≤ y → 0 ≤ x + y := add_nonneg
    have p02 : 0 ≤ P02 T := by unfold P02; linarith [n 0, n 1, n 5, n 6, n 7]
    have p03 : 0 ≤ P03 T := by unfold P03; linarith [n 0, n 2, n 5, n 8, n 11]
    have p12 : 0 ≤ P12 T := by unfold P12; linarith [n 0, n 1, n 8, n 9, n 10]
    have p13 : 0 ≤ P13 T := by unfold P13; linarith [n 0, n 2, n 6, n 9, n 12]
    have := cross_le p02 p12 p03 p13 key
    linarith

end CoverFour.TwoMasses
