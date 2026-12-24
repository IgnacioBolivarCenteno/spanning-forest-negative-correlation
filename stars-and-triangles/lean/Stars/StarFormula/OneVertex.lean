import Stars.Statements
import ThreeVertices.TableProduct

/-!
# One inner vertex is a mean of bundles, for every table

The coefficients in `partB` and `partC` were written by a program; Lean checks the identity.
-/

open KGW
namespace Stars

set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

theorem mean_cross {p : Fin 4 → ℝ} (hp : ∀ i, 0 ≤ p i) (a c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 : ℝ) :
    (mean p fun n => a + c0 * (n 1 * n 3) + c1 * (n 1 * n 2) + c2 * (n 0 * n 3) + c3 * (n 0 * n 2) + c4 * (n 1 ^ 2
      * n 3 ^ 2) + c5 * (n 1 ^ 2 * n 2 * n 3) + c6 * (n 1 ^ 2 * n 2 ^ 2) + c7 * (n 0 * n 1 * n 3 ^ 2) + c8 * (n 0 *
      n 1 * n 2 * n 3) + c9 * (n 0 * n 1 * n 2 ^ 2) + c10 * (n 0 ^ 2 * n 3 ^ 2) + c11 * (n 0 ^ 2 * n 2 * n 3) + c12
      * (n 0 ^ 2 * n 2 ^ 2)) =
      a + c0 * (p 1 * p 3) + c1 * (p 1 * p 2) + c2 * (p 0 * p 3) + c3 * (p 0 * p 2) + c4 * ((p 1 ^ 2 + p 1) * (p 3
      ^ 2 + p 3)) + c5 * ((p 1 ^ 2 + p 1) * p 2 * p 3) + c6 * ((p 1 ^ 2 + p 1) * (p 2 ^ 2 + p 2)) + c7 * (p 0 * p 1
      * (p 3 ^ 2 + p 3)) + c8 * (p 0 * p 1 * p 2 * p 3) + c9 * (p 0 * p 1 * (p 2 ^ 2 + p 2)) + c10 * ((p 0 ^ 2 + p
      0) * (p 3 ^ 2 + p 3)) + c11 * ((p 0 ^ 2 + p 0) * p 2 * p 3) + c12 * ((p 0 ^ 2 + p 0) * (p 2 ^ 2 + p 2)) := by
  have h0 : 1 + p 0 ≠ 0 := by have := hp 0; positivity
  have h1 : 1 + p 1 ≠ 0 := by have := hp 1; positivity
  have h2 : 1 + p 2 ≠ 0 := by have := hp 2; positivity
  have h3 : 1 + p 3 ≠ 0 := by have := hp 3; positivity
  simp only [mean, mean1, Matrix.cons_val]
  field_simp
  ring

/-- `QE` at a shifted bundle, sorted by the marks. -/
theorem QE_cross (E n : Fin 4 → ℝ) (T : Three.Tab) (d : ℝ) : QE (fun i => E i + d * cross n i) T =
    QE E T
      + d ^ 1 * (2 * E 0 * E 0 * E 3 * T 14 * T 14 + 2 * E 0 * E 0 * T 12 * T 14 - 2 * E 0 * E 1 * E 2 * T 14 * T
      14 - 2 * E 0 * E 1 * T 10 * T 14 - 2 * E 0 * E 2 * T 11 * T 14 + 4 * E 0 * E 3 * T 7 * T 14 - 2 * E 0 * T 3 *
      T 14 + 2 * E 0 * T 4 * T 13 + 2 * E 0 * T 6 * T 14 + 2 * E 0 * T 7 * T 12 - 2 * E 0 * T 10 * T 11 - 2 * E 1 *
      E 2 * T 7 * T 14 - 2 * E 1 * T 1 * T 14 - 2 * E 1 * T 3 * T 14 + 2 * E 1 * T 4 * T 7 + 2 * E 1 * T 4 * T 10 +
      2 * E 1 * T 4 * T 13 - 2 * E 2 * T 3 * T 14 + 2 * E 2 * T 4 * T 13 - 2 * E 2 * T 5 * T 14 + 2 * E 2 * T 7 * T
      13 + 2 * E 2 * T 11 * T 13 - 2 * E 3 * T 1 * T 14 - 2 * E 3 * T 3 * T 14 + 2 * E 3 * T 4 * T 7 + 2 * E 3 * T
      4 * T 10 + 2 * E 3 * T 4 * T 13 - 2 * E 3 * T 5 * T 14 + 2 * E 3 * T 7 * T 7 + 2 * E 3 * T 7 * T 10 + 2 * E 3
      * T 7 * T 11 + 2 * E 3 * T 7 * T 13 + 2 * E 3 * T 7 * T 14 - 2 * E 3 * T 8 * T 14 + 2 * E 3 * T 10 * T 11 + 2
      * E 3 * T 11 * T 13 - T 0 * T 14 - T 1 * T 11 - T 1 * T 12 + T 1 * T 13 + T 2 * T 7 + T 2 * T 10 + T 2 * T 13
      - T 3 * T 7 - T 3 * T 10 - T 3 * T 11 - T 3 * T 12 - T 3 * T 14 + T 4 * T 5 + T 4 * T 6 + T 4 * T 8 + T 4 * T
      9 + T 4 * T 13 - T 5 * T 10 - T 5 * T 12 + 2 * T 6 * T 7 + T 6 * T 10 + T 6 * T 11 + T 6 * T 13 + T 6 * T 14
      + T 7 * T 8 + T 7 * T 9 + T 7 * T 12 - T 8 * T 12 + T 8 * T 13 + T 8 * T 14 + T 9 * T 11 - T 10 * T 11) * (n
      1 * n 3)
      + d ^ 1 * (- 2 * E 0 * E 1 * E 3 * T 14 * T 14 - 2 * E 0 * E 1 * T 12 * T 14 - 2 * E 0 * E 3 * T 11 * T 14 -
      2 * E 0 * T 2 * T 14 - 2 * E 0 * T 3 * T 14 + 2 * E 0 * T 4 * T 11 + 2 * E 0 * T 4 * T 12 + 2 * E 0 * T 4 * T
      13 + 2 * E 1 * E 1 * E 2 * T 14 * T 14 + 2 * E 1 * E 1 * T 10 * T 14 + 4 * E 1 * E 2 * T 11 * T 14 - 2 * E 1
      * E 3 * T 7 * T 14 - 2 * E 1 * T 3 * T 14 + 2 * E 1 * T 4 * T 13 - 2 * E 1 * T 7 * T 12 + 2 * E 1 * T 8 * T
      14 + 2 * E 1 * T 10 * T 11 - 2 * E 2 * T 2 * T 14 - 2 * E 2 * T 3 * T 14 + 2 * E 2 * T 4 * T 11 + 2 * E 2 * T
      4 * T 12 + 2 * E 2 * T 4 * T 13 - 2 * E 2 * T 5 * T 14 - 2 * E 2 * T 6 * T 14 + 2 * E 2 * T 7 * T 11 + 2 * E
      2 * T 7 * T 12 + 2 * E 2 * T 7 * T 13 + 2 * E 2 * T 11 * T 11 + 2 * E 2 * T 11 * T 12 + 2 * E 2 * T 11 * T 13
      + 2 * E 2 * T 11 * T 14 - 2 * E 3 * T 3 * T 14 + 2 * E 3 * T 4 * T 13 - 2 * E 3 * T 5 * T 14 + 2 * E 3 * T 7
      * T 13 + 2 * E 3 * T 11 * T 13 - T 0 * T 14 + T 1 * T 11 + T 1 * T 12 + T 1 * T 13 - T 2 * T 7 - T 2 * T 10 +
      T 2 * T 13 - T 3 * T 7 - T 3 * T 10 - T 3 * T 11 - T 3 * T 12 - T 3 * T 14 + T 4 * T 5 + T 4 * T 6 + T 4 * T
      8 + T 4 * T 9 + T 4 * T 13 - T 5 * T 10 - T 5 * T 12 - T 6 * T 10 + T 6 * T 11 + T 6 * T 13 + T 6 * T 14 + T
      7 * T 8 + T 7 * T 9 - T 7 * T 12 + 2 * T 8 * T 11 + T 8 * T 12 + T 8 * T 13 + T 8 * T 14 + T 9 * T 11 + T 10
      * T 11) * (n 1 * n 2)
      + d ^ 1 * (- 2 * E 0 * E 2 * E 3 * T 14 * T 14 - 2 * E 0 * E 2 * T 12 * T 14 - 2 * E 0 * E 3 * T 10 * T 14 -
      2 * E 0 * T 3 * T 14 + 2 * E 0 * T 4 * T 13 - 2 * E 0 * T 9 * T 14 + 2 * E 0 * T 10 * T 13 + 2 * E 0 * T 12 *
      T 13 + 2 * E 1 * E 2 * E 2 * T 14 * T 14 + 4 * E 1 * E 2 * T 10 * T 14 - 2 * E 1 * T 1 * T 14 - 2 * E 1 * T 3
      * T 14 + 2 * E 1 * T 4 * T 7 + 2 * E 1 * T 4 * T 10 + 2 * E 1 * T 4 * T 13 - 2 * E 1 * T 6 * T 14 + 2 * E 1 *
      T 7 * T 10 + 2 * E 1 * T 7 * T 12 - 2 * E 1 * T 9 * T 14 + 2 * E 1 * T 10 * T 10 + 2 * E 1 * T 10 * T 12 + 2
      * E 1 * T 10 * T 13 + 2 * E 1 * T 10 * T 14 + 2 * E 1 * T 12 * T 13 + 2 * E 2 * E 2 * T 11 * T 14 - 2 * E 2 *
      E 3 * T 7 * T 14 - 2 * E 2 * T 3 * T 14 + 2 * E 2 * T 4 * T 13 - 2 * E 2 * T 7 * T 12 + 2 * E 2 * T 8 * T 14
      + 2 * E 2 * T 10 * T 11 - 2 * E 3 * T 1 * T 14 - 2 * E 3 * T 3 * T 14 + 2 * E 3 * T 4 * T 7 + 2 * E 3 * T 4 *
      T 10 + 2 * E 3 * T 4 * T 13 - T 0 * T 14 - T 1 * T 11 - T 1 * T 12 + T 1 * T 13 + T 2 * T 7 + T 2 * T 10 + T
      2 * T 13 - T 3 * T 7 - T 3 * T 10 - T 3 * T 11 - T 3 * T 12 - T 3 * T 14 + T 4 * T 5 + T 4 * T 6 + T 4 * T 8
      + T 4 * T 9 + T 4 * T 13 + T 5 * T 10 + T 5 * T 12 + T 6 * T 10 - T 6 * T 11 + T 6 * T 13 + T 6 * T 14 + T 7
      * T 8 - T 7 * T 9 - T 7 * T 12 + 2 * T 8 * T 10 + T 8 * T 12 + T 8 * T 13 + T 8 * T 14 - T 9 * T 11 + T 10 *
      T 11) * (n 0 * n 3)
      + d ^ 1 * (2 * E 0 * E 3 * E 3 * T 14 * T 14 + 4 * E 0 * E 3 * T 12 * T 14 - 2 * E 0 * T 2 * T 14 - 2 * E 0 *
      T 3 * T 14 + 2 * E 0 * T 4 * T 11 + 2 * E 0 * T 4 * T 12 + 2 * E 0 * T 4 * T 13 - 2 * E 0 * T 8 * T 14 - 2 *
      E 0 * T 9 * T 14 + 2 * E 0 * T 10 * T 11 + 2 * E 0 * T 10 * T 12 + 2 * E 0 * T 10 * T 13 + 2 * E 0 * T 11 * T
      12 + 2 * E 0 * T 12 * T 12 + 2 * E 0 * T 12 * T 13 + 2 * E 0 * T 12 * T 14 - 2 * E 1 * E 2 * E 3 * T 14 * T
      14 - 2 * E 1 * E 2 * T 12 * T 14 - 2 * E 1 * E 3 * T 10 * T 14 - 2 * E 1 * T 3 * T 14 + 2 * E 1 * T 4 * T 13
      - 2 * E 1 * T 9 * T 14 + 2 * E 1 * T 10 * T 13 + 2 * E 1 * T 12 * T 13 - 2 * E 2 * E 3 * T 11 * T 14 - 2 * E
      2 * T 2 * T 14 - 2 * E 2 * T 3 * T 14 + 2 * E 2 * T 4 * T 11 + 2 * E 2 * T 4 * T 12 + 2 * E 2 * T 4 * T 13 +
      2 * E 3 * E 3 * T 7 * T 14 - 2 * E 3 * T 3 * T 14 + 2 * E 3 * T 4 * T 13 + 2 * E 3 * T 6 * T 14 + 2 * E 3 * T
      7 * T 12 - 2 * E 3 * T 10 * T 11 - T 0 * T 14 + T 1 * T 11 + T 1 * T 12 + T 1 * T 13 - T 2 * T 7 - T 2 * T 10
      + T 2 * T 13 - T 3 * T 7 - T 3 * T 10 - T 3 * T 11 - T 3 * T 12 - T 3 * T 14 + T 4 * T 5 + T 4 * T 6 + T 4 *
      T 8 + T 4 * T 9 + T 4 * T 13 + T 5 * T 10 + T 5 * T 12 + T 6 * T 10 + T 6 * T 11 + 2 * T 6 * T 12 + T 6 * T
      13 + T 6 * T 14 - T 7 * T 8 - T 7 * T 9 + T 7 * T 12 + T 8 * T 12 + T 8 * T 13 + T 8 * T 14 - T 9 * T 11 - T
      10 * T 11) * (n 0 * n 2)
      + d ^ 2 * (E 0 * E 0 * T 14 * T 14 + 2 * E 0 * T 7 * T 14 - T 1 * T 14 - T 3 * T 14 + T 4 * T 7 + T 4 * T 10
      + T 4 * T 13 - T 5 * T 14 + T 7 * T 7 + T 7 * T 10 + T 7 * T 11 + T 7 * T 13 + T 7 * T 14 - T 8 * T 14 + T 10
      * T 11 + T 11 * T 13) * (n 1 ^ 2 * n 3 ^ 2)
      + d ^ 2 * (- 2 * E 0 * E 1 * T 14 * T 14 - 2 * E 0 * T 11 * T 14 - 2 * E 1 * T 7 * T 14 - 2 * T 3 * T 14 + 2
      * T 4 * T 13 - 2 * T 5 * T 14 + 2 * T 7 * T 13 + 2 * T 11 * T 13) * (n 1 ^ 2 * n 2 * n 3)
      + d ^ 2 * (E 1 * E 1 * T 14 * T 14 + 2 * E 1 * T 11 * T 14 - T 2 * T 14 - T 3 * T 14 + T 4 * T 11 + T 4 * T
      12 + T 4 * T 13 - T 5 * T 14 - T 6 * T 14 + T 7 * T 11 + T 7 * T 12 + T 7 * T 13 + T 11 * T 11 + T 11 * T 12
      + T 11 * T 13 + T 11 * T 14) * (n 1 ^ 2 * n 2 ^ 2)
      + d ^ 2 * (- 2 * E 0 * E 2 * T 14 * T 14 - 2 * E 0 * T 10 * T 14 - 2 * E 2 * T 7 * T 14 - 2 * T 1 * T 14 - 2
      * T 3 * T 14 + 2 * T 4 * T 7 + 2 * T 4 * T 10 + 2 * T 4 * T 13) * (n 0 * n 1 * n 3 ^ 2)
      + d ^ 2 * (2 * E 0 * E 3 * T 14 * T 14 + 2 * E 0 * T 12 * T 14 + 2 * E 1 * E 2 * T 14 * T 14 + 2 * E 1 * T 10
      * T 14 + 2 * E 2 * T 11 * T 14 + 2 * E 3 * T 7 * T 14 - 4 * T 3 * T 14 + 4 * T 4 * T 13 + 2 * T 6 * T 14 + 2
      * T 8 * T 14) * (n 0 * n 1 * n 2 * n 3)
      + d ^ 2 * (- 2 * E 1 * E 3 * T 14 * T 14 - 2 * E 1 * T 12 * T 14 - 2 * E 3 * T 11 * T 14 - 2 * T 2 * T 14 - 2
      * T 3 * T 14 + 2 * T 4 * T 11 + 2 * T 4 * T 12 + 2 * T 4 * T 13) * (n 0 * n 1 * n 2 ^ 2)
      + d ^ 2 * (E 2 * E 2 * T 14 * T 14 + 2 * E 2 * T 10 * T 14 - T 1 * T 14 - T 3 * T 14 + T 4 * T 7 + T 4 * T 10
      + T 4 * T 13 - T 6 * T 14 + T 7 * T 10 + T 7 * T 12 - T 9 * T 14 + T 10 * T 10 + T 10 * T 12 + T 10 * T 13 +
      T 10 * T 14 + T 12 * T 13) * (n 0 ^ 2 * n 3 ^ 2)
      + d ^ 2 * (- 2 * E 2 * E 3 * T 14 * T 14 - 2 * E 2 * T 12 * T 14 - 2 * E 3 * T 10 * T 14 - 2 * T 3 * T 14 + 2
      * T 4 * T 13 - 2 * T 9 * T 14 + 2 * T 10 * T 13 + 2 * T 12 * T 13) * (n 0 ^ 2 * n 2 * n 3)
      + d ^ 2 * (E 3 * E 3 * T 14 * T 14 + 2 * E 3 * T 12 * T 14 - T 2 * T 14 - T 3 * T 14 + T 4 * T 11 + T 4 * T
      12 + T 4 * T 13 - T 8 * T 14 - T 9 * T 14 + T 10 * T 11 + T 10 * T 12 + T 10 * T 13 + T 11 * T 12 + T 12 * T
      12 + T 12 * T 13 + T 12 * T 14) * (n 0 ^ 2 * n 2 ^ 2) := by
  simp only [QE, det4, cross, Matrix.cons_val]
  ring

/-- Part of the mean with one factor `1 / (1 + tot p)`. -/
def partB (E p : Fin 4 → ℝ) (T : Three.Tab) : ℝ :=
  (2 * E 0 * E 0 * E 3 * T 14 * T 14 + 2 * E 0 * E 0 * T 12 * T 14 - 2 * E 0 * E 1 * E 2 * T 14 * T 14 - 2 * E 0 *
      E 1 * T 10 * T 14 - 2 * E 0 * E 2 * T 11 * T 14 + 4 * E 0 * E 3 * T 7 * T 14 - 2 * E 0 * T 3 * T 14 + 2 * E 0
      * T 4 * T 13 + 2 * E 0 * T 6 * T 14 + 2 * E 0 * T 7 * T 12 - 2 * E 0 * T 10 * T 11 - 2 * E 1 * E 2 * T 7 * T
      14 - 2 * E 1 * T 1 * T 14 - 2 * E 1 * T 3 * T 14 + 2 * E 1 * T 4 * T 7 + 2 * E 1 * T 4 * T 10 + 2 * E 1 * T 4
      * T 13 - 2 * E 2 * T 3 * T 14 + 2 * E 2 * T 4 * T 13 - 2 * E 2 * T 5 * T 14 + 2 * E 2 * T 7 * T 13 + 2 * E 2
      * T 11 * T 13 - 2 * E 3 * T 1 * T 14 - 2 * E 3 * T 3 * T 14 + 2 * E 3 * T 4 * T 7 + 2 * E 3 * T 4 * T 10 + 2
      * E 3 * T 4 * T 13 - 2 * E 3 * T 5 * T 14 + 2 * E 3 * T 7 * T 7 + 2 * E 3 * T 7 * T 10 + 2 * E 3 * T 7 * T 11
      + 2 * E 3 * T 7 * T 13 + 2 * E 3 * T 7 * T 14 - 2 * E 3 * T 8 * T 14 + 2 * E 3 * T 10 * T 11 + 2 * E 3 * T 11
      * T 13 - T 0 * T 14 - T 1 * T 11 - T 1 * T 12 + T 1 * T 13 + T 2 * T 7 + T 2 * T 10 + T 2 * T 13 - T 3 * T 7
      - T 3 * T 10 - T 3 * T 11 - T 3 * T 12 - T 3 * T 14 + T 4 * T 5 + T 4 * T 6 + T 4 * T 8 + T 4 * T 9 + T 4 * T
      13 - T 5 * T 10 - T 5 * T 12 + 2 * T 6 * T 7 + T 6 * T 10 + T 6 * T 11 + T 6 * T 13 + T 6 * T 14 + T 7 * T 8
      + T 7 * T 9 + T 7 * T 12 - T 8 * T 12 + T 8 * T 13 + T 8 * T 14 + T 9 * T 11 - T 10 * T 11) * (p 1 * p 3) +
      (- 2 * E 0 * E 1 * E 3 * T 14 * T 14 - 2 * E 0 * E 1 * T 12 * T 14 - 2 * E 0 * E 3 * T 11 * T 14 - 2 * E 0 *
      T 2 * T 14 - 2 * E 0 * T 3 * T 14 + 2 * E 0 * T 4 * T 11 + 2 * E 0 * T 4 * T 12 + 2 * E 0 * T 4 * T 13 + 2 *
      E 1 * E 1 * E 2 * T 14 * T 14 + 2 * E 1 * E 1 * T 10 * T 14 + 4 * E 1 * E 2 * T 11 * T 14 - 2 * E 1 * E 3 * T
      7 * T 14 - 2 * E 1 * T 3 * T 14 + 2 * E 1 * T 4 * T 13 - 2 * E 1 * T 7 * T 12 + 2 * E 1 * T 8 * T 14 + 2 * E
      1 * T 10 * T 11 - 2 * E 2 * T 2 * T 14 - 2 * E 2 * T 3 * T 14 + 2 * E 2 * T 4 * T 11 + 2 * E 2 * T 4 * T 12 +
      2 * E 2 * T 4 * T 13 - 2 * E 2 * T 5 * T 14 - 2 * E 2 * T 6 * T 14 + 2 * E 2 * T 7 * T 11 + 2 * E 2 * T 7 * T
      12 + 2 * E 2 * T 7 * T 13 + 2 * E 2 * T 11 * T 11 + 2 * E 2 * T 11 * T 12 + 2 * E 2 * T 11 * T 13 + 2 * E 2 *
      T 11 * T 14 - 2 * E 3 * T 3 * T 14 + 2 * E 3 * T 4 * T 13 - 2 * E 3 * T 5 * T 14 + 2 * E 3 * T 7 * T 13 + 2 *
      E 3 * T 11 * T 13 - T 0 * T 14 + T 1 * T 11 + T 1 * T 12 + T 1 * T 13 - T 2 * T 7 - T 2 * T 10 + T 2 * T 13 -
      T 3 * T 7 - T 3 * T 10 - T 3 * T 11 - T 3 * T 12 - T 3 * T 14 + T 4 * T 5 + T 4 * T 6 + T 4 * T 8 + T 4 * T 9
      + T 4 * T 13 - T 5 * T 10 - T 5 * T 12 - T 6 * T 10 + T 6 * T 11 + T 6 * T 13 + T 6 * T 14 + T 7 * T 8 + T 7
      * T 9 - T 7 * T 12 + 2 * T 8 * T 11 + T 8 * T 12 + T 8 * T 13 + T 8 * T 14 + T 9 * T 11 + T 10 * T 11) * (p 1
      * p 2) + (- 2 * E 0 * E 2 * E 3 * T 14 * T 14 - 2 * E 0 * E 2 * T 12 * T 14 - 2 * E 0 * E 3 * T 10 * T 14 - 2
      * E 0 * T 3 * T 14 + 2 * E 0 * T 4 * T 13 - 2 * E 0 * T 9 * T 14 + 2 * E 0 * T 10 * T 13 + 2 * E 0 * T 12 * T
      13 + 2 * E 1 * E 2 * E 2 * T 14 * T 14 + 4 * E 1 * E 2 * T 10 * T 14 - 2 * E 1 * T 1 * T 14 - 2 * E 1 * T 3 *
      T 14 + 2 * E 1 * T 4 * T 7 + 2 * E 1 * T 4 * T 10 + 2 * E 1 * T 4 * T 13 - 2 * E 1 * T 6 * T 14 + 2 * E 1 * T
      7 * T 10 + 2 * E 1 * T 7 * T 12 - 2 * E 1 * T 9 * T 14 + 2 * E 1 * T 10 * T 10 + 2 * E 1 * T 10 * T 12 + 2 *
      E 1 * T 10 * T 13 + 2 * E 1 * T 10 * T 14 + 2 * E 1 * T 12 * T 13 + 2 * E 2 * E 2 * T 11 * T 14 - 2 * E 2 * E
      3 * T 7 * T 14 - 2 * E 2 * T 3 * T 14 + 2 * E 2 * T 4 * T 13 - 2 * E 2 * T 7 * T 12 + 2 * E 2 * T 8 * T 14 +
      2 * E 2 * T 10 * T 11 - 2 * E 3 * T 1 * T 14 - 2 * E 3 * T 3 * T 14 + 2 * E 3 * T 4 * T 7 + 2 * E 3 * T 4 * T
      10 + 2 * E 3 * T 4 * T 13 - T 0 * T 14 - T 1 * T 11 - T 1 * T 12 + T 1 * T 13 + T 2 * T 7 + T 2 * T 10 + T 2
      * T 13 - T 3 * T 7 - T 3 * T 10 - T 3 * T 11 - T 3 * T 12 - T 3 * T 14 + T 4 * T 5 + T 4 * T 6 + T 4 * T 8 +
      T 4 * T 9 + T 4 * T 13 + T 5 * T 10 + T 5 * T 12 + T 6 * T 10 - T 6 * T 11 + T 6 * T 13 + T 6 * T 14 + T 7 *
      T 8 - T 7 * T 9 - T 7 * T 12 + 2 * T 8 * T 10 + T 8 * T 12 + T 8 * T 13 + T 8 * T 14 - T 9 * T 11 + T 10 * T
      11) * (p 0 * p 3) + (2 * E 0 * E 3 * E 3 * T 14 * T 14 + 4 * E 0 * E 3 * T 12 * T 14 - 2 * E 0 * T 2 * T 14 -
      2 * E 0 * T 3 * T 14 + 2 * E 0 * T 4 * T 11 + 2 * E 0 * T 4 * T 12 + 2 * E 0 * T 4 * T 13 - 2 * E 0 * T 8 * T
      14 - 2 * E 0 * T 9 * T 14 + 2 * E 0 * T 10 * T 11 + 2 * E 0 * T 10 * T 12 + 2 * E 0 * T 10 * T 13 + 2 * E 0 *
      T 11 * T 12 + 2 * E 0 * T 12 * T 12 + 2 * E 0 * T 12 * T 13 + 2 * E 0 * T 12 * T 14 - 2 * E 1 * E 2 * E 3 * T
      14 * T 14 - 2 * E 1 * E 2 * T 12 * T 14 - 2 * E 1 * E 3 * T 10 * T 14 - 2 * E 1 * T 3 * T 14 + 2 * E 1 * T 4
      * T 13 - 2 * E 1 * T 9 * T 14 + 2 * E 1 * T 10 * T 13 + 2 * E 1 * T 12 * T 13 - 2 * E 2 * E 3 * T 11 * T 14 -
      2 * E 2 * T 2 * T 14 - 2 * E 2 * T 3 * T 14 + 2 * E 2 * T 4 * T 11 + 2 * E 2 * T 4 * T 12 + 2 * E 2 * T 4 * T
      13 + 2 * E 3 * E 3 * T 7 * T 14 - 2 * E 3 * T 3 * T 14 + 2 * E 3 * T 4 * T 13 + 2 * E 3 * T 6 * T 14 + 2 * E
      3 * T 7 * T 12 - 2 * E 3 * T 10 * T 11 - T 0 * T 14 + T 1 * T 11 + T 1 * T 12 + T 1 * T 13 - T 2 * T 7 - T 2
      * T 10 + T 2 * T 13 - T 3 * T 7 - T 3 * T 10 - T 3 * T 11 - T 3 * T 12 - T 3 * T 14 + T 4 * T 5 + T 4 * T 6 +
      T 4 * T 8 + T 4 * T 9 + T 4 * T 13 + T 5 * T 10 + T 5 * T 12 + T 6 * T 10 + T 6 * T 11 + 2 * T 6 * T 12 + T 6
      * T 13 + T 6 * T 14 - T 7 * T 8 - T 7 * T 9 + T 7 * T 12 + T 8 * T 12 + T 8 * T 13 + T 8 * T 14 - T 9 * T 11
      - T 10 * T 11) * (p 0 * p 2)

/-- Part of the mean with two factors `1 / (1 + tot p)`. -/
def partC (E p : Fin 4 → ℝ) (T : Three.Tab) : ℝ :=
  (E 0 * E 0 * T 14 * T 14 + 2 * E 0 * T 7 * T 14 - T 1 * T 14 - T 3 * T 14 + T 4 * T 7 + T 4 * T 10 + T 4 * T 13 -
      T 5 * T 14 + T 7 * T 7 + T 7 * T 10 + T 7 * T 11 + T 7 * T 13 + T 7 * T 14 - T 8 * T 14 + T 10 * T 11 + T 11
      * T 13) * ((p 1 ^ 2 + p 1) * (p 3 ^ 2 + p 3)) + (- 2 * E 0 * E 1 * T 14 * T 14 - 2 * E 0 * T 11 * T 14 - 2 *
      E 1 * T 7 * T 14 - 2 * T 3 * T 14 + 2 * T 4 * T 13 - 2 * T 5 * T 14 + 2 * T 7 * T 13 + 2 * T 11 * T 13) * ((p
      1 ^ 2 + p 1) * p 2 * p 3) + (E 1 * E 1 * T 14 * T 14 + 2 * E 1 * T 11 * T 14 - T 2 * T 14 - T 3 * T 14 + T 4
      * T 11 + T 4 * T 12 + T 4 * T 13 - T 5 * T 14 - T 6 * T 14 + T 7 * T 11 + T 7 * T 12 + T 7 * T 13 + T 11 * T
      11 + T 11 * T 12 + T 11 * T 13 + T 11 * T 14) * ((p 1 ^ 2 + p 1) * (p 2 ^ 2 + p 2)) + (- 2 * E 0 * E 2 * T 14
      * T 14 - 2 * E 0 * T 10 * T 14 - 2 * E 2 * T 7 * T 14 - 2 * T 1 * T 14 - 2 * T 3 * T 14 + 2 * T 4 * T 7 + 2 *
      T 4 * T 10 + 2 * T 4 * T 13) * (p 0 * p 1 * (p 3 ^ 2 + p 3)) + (2 * E 0 * E 3 * T 14 * T 14 + 2 * E 0 * T 12
      * T 14 + 2 * E 1 * E 2 * T 14 * T 14 + 2 * E 1 * T 10 * T 14 + 2 * E 2 * T 11 * T 14 + 2 * E 3 * T 7 * T 14 -
      4 * T 3 * T 14 + 4 * T 4 * T 13 + 2 * T 6 * T 14 + 2 * T 8 * T 14) * (p 0 * p 1 * p 2 * p 3) + (- 2 * E 1 * E
      3 * T 14 * T 14 - 2 * E 1 * T 12 * T 14 - 2 * E 3 * T 11 * T 14 - 2 * T 2 * T 14 - 2 * T 3 * T 14 + 2 * T 4 *
      T 11 + 2 * T 4 * T 12 + 2 * T 4 * T 13) * (p 0 * p 1 * (p 2 ^ 2 + p 2)) + (E 2 * E 2 * T 14 * T 14 + 2 * E 2
      * T 10 * T 14 - T 1 * T 14 - T 3 * T 14 + T 4 * T 7 + T 4 * T 10 + T 4 * T 13 - T 6 * T 14 + T 7 * T 10 + T 7
      * T 12 - T 9 * T 14 + T 10 * T 10 + T 10 * T 12 + T 10 * T 13 + T 10 * T 14 + T 12 * T 13) * ((p 0 ^ 2 + p 0)
      * (p 3 ^ 2 + p 3)) + (- 2 * E 2 * E 3 * T 14 * T 14 - 2 * E 2 * T 12 * T 14 - 2 * E 3 * T 10 * T 14 - 2 * T 3
      * T 14 + 2 * T 4 * T 13 - 2 * T 9 * T 14 + 2 * T 10 * T 13 + 2 * T 12 * T 13) * ((p 0 ^ 2 + p 0) * p 2 * p 3)
      + (E 3 * E 3 * T 14 * T 14 + 2 * E 3 * T 12 * T 14 - T 2 * T 14 - T 3 * T 14 + T 4 * T 11 + T 4 * T 12 + T 4
      * T 13 - T 8 * T 14 - T 9 * T 14 + T 10 * T 11 + T 10 * T 12 + T 10 * T 13 + T 11 * T 12 + T 12 * T 12 + T 12
      * T 13 + T 12 * T 14) * ((p 0 ^ 2 + p 0) * (p 2 ^ 2 + p 2))

theorem mean_QE (E p : Fin 4 → ℝ) (hp : ∀ i, 0 ≤ p i) (T : Three.Tab) (d : ℝ) :
    (mean p fun n => QE (fun i => E i + d * cross n i) T) = QE E T + d * partB E p T + d ^ 2 * partC E p T := by
  simp only [QE_cross E _ T d]
  rw [mean_cross hp]
  simp only [partB, partC]
  ring

theorem vertex_key (E p : Fin 4 → ℝ) (T : Three.Tab) : QE E (tmul (Lam p) T) =
    (1 + tot p) ^ 2 * QE E T + (1 + tot p) * partB E p T + partC E p T := by
  rw [Three.tmul_eq]
  simp only [QE, det4, Lam, tot, partB, partC, Matrix.cons_val]
  ring

theorem vertex_pf : vertex_st := by
  intro E p T hp
  have hr : 1 + tot p ≠ 0 := by
    have h0 := hp 0; have h1 := hp 1; have h2 := hp 2; have h3 := hp 3
    unfold tot; positivity
  rw [mean_QE E p hp T, vertex_key]
  field_simp

end Stars
