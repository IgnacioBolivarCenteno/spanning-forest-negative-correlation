import ThreeVertices.CubeStatements
import ThreeVertices.GluingStatements
import ThreeVertices.TableProduct

/-! # The data of a product of tables are the sums of the data -/

open KGW KGW.PS ForestCorrelations Finset Matrix
open scoped Classical

namespace Three.NF
set_option maxRecDepth 20000

theorem red_ad (T : Tab) : red T = ad ![-T 4, -T 7, -T 11, -T 10, -T 12, -T 13] T := rfl

/-- Shape of a reduced table. -/
theorem red_shape (T : Tab) (h : T 14 = 1) : red T = ![red T 0, red T 1, red T 2, red T 3, 0, red T 5, red T 6, 0, red T 8, red T 9,
    0, 0, 0, 0, 1] := by
  obtain ⟨y0, y1, y2, y3, y5, y6, y8, y9, e⟩ := R0_eq T h
  have e' : red T = Ry y0 y1 y2 y3 y5 y6 y8 y9 := e
  rw [e']; rfl

theorem tmul_edges (T S : Tab) (hT : T 14 = 1) (hS : S 14 = 1) : tmul T S 4 = T 4 + S 4 ∧ tmul T S 7 = T 7 + S 7 ∧
    tmul T S 11 = T 11 + S 11 ∧ tmul T S 10 = T 10 + S 10 ∧ tmul T S 12 = T 12 + S 12 ∧ tmul T S 13 = T 13 + S 13 ∧
    tmul T S 14 = 1 := by
  rw [tmul_eq]; simp only [Matrix.cons_val, hT, hS]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

theorem red_mul (T S : Tab) (hT : T 14 = 1) (hS : S 14 = 1) : red (tmul T S) = tmul (red T) (red S) := by
  obtain ⟨h4, h7, h11, h10, h12, h13, _⟩ := tmul_edges T S hT hS
  rw [red_ad T, red_ad S, tmul_ad, tmul_comm' (ad _ T) S, tmul_ad, tmul_comm' S T, ← Three.ad_add, red_ad, h4, h7, h11, h10, h12, h13]
  congr 1
  funext i; fin_cases i <;> simp <;> ring

theorem red_add (T S : Tab) (hT : T 14 = 1) (hS : S 14 = 1) :
    red (tmul T S) 0 = red T 0 + red S 0 ∧ red (tmul T S) 1 = red T 1 + red S 1 ∧ red (tmul T S) 2 = red T 2 + red S 2 ∧
    red (tmul T S) 3 = red T 3 + red S 3 ∧ red (tmul T S) 5 = red T 5 + red S 5 ∧ red (tmul T S) 6 = red T 6 + red S 6 ∧
    red (tmul T S) 8 = red T 8 + red S 8 ∧ red (tmul T S) 9 = red T 9 + red S 9 := by
  rw [red_mul T S hT hS]
  have h1 := red_shape T hT
  have h2 := red_shape S hS
  generalize red T = R at *
  generalize red S = Q at *
  have r : ∀ X : Tab, X = ![X 0, X 1, X 2, X 3, 0, X 5, X 6, 0, X 8, X 9, 0, 0, 0, 0, 1] →
      X 4 = 0 ∧ X 7 = 0 ∧ X 10 = 0 ∧ X 11 = 0 ∧ X 12 = 0 ∧ X 13 = 0 ∧ X 14 = 1 := fun X h =>
    ⟨congrFun h 4, congrFun h 7, congrFun h 10, congrFun h 11, congrFun h 12, congrFun h 13, congrFun h 14⟩
  obtain ⟨a4, a7, a10, a11, a12, a13, a14⟩ := r R h1
  obtain ⟨b4, b7, b10, b11, b12, b13, b14⟩ := r Q h2
  rw [tmul_eq]
  simp only [Matrix.cons_val, a4, a7, a10, a11, a12, a13, a14, b4, b7, b10, b11, b12, b13, b14]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

theorem dat_mul' : dat_mul_st := by
  intro T S hT hS
  obtain ⟨h4, h7, h11, h10, h12, h13, h14⟩ := tmul_edges T S hT hS
  obtain ⟨r0, r1, r2, r3, r5, r6, r8, r9⟩ := red_add T S hT hS
  refine ⟨h14, ?_⟩
  simp only [dat, Dat.add, h4, h7, h11, h10, h12, h13, r0, r1, r2, r3, r5, r6, r8, r9]
  rw [Dat.mk.injEq]
  refine ⟨by ring, ?_, ?_, ?_, ?_⟩ <;>
    (ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal] <;> ring)

end Three.NF
