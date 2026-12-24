import Stars.BaseCases.TwoLeavesTable

/-!
# Lists and coefficients for two leaves

`twoLeavesRight` is the coefficient of `u² v²` of `Psi`, pointwise in the marks `n`, `m` of the leaves, sorted by the 45 monomials in the
bundles `E`, `w = 1 + tot q - r - s` and the marks `k` at the hub. `coeffLeft_j`, `coeffRight_j` are the coefficients of the 45 monomials in
`(E, q)` on both sides. The lists were written by a program; Lean checks every identity.
-/

open KGW
namespace Stars

set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

noncomputable def twoLeavesMonos_0 (r s : ℝ) : List Mono :=
   [(r ^ 4 - 2 * r ^ 3 + r ^ 2, (.z, .z, .z, .z), (.z, .t, .z, .t)),
    (- 2 * r ^ 3 * s + 2 * r ^ 2 * s, (.z, .z, .z, .o), (.z, .t, .z, .o)),
    (r ^ 2 * s ^ 2 - r ^ 2 * s - r * s ^ 2 + r * s, (.z, .z, .z, .t), (.z, .t, .z, .z)),
    (- 2 * r ^ 3 * s + 2 * r ^ 2 * s, (.z, .o, .z, .z), (.z, .o, .z, .t)),
    (4 * r ^ 2 * s ^ 2, (.z, .o, .z, .o), (.z, .o, .z, .o)),
    (- 2 * r * s ^ 3 + 2 * r * s ^ 2, (.z, .o, .z, .t), (.z, .o, .z, .z)),
    (r ^ 2 * s ^ 2 - r ^ 2 * s - r * s ^ 2 + r * s, (.z, .t, .z, .z), (.z, .z, .z, .t)),
    (- 2 * r * s ^ 3 + 2 * r * s ^ 2, (.z, .t, .z, .o), (.z, .z, .z, .o)),
    (s ^ 4 - 2 * s ^ 3 + s ^ 2, (.z, .t, .z, .t), (.z, .z, .z, .z))]

noncomputable def twoLeavesMonos_1 (r s : ℝ) : List Mono :=
   [(- 2 * r ^ 4 + 4 * r ^ 3 - 2 * r ^ 2, (.z, .z, .z, .z), (.z, .t, .o, .o)),
    (2 * r ^ 3 * s - 2 * r ^ 2 * s, (.z, .z, .z, .o), (.z, .t, .o, .z)),
    (2 * r ^ 3 * s - 2 * r ^ 2 * s, (.z, .z, .o, .z), (.z, .t, .z, .o)),
    (- 2 * r ^ 2 * s ^ 2 + 2 * r ^ 2 * s + 2 * r * s ^ 2 - 2 * r * s, (.z, .z, .o, .o), (.z, .t, .z, .z)),
    (4 * r ^ 3 * s - 4 * r ^ 2 * s, (.z, .o, .z, .z), (.z, .o, .o, .o)),
    (- 4 * r ^ 2 * s ^ 2, (.z, .o, .z, .o), (.z, .o, .o, .z)),
    (- 4 * r ^ 2 * s ^ 2, (.z, .o, .o, .z), (.z, .o, .z, .o)),
    (4 * r * s ^ 3 - 4 * r * s ^ 2, (.z, .o, .o, .o), (.z, .o, .z, .z)),
    (- 2 * r ^ 2 * s ^ 2 + 2 * r ^ 2 * s + 2 * r * s ^ 2 - 2 * r * s, (.z, .t, .z, .z), (.z, .z, .o, .o)),
    (2 * r * s ^ 3 - 2 * r * s ^ 2, (.z, .t, .z, .o), (.z, .z, .o, .z)),
    (2 * r * s ^ 3 - 2 * r * s ^ 2, (.z, .t, .o, .z), (.z, .z, .z, .o)),
    (- 2 * s ^ 4 + 4 * s ^ 3 - 2 * s ^ 2, (.z, .t, .o, .o), (.z, .z, .z, .z))]

noncomputable def twoLeavesMonos_2 (r s : ℝ) : List Mono :=
   [(- 2 * r ^ 4 + 4 * r ^ 3 - 2 * r ^ 2, (.z, .z, .z, .z), (.o, .o, .z, .t)),
    (4 * r ^ 3 * s - 4 * r ^ 2 * s, (.z, .z, .z, .o), (.o, .o, .z, .o)),
    (- 2 * r ^ 2 * s ^ 2 + 2 * r ^ 2 * s + 2 * r * s ^ 2 - 2 * r * s, (.z, .z, .z, .t), (.o, .o, .z, .z)),
    (2 * r ^ 3 * s - 2 * r ^ 2 * s, (.z, .o, .z, .z), (.o, .z, .z, .t)),
    (- 4 * r ^ 2 * s ^ 2, (.z, .o, .z, .o), (.o, .z, .z, .o)),
    (2 * r * s ^ 3 - 2 * r * s ^ 2, (.z, .o, .z, .t), (.o, .z, .z, .z)),
    (2 * r ^ 3 * s - 2 * r ^ 2 * s, (.o, .z, .z, .z), (.z, .o, .z, .t)),
    (- 4 * r ^ 2 * s ^ 2, (.o, .z, .z, .o), (.z, .o, .z, .o)),
    (2 * r * s ^ 3 - 2 * r * s ^ 2, (.o, .z, .z, .t), (.z, .o, .z, .z)),
    (- 2 * r ^ 2 * s ^ 2 + 2 * r ^ 2 * s + 2 * r * s ^ 2 - 2 * r * s, (.o, .o, .z, .z), (.z, .z, .z, .t)),
    (4 * r * s ^ 3 - 4 * r * s ^ 2, (.o, .o, .z, .o), (.z, .z, .z, .o)),
    (- 2 * s ^ 4 + 4 * s ^ 3 - 2 * s ^ 2, (.o, .o, .z, .t), (.z, .z, .z, .z))]

noncomputable def twoLeavesMonos_3 (r s : ℝ) : List Mono :=
   [(2 * r ^ 4 - 4 * r ^ 3 + 2 * r ^ 2, (.z, .z, .z, .z), (.o, .o, .o, .o)),
    (- 2 * r ^ 3 * s + 2 * r ^ 2 * s, (.z, .z, .z, .o), (.o, .o, .o, .z)),
    (- 2 * r ^ 3 * s + 2 * r ^ 2 * s, (.z, .z, .o, .z), (.o, .o, .z, .o)),
    (2 * r ^ 2 * s ^ 2 - 2 * r ^ 2 * s - 2 * r * s ^ 2 + 2 * r * s, (.z, .z, .o, .o), (.o, .o, .z, .z)),
    (- 2 * r ^ 3 * s + 2 * r ^ 2 * s, (.z, .o, .z, .z), (.o, .z, .o, .o)),
    (2 * r ^ 2 * s ^ 2 - 2 * r ^ 2 * s - 2 * r * s ^ 2 + 2 * r * s, (.z, .o, .z, .o), (.o, .z, .o, .z)),
    (2 * r ^ 2 * s ^ 2 + 2 * r ^ 2 * s + 2 * r * s ^ 2 - 2 * r * s, (.z, .o, .o, .z), (.o, .z, .z, .o)),
    (- 2 * r * s ^ 3 + 2 * r * s ^ 2, (.z, .o, .o, .o), (.o, .z, .z, .z)),
    (- 2 * r ^ 3 * s + 2 * r ^ 2 * s, (.o, .z, .z, .z), (.z, .o, .o, .o)),
    (2 * r ^ 2 * s ^ 2 + 2 * r ^ 2 * s + 2 * r * s ^ 2 - 2 * r * s, (.o, .z, .z, .o), (.z, .o, .o, .z)),
    (2 * r ^ 2 * s ^ 2 - 2 * r ^ 2 * s - 2 * r * s ^ 2 + 2 * r * s, (.o, .z, .o, .z), (.z, .o, .z, .o)),
    (- 2 * r * s ^ 3 + 2 * r * s ^ 2, (.o, .z, .o, .o), (.z, .o, .z, .z)),
    (2 * r ^ 2 * s ^ 2 - 2 * r ^ 2 * s - 2 * r * s ^ 2 + 2 * r * s, (.o, .o, .z, .z), (.z, .z, .o, .o)),
    (- 2 * r * s ^ 3 + 2 * r * s ^ 2, (.o, .o, .z, .o), (.z, .z, .o, .z)),
    (- 2 * r * s ^ 3 + 2 * r * s ^ 2, (.o, .o, .o, .z), (.z, .z, .z, .o)),
    (2 * s ^ 4 - 4 * s ^ 3 + 2 * s ^ 2, (.o, .o, .o, .o), (.z, .z, .z, .z))]

noncomputable def twoLeavesMonos_4 (r s : ℝ) : List Mono :=
   [(- 2 * r ^ 2 + 2 * r, (.z, .o, .z, .o), (.o, .o, .o, .o)),
    (2 * r * s, (.z, .o, .z, .t), (.o, .o, .o, .z)),
    (2 * r ^ 2 - 2 * r, (.z, .o, .o, .z), (.o, .o, .z, .t)),
    (- 2 * r * s, (.z, .o, .o, .o), (.o, .o, .z, .o)),
    (2 * r * s, (.z, .t, .z, .o), (.o, .z, .o, .o)),
    (- 2 * s ^ 2 + 2 * s, (.z, .t, .z, .t), (.o, .z, .o, .z)),
    (- 2 * r * s, (.z, .t, .o, .z), (.o, .z, .z, .t)),
    (2 * s ^ 2 - 2 * s, (.z, .t, .o, .o), (.o, .z, .z, .o)),
    (2 * r ^ 2 - 2 * r, (.o, .z, .z, .o), (.z, .t, .o, .o)),
    (- 2 * r * s, (.o, .z, .z, .t), (.z, .t, .o, .z)),
    (- 2 * r ^ 2 + 2 * r, (.o, .z, .o, .z), (.z, .t, .z, .t)),
    (2 * r * s, (.o, .z, .o, .o), (.z, .t, .z, .o)),
    (- 2 * r * s, (.o, .o, .z, .o), (.z, .o, .o, .o)),
    (2 * s ^ 2 - 2 * s, (.o, .o, .z, .t), (.z, .o, .o, .z)),
    (2 * r * s, (.o, .o, .o, .z), (.z, .o, .z, .t)),
    (- 2 * s ^ 2 + 2 * s, (.o, .o, .o, .o), (.z, .o, .z, .o))]

noncomputable def twoLeavesMonos_5 (r s : ℝ) : List Mono :=
   [(- 2 * r ^ 3 + 2 * r ^ 2, (.z, .z, .z, .o), (.z, .t, .o, .o)),
    (2 * r ^ 2 * s - 2 * r * s, (.z, .z, .z, .t), (.z, .t, .o, .z)),
    (2 * r ^ 3 - 2 * r ^ 2, (.z, .z, .o, .z), (.z, .t, .z, .t)),
    (- 2 * r ^ 2 * s + 2 * r * s, (.z, .z, .o, .o), (.z, .t, .z, .o)),
    (4 * r ^ 2 * s, (.z, .o, .z, .o), (.z, .o, .o, .o)),
    (- 4 * r * s ^ 2, (.z, .o, .z, .t), (.z, .o, .o, .z)),
    (- 4 * r ^ 2 * s, (.z, .o, .o, .z), (.z, .o, .z, .t)),
    (4 * r * s ^ 2, (.z, .o, .o, .o), (.z, .o, .z, .o)),
    (- 2 * r * s ^ 2 + 2 * r * s, (.z, .t, .z, .o), (.z, .z, .o, .o)),
    (2 * s ^ 3 - 2 * s ^ 2, (.z, .t, .z, .t), (.z, .z, .o, .z)),
    (2 * r * s ^ 2 - 2 * r * s, (.z, .t, .o, .z), (.z, .z, .z, .t)),
    (- 2 * s ^ 3 + 2 * s ^ 2, (.z, .t, .o, .o), (.z, .z, .z, .o))]

noncomputable def twoLeavesMonos_6 (r s : ℝ) : List Mono :=
   [(2 * r ^ 3 - 2 * r ^ 2, (.z, .z, .z, .o), (.o, .o, .o, .o)),
    (- 2 * r ^ 2 * s + 2 * r * s, (.z, .z, .z, .t), (.o, .o, .o, .z)),
    (- 2 * r ^ 3 + 2 * r ^ 2, (.z, .z, .o, .z), (.o, .o, .z, .t)),
    (2 * r ^ 2 * s - 2 * r * s, (.z, .z, .o, .o), (.o, .o, .z, .o)),
    (- 2 * r ^ 2 * s - 2 * r * s, (.z, .o, .z, .o), (.o, .z, .o, .o)),
    (2 * r * s ^ 2 - 2 * r * s, (.z, .o, .z, .t), (.o, .z, .o, .z)),
    (2 * r ^ 2 * s + 2 * r * s, (.z, .o, .o, .z), (.o, .z, .z, .t)),
    (- 2 * r * s ^ 2 + 2 * r * s, (.z, .o, .o, .o), (.o, .z, .z, .o)),
    (- 2 * r ^ 2 * s + 2 * r * s, (.o, .z, .z, .o), (.z, .o, .o, .o)),
    (2 * r * s ^ 2 + 2 * r * s, (.o, .z, .z, .t), (.z, .o, .o, .z)),
    (2 * r ^ 2 * s - 2 * r * s, (.o, .z, .o, .z), (.z, .o, .z, .t)),
    (- 2 * r * s ^ 2 - 2 * r * s, (.o, .z, .o, .o), (.z, .o, .z, .o)),
    (2 * r * s ^ 2 - 2 * r * s, (.o, .o, .z, .o), (.z, .z, .o, .o)),
    (- 2 * s ^ 3 + 2 * s ^ 2, (.o, .o, .z, .t), (.z, .z, .o, .z)),
    (- 2 * r * s ^ 2 + 2 * r * s, (.o, .o, .o, .z), (.z, .z, .z, .t)),
    (2 * s ^ 3 - 2 * s ^ 2, (.o, .o, .o, .o), (.z, .z, .z, .o))]

noncomputable def twoLeavesMonos_7 (r s : ℝ) : List Mono :=
   [(- 2 * r ^ 3 + 2 * r ^ 2, (.z, .o, .z, .z), (.o, .o, .z, .t)),
    (4 * r ^ 2 * s, (.z, .o, .z, .o), (.o, .o, .z, .o)),
    (- 2 * r * s ^ 2 + 2 * r * s, (.z, .o, .z, .t), (.o, .o, .z, .z)),
    (2 * r ^ 2 * s - 2 * r * s, (.z, .t, .z, .z), (.o, .z, .z, .t)),
    (- 4 * r * s ^ 2, (.z, .t, .z, .o), (.o, .z, .z, .o)),
    (2 * s ^ 3 - 2 * s ^ 2, (.z, .t, .z, .t), (.o, .z, .z, .z)),
    (2 * r ^ 3 - 2 * r ^ 2, (.o, .z, .z, .z), (.z, .t, .z, .t)),
    (- 4 * r ^ 2 * s, (.o, .z, .z, .o), (.z, .t, .z, .o)),
    (2 * r * s ^ 2 - 2 * r * s, (.o, .z, .z, .t), (.z, .t, .z, .z)),
    (- 2 * r ^ 2 * s + 2 * r * s, (.o, .o, .z, .z), (.z, .o, .z, .t)),
    (4 * r * s ^ 2, (.o, .o, .z, .o), (.z, .o, .z, .o)),
    (- 2 * s ^ 3 + 2 * s ^ 2, (.o, .o, .z, .t), (.z, .o, .z, .z))]

noncomputable def twoLeavesMonos_8 (r s : ℝ) : List Mono :=
   [(2 * r ^ 3 - 2 * r ^ 2, (.z, .o, .z, .z), (.o, .o, .o, .o)),
    (- 2 * r ^ 2 * s - 2 * r * s, (.z, .o, .z, .o), (.o, .o, .o, .z)),
    (- 2 * r ^ 2 * s + 2 * r * s, (.z, .o, .o, .z), (.o, .o, .z, .o)),
    (2 * r * s ^ 2 - 2 * r * s, (.z, .o, .o, .o), (.o, .o, .z, .z)),
    (- 2 * r ^ 2 * s + 2 * r * s, (.z, .t, .z, .z), (.o, .z, .o, .o)),
    (2 * r * s ^ 2 - 2 * r * s, (.z, .t, .z, .o), (.o, .z, .o, .z)),
    (2 * r * s ^ 2 + 2 * r * s, (.z, .t, .o, .z), (.o, .z, .z, .o)),
    (- 2 * s ^ 3 + 2 * s ^ 2, (.z, .t, .o, .o), (.o, .z, .z, .z)),
    (- 2 * r ^ 3 + 2 * r ^ 2, (.o, .z, .z, .z), (.z, .t, .o, .o)),
    (2 * r ^ 2 * s + 2 * r * s, (.o, .z, .z, .o), (.z, .t, .o, .z)),
    (2 * r ^ 2 * s - 2 * r * s, (.o, .z, .o, .z), (.z, .t, .z, .o)),
    (- 2 * r * s ^ 2 + 2 * r * s, (.o, .z, .o, .o), (.z, .t, .z, .z)),
    (2 * r ^ 2 * s - 2 * r * s, (.o, .o, .z, .z), (.z, .o, .o, .o)),
    (- 2 * r * s ^ 2 + 2 * r * s, (.o, .o, .z, .o), (.z, .o, .o, .z)),
    (- 2 * r * s ^ 2 - 2 * r * s, (.o, .o, .o, .z), (.z, .o, .z, .o)),
    (2 * s ^ 3 - 2 * s ^ 2, (.o, .o, .o, .o), (.z, .o, .z, .z))]

noncomputable def twoLeavesMonos_9 (r s : ℝ) : List Mono :=
   [(r ^ 4 - 2 * r ^ 3 + r ^ 2, (.z, .z, .z, .z), (.z, .t, .t, .z)),
    (- 2 * r ^ 3 * s + 2 * r ^ 2 * s, (.z, .z, .o, .z), (.z, .t, .o, .z)),
    (r ^ 2 * s ^ 2 - r ^ 2 * s - r * s ^ 2 + r * s, (.z, .z, .t, .z), (.z, .t, .z, .z)),
    (- 2 * r ^ 3 * s + 2 * r ^ 2 * s, (.z, .o, .z, .z), (.z, .o, .t, .z)),
    (4 * r ^ 2 * s ^ 2, (.z, .o, .o, .z), (.z, .o, .o, .z)),
    (- 2 * r * s ^ 3 + 2 * r * s ^ 2, (.z, .o, .t, .z), (.z, .o, .z, .z)),
    (r ^ 2 * s ^ 2 - r ^ 2 * s - r * s ^ 2 + r * s, (.z, .t, .z, .z), (.z, .z, .t, .z)),
    (- 2 * r * s ^ 3 + 2 * r * s ^ 2, (.z, .t, .o, .z), (.z, .z, .o, .z)),
    (s ^ 4 - 2 * s ^ 3 + s ^ 2, (.z, .t, .t, .z), (.z, .z, .z, .z))]

noncomputable def twoLeavesMonos_10 (r s : ℝ) : List Mono :=
   [(2 * r ^ 4 - 4 * r ^ 3 + 2 * r ^ 2, (.z, .z, .z, .z), (.o, .o, .o, .o)),
    (- 2 * r ^ 3 * s + 2 * r ^ 2 * s, (.z, .z, .z, .o), (.o, .o, .o, .z)),
    (- 2 * r ^ 3 * s + 2 * r ^ 2 * s, (.z, .z, .o, .z), (.o, .o, .z, .o)),
    (2 * r ^ 2 * s ^ 2 - 2 * r ^ 2 * s - 2 * r * s ^ 2 + 2 * r * s, (.z, .z, .o, .o), (.o, .o, .z, .z)),
    (- 2 * r ^ 3 * s + 2 * r ^ 2 * s, (.z, .o, .z, .z), (.o, .z, .o, .o)),
    (2 * r ^ 2 * s ^ 2 + 2 * r ^ 2 * s + 2 * r * s ^ 2 - 2 * r * s, (.z, .o, .z, .o), (.o, .z, .o, .z)),
    (2 * r ^ 2 * s ^ 2 - 2 * r ^ 2 * s - 2 * r * s ^ 2 + 2 * r * s, (.z, .o, .o, .z), (.o, .z, .z, .o)),
    (- 2 * r * s ^ 3 + 2 * r * s ^ 2, (.z, .o, .o, .o), (.o, .z, .z, .z)),
    (- 2 * r ^ 3 * s + 2 * r ^ 2 * s, (.o, .z, .z, .z), (.z, .o, .o, .o)),
    (2 * r ^ 2 * s ^ 2 - 2 * r ^ 2 * s - 2 * r * s ^ 2 + 2 * r * s, (.o, .z, .z, .o), (.z, .o, .o, .z)),
    (2 * r ^ 2 * s ^ 2 + 2 * r ^ 2 * s + 2 * r * s ^ 2 - 2 * r * s, (.o, .z, .o, .z), (.z, .o, .z, .o)),
    (- 2 * r * s ^ 3 + 2 * r * s ^ 2, (.o, .z, .o, .o), (.z, .o, .z, .z)),
    (2 * r ^ 2 * s ^ 2 - 2 * r ^ 2 * s - 2 * r * s ^ 2 + 2 * r * s, (.o, .o, .z, .z), (.z, .z, .o, .o)),
    (- 2 * r * s ^ 3 + 2 * r * s ^ 2, (.o, .o, .z, .o), (.z, .z, .o, .z)),
    (- 2 * r * s ^ 3 + 2 * r * s ^ 2, (.o, .o, .o, .z), (.z, .z, .z, .o)),
    (2 * s ^ 4 - 4 * s ^ 3 + 2 * s ^ 2, (.o, .o, .o, .o), (.z, .z, .z, .z))]

noncomputable def twoLeavesMonos_11 (r s : ℝ) : List Mono :=
   [(- 2 * r ^ 4 + 4 * r ^ 3 - 2 * r ^ 2, (.z, .z, .z, .z), (.o, .o, .t, .z)),
    (4 * r ^ 3 * s - 4 * r ^ 2 * s, (.z, .z, .o, .z), (.o, .o, .o, .z)),
    (- 2 * r ^ 2 * s ^ 2 + 2 * r ^ 2 * s + 2 * r * s ^ 2 - 2 * r * s, (.z, .z, .t, .z), (.o, .o, .z, .z)),
    (2 * r ^ 3 * s - 2 * r ^ 2 * s, (.z, .o, .z, .z), (.o, .z, .t, .z)),
    (- 4 * r ^ 2 * s ^ 2, (.z, .o, .o, .z), (.o, .z, .o, .z)),
    (2 * r * s ^ 3 - 2 * r * s ^ 2, (.z, .o, .t, .z), (.o, .z, .z, .z)),
    (2 * r ^ 3 * s - 2 * r ^ 2 * s, (.o, .z, .z, .z), (.z, .o, .t, .z)),
    (- 4 * r ^ 2 * s ^ 2, (.o, .z, .o, .z), (.z, .o, .o, .z)),
    (2 * r * s ^ 3 - 2 * r * s ^ 2, (.o, .z, .t, .z), (.z, .o, .z, .z)),
    (- 2 * r ^ 2 * s ^ 2 + 2 * r ^ 2 * s + 2 * r * s ^ 2 - 2 * r * s, (.o, .o, .z, .z), (.z, .z, .t, .z)),
    (4 * r * s ^ 3 - 4 * r * s ^ 2, (.o, .o, .o, .z), (.z, .z, .o, .z)),
    (- 2 * s ^ 4 + 4 * s ^ 3 - 2 * s ^ 2, (.o, .o, .t, .z), (.z, .z, .z, .z))]

noncomputable def twoLeavesMonos_12 (r s : ℝ) : List Mono :=
   [(2 * r ^ 2 - 2 * r, (.z, .o, .z, .o), (.o, .o, .t, .z)),
    (- 2 * r ^ 2 + 2 * r, (.z, .o, .o, .z), (.o, .o, .o, .o)),
    (- 2 * r * s, (.z, .o, .o, .o), (.o, .o, .o, .z)),
    (2 * r * s, (.z, .o, .t, .z), (.o, .o, .z, .o)),
    (- 2 * r * s, (.z, .t, .z, .o), (.o, .z, .t, .z)),
    (2 * r * s, (.z, .t, .o, .z), (.o, .z, .o, .o)),
    (2 * s ^ 2 - 2 * s, (.z, .t, .o, .o), (.o, .z, .o, .z)),
    (- 2 * s ^ 2 + 2 * s, (.z, .t, .t, .z), (.o, .z, .z, .o)),
    (- 2 * r ^ 2 + 2 * r, (.o, .z, .z, .o), (.z, .t, .t, .z)),
    (2 * r ^ 2 - 2 * r, (.o, .z, .o, .z), (.z, .t, .o, .o)),
    (2 * r * s, (.o, .z, .o, .o), (.z, .t, .o, .z)),
    (- 2 * r * s, (.o, .z, .t, .z), (.z, .t, .z, .o)),
    (2 * r * s, (.o, .o, .z, .o), (.z, .o, .t, .z)),
    (- 2 * r * s, (.o, .o, .o, .z), (.z, .o, .o, .o)),
    (- 2 * s ^ 2 + 2 * s, (.o, .o, .o, .o), (.z, .o, .o, .z)),
    (2 * s ^ 2 - 2 * s, (.o, .o, .t, .z), (.z, .o, .z, .o))]

noncomputable def twoLeavesMonos_13 (r s : ℝ) : List Mono :=
   [(2 * r ^ 3 - 2 * r ^ 2, (.z, .z, .z, .o), (.z, .t, .t, .z)),
    (- 2 * r ^ 3 + 2 * r ^ 2, (.z, .z, .o, .z), (.z, .t, .o, .o)),
    (- 2 * r ^ 2 * s + 2 * r * s, (.z, .z, .o, .o), (.z, .t, .o, .z)),
    (2 * r ^ 2 * s - 2 * r * s, (.z, .z, .t, .z), (.z, .t, .z, .o)),
    (- 4 * r ^ 2 * s, (.z, .o, .z, .o), (.z, .o, .t, .z)),
    (4 * r ^ 2 * s, (.z, .o, .o, .z), (.z, .o, .o, .o)),
    (4 * r * s ^ 2, (.z, .o, .o, .o), (.z, .o, .o, .z)),
    (- 4 * r * s ^ 2, (.z, .o, .t, .z), (.z, .o, .z, .o)),
    (2 * r * s ^ 2 - 2 * r * s, (.z, .t, .z, .o), (.z, .z, .t, .z)),
    (- 2 * r * s ^ 2 + 2 * r * s, (.z, .t, .o, .z), (.z, .z, .o, .o)),
    (- 2 * s ^ 3 + 2 * s ^ 2, (.z, .t, .o, .o), (.z, .z, .o, .z)),
    (2 * s ^ 3 - 2 * s ^ 2, (.z, .t, .t, .z), (.z, .z, .z, .o))]

noncomputable def twoLeavesMonos_14 (r s : ℝ) : List Mono :=
   [(- 2 * r ^ 3 + 2 * r ^ 2, (.z, .z, .z, .o), (.o, .o, .t, .z)),
    (2 * r ^ 3 - 2 * r ^ 2, (.z, .z, .o, .z), (.o, .o, .o, .o)),
    (2 * r ^ 2 * s - 2 * r * s, (.z, .z, .o, .o), (.o, .o, .o, .z)),
    (- 2 * r ^ 2 * s + 2 * r * s, (.z, .z, .t, .z), (.o, .o, .z, .o)),
    (2 * r ^ 2 * s + 2 * r * s, (.z, .o, .z, .o), (.o, .z, .t, .z)),
    (- 2 * r ^ 2 * s - 2 * r * s, (.z, .o, .o, .z), (.o, .z, .o, .o)),
    (- 2 * r * s ^ 2 + 2 * r * s, (.z, .o, .o, .o), (.o, .z, .o, .z)),
    (2 * r * s ^ 2 - 2 * r * s, (.z, .o, .t, .z), (.o, .z, .z, .o)),
    (2 * r ^ 2 * s - 2 * r * s, (.o, .z, .z, .o), (.z, .o, .t, .z)),
    (- 2 * r ^ 2 * s + 2 * r * s, (.o, .z, .o, .z), (.z, .o, .o, .o)),
    (- 2 * r * s ^ 2 - 2 * r * s, (.o, .z, .o, .o), (.z, .o, .o, .z)),
    (2 * r * s ^ 2 + 2 * r * s, (.o, .z, .t, .z), (.z, .o, .z, .o)),
    (- 2 * r * s ^ 2 + 2 * r * s, (.o, .o, .z, .o), (.z, .z, .t, .z)),
    (2 * r * s ^ 2 - 2 * r * s, (.o, .o, .o, .z), (.z, .z, .o, .o)),
    (2 * s ^ 3 - 2 * s ^ 2, (.o, .o, .o, .o), (.z, .z, .o, .z)),
    (- 2 * s ^ 3 + 2 * s ^ 2, (.o, .o, .t, .z), (.z, .z, .z, .o))]

noncomputable def twoLeavesMonos_15 (r s : ℝ) : List Mono :=
   [(2 * r ^ 3 - 2 * r ^ 2, (.z, .o, .z, .z), (.o, .o, .o, .o)),
    (- 2 * r ^ 2 * s + 2 * r * s, (.z, .o, .z, .o), (.o, .o, .o, .z)),
    (- 2 * r ^ 2 * s - 2 * r * s, (.z, .o, .o, .z), (.o, .o, .z, .o)),
    (2 * r * s ^ 2 - 2 * r * s, (.z, .o, .o, .o), (.o, .o, .z, .z)),
    (- 2 * r ^ 2 * s + 2 * r * s, (.z, .t, .z, .z), (.o, .z, .o, .o)),
    (2 * r * s ^ 2 + 2 * r * s, (.z, .t, .z, .o), (.o, .z, .o, .z)),
    (2 * r * s ^ 2 - 2 * r * s, (.z, .t, .o, .z), (.o, .z, .z, .o)),
    (- 2 * s ^ 3 + 2 * s ^ 2, (.z, .t, .o, .o), (.o, .z, .z, .z)),
    (- 2 * r ^ 3 + 2 * r ^ 2, (.o, .z, .z, .z), (.z, .t, .o, .o)),
    (2 * r ^ 2 * s - 2 * r * s, (.o, .z, .z, .o), (.z, .t, .o, .z)),
    (2 * r ^ 2 * s + 2 * r * s, (.o, .z, .o, .z), (.z, .t, .z, .o)),
    (- 2 * r * s ^ 2 + 2 * r * s, (.o, .z, .o, .o), (.z, .t, .z, .z)),
    (2 * r ^ 2 * s - 2 * r * s, (.o, .o, .z, .z), (.z, .o, .o, .o)),
    (- 2 * r * s ^ 2 - 2 * r * s, (.o, .o, .z, .o), (.z, .o, .o, .z)),
    (- 2 * r * s ^ 2 + 2 * r * s, (.o, .o, .o, .z), (.z, .o, .z, .o)),
    (2 * s ^ 3 - 2 * s ^ 2, (.o, .o, .o, .o), (.z, .o, .z, .z))]

noncomputable def twoLeavesMonos_16 (r s : ℝ) : List Mono :=
   [(- 2 * r ^ 3 + 2 * r ^ 2, (.z, .o, .z, .z), (.o, .o, .t, .z)),
    (4 * r ^ 2 * s, (.z, .o, .o, .z), (.o, .o, .o, .z)),
    (- 2 * r * s ^ 2 + 2 * r * s, (.z, .o, .t, .z), (.o, .o, .z, .z)),
    (2 * r ^ 2 * s - 2 * r * s, (.z, .t, .z, .z), (.o, .z, .t, .z)),
    (- 4 * r * s ^ 2, (.z, .t, .o, .z), (.o, .z, .o, .z)),
    (2 * s ^ 3 - 2 * s ^ 2, (.z, .t, .t, .z), (.o, .z, .z, .z)),
    (2 * r ^ 3 - 2 * r ^ 2, (.o, .z, .z, .z), (.z, .t, .t, .z)),
    (- 4 * r ^ 2 * s, (.o, .z, .o, .z), (.z, .t, .o, .z)),
    (2 * r * s ^ 2 - 2 * r * s, (.o, .z, .t, .z), (.z, .t, .z, .z)),
    (- 2 * r ^ 2 * s + 2 * r * s, (.o, .o, .z, .z), (.z, .o, .t, .z)),
    (4 * r * s ^ 2, (.o, .o, .o, .z), (.z, .o, .o, .z)),
    (- 2 * s ^ 3 + 2 * s ^ 2, (.o, .o, .t, .z), (.z, .o, .z, .z))]

noncomputable def twoLeavesMonos_17 (r s : ℝ) : List Mono :=
   [(r ^ 4 - 2 * r ^ 3 + r ^ 2, (.z, .z, .z, .z), (.t, .z, .z, .t)),
    (- 2 * r ^ 3 * s + 2 * r ^ 2 * s, (.z, .z, .z, .o), (.t, .z, .z, .o)),
    (r ^ 2 * s ^ 2 - r ^ 2 * s - r * s ^ 2 + r * s, (.z, .z, .z, .t), (.t, .z, .z, .z)),
    (- 2 * r ^ 3 * s + 2 * r ^ 2 * s, (.o, .z, .z, .z), (.o, .z, .z, .t)),
    (4 * r ^ 2 * s ^ 2, (.o, .z, .z, .o), (.o, .z, .z, .o)),
    (- 2 * r * s ^ 3 + 2 * r * s ^ 2, (.o, .z, .z, .t), (.o, .z, .z, .z)),
    (r ^ 2 * s ^ 2 - r ^ 2 * s - r * s ^ 2 + r * s, (.t, .z, .z, .z), (.z, .z, .z, .t)),
    (- 2 * r * s ^ 3 + 2 * r * s ^ 2, (.t, .z, .z, .o), (.z, .z, .z, .o)),
    (s ^ 4 - 2 * s ^ 3 + s ^ 2, (.t, .z, .z, .t), (.z, .z, .z, .z))]

noncomputable def twoLeavesMonos_18 (r s : ℝ) : List Mono :=
   [(- 2 * r ^ 4 + 4 * r ^ 3 - 2 * r ^ 2, (.z, .z, .z, .z), (.t, .z, .o, .o)),
    (2 * r ^ 3 * s - 2 * r ^ 2 * s, (.z, .z, .z, .o), (.t, .z, .o, .z)),
    (2 * r ^ 3 * s - 2 * r ^ 2 * s, (.z, .z, .o, .z), (.t, .z, .z, .o)),
    (- 2 * r ^ 2 * s ^ 2 + 2 * r ^ 2 * s + 2 * r * s ^ 2 - 2 * r * s, (.z, .z, .o, .o), (.t, .z, .z, .z)),
    (4 * r ^ 3 * s - 4 * r ^ 2 * s, (.o, .z, .z, .z), (.o, .z, .o, .o)),
    (- 4 * r ^ 2 * s ^ 2, (.o, .z, .z, .o), (.o, .z, .o, .z)),
    (- 4 * r ^ 2 * s ^ 2, (.o, .z, .o, .z), (.o, .z, .z, .o)),
    (4 * r * s ^ 3 - 4 * r * s ^ 2, (.o, .z, .o, .o), (.o, .z, .z, .z)),
    (- 2 * r ^ 2 * s ^ 2 + 2 * r ^ 2 * s + 2 * r * s ^ 2 - 2 * r * s, (.t, .z, .z, .z), (.z, .z, .o, .o)),
    (2 * r * s ^ 3 - 2 * r * s ^ 2, (.t, .z, .z, .o), (.z, .z, .o, .z)),
    (2 * r * s ^ 3 - 2 * r * s ^ 2, (.t, .z, .o, .z), (.z, .z, .z, .o)),
    (- 2 * s ^ 4 + 4 * s ^ 3 - 2 * s ^ 2, (.t, .z, .o, .o), (.z, .z, .z, .z))]

noncomputable def twoLeavesMonos_19 (r s : ℝ) : List Mono :=
   [(2 * r ^ 2 - 2 * r, (.z, .o, .z, .o), (.t, .z, .o, .o)),
    (- 2 * r * s, (.z, .o, .z, .t), (.t, .z, .o, .z)),
    (- 2 * r ^ 2 + 2 * r, (.z, .o, .o, .z), (.t, .z, .z, .t)),
    (2 * r * s, (.z, .o, .o, .o), (.t, .z, .z, .o)),
    (- 2 * r ^ 2 + 2 * r, (.o, .z, .z, .o), (.o, .o, .o, .o)),
    (2 * r * s, (.o, .z, .z, .t), (.o, .o, .o, .z)),
    (2 * r ^ 2 - 2 * r, (.o, .z, .o, .z), (.o, .o, .z, .t)),
    (- 2 * r * s, (.o, .z, .o, .o), (.o, .o, .z, .o)),
    (- 2 * r * s, (.o, .o, .z, .o), (.o, .z, .o, .o)),
    (2 * s ^ 2 - 2 * s, (.o, .o, .z, .t), (.o, .z, .o, .z)),
    (2 * r * s, (.o, .o, .o, .z), (.o, .z, .z, .t)),
    (- 2 * s ^ 2 + 2 * s, (.o, .o, .o, .o), (.o, .z, .z, .o)),
    (2 * r * s, (.t, .z, .z, .o), (.z, .o, .o, .o)),
    (- 2 * s ^ 2 + 2 * s, (.t, .z, .z, .t), (.z, .o, .o, .z)),
    (- 2 * r * s, (.t, .z, .o, .z), (.z, .o, .z, .t)),
    (2 * s ^ 2 - 2 * s, (.t, .z, .o, .o), (.z, .o, .z, .o))]

noncomputable def twoLeavesMonos_20 (r s : ℝ) : List Mono :=
   [(2 * r ^ 3 - 2 * r ^ 2, (.z, .z, .z, .o), (.o, .o, .o, .o)),
    (- 2 * r ^ 2 * s + 2 * r * s, (.z, .z, .z, .t), (.o, .o, .o, .z)),
    (- 2 * r ^ 3 + 2 * r ^ 2, (.z, .z, .o, .z), (.o, .o, .z, .t)),
    (2 * r ^ 2 * s - 2 * r * s, (.z, .z, .o, .o), (.o, .o, .z, .o)),
    (- 2 * r ^ 2 * s + 2 * r * s, (.z, .o, .z, .o), (.o, .z, .o, .o)),
    (2 * r * s ^ 2 + 2 * r * s, (.z, .o, .z, .t), (.o, .z, .o, .z)),
    (2 * r ^ 2 * s - 2 * r * s, (.z, .o, .o, .z), (.o, .z, .z, .t)),
    (- 2 * r * s ^ 2 - 2 * r * s, (.z, .o, .o, .o), (.o, .z, .z, .o)),
    (- 2 * r ^ 2 * s - 2 * r * s, (.o, .z, .z, .o), (.z, .o, .o, .o)),
    (2 * r * s ^ 2 - 2 * r * s, (.o, .z, .z, .t), (.z, .o, .o, .z)),
    (2 * r ^ 2 * s + 2 * r * s, (.o, .z, .o, .z), (.z, .o, .z, .t)),
    (- 2 * r * s ^ 2 + 2 * r * s, (.o, .z, .o, .o), (.z, .o, .z, .o)),
    (2 * r * s ^ 2 - 2 * r * s, (.o, .o, .z, .o), (.z, .z, .o, .o)),
    (- 2 * s ^ 3 + 2 * s ^ 2, (.o, .o, .z, .t), (.z, .z, .o, .z)),
    (- 2 * r * s ^ 2 + 2 * r * s, (.o, .o, .o, .z), (.z, .z, .z, .t)),
    (2 * s ^ 3 - 2 * s ^ 2, (.o, .o, .o, .o), (.z, .z, .z, .o))]

noncomputable def twoLeavesMonos_21 (r s : ℝ) : List Mono :=
   [(- 2 * r ^ 3 + 2 * r ^ 2, (.z, .z, .z, .o), (.t, .z, .o, .o)),
    (2 * r ^ 2 * s - 2 * r * s, (.z, .z, .z, .t), (.t, .z, .o, .z)),
    (2 * r ^ 3 - 2 * r ^ 2, (.z, .z, .o, .z), (.t, .z, .z, .t)),
    (- 2 * r ^ 2 * s + 2 * r * s, (.z, .z, .o, .o), (.t, .z, .z, .o)),
    (4 * r ^ 2 * s, (.o, .z, .z, .o), (.o, .z, .o, .o)),
    (- 4 * r * s ^ 2, (.o, .z, .z, .t), (.o, .z, .o, .z)),
    (- 4 * r ^ 2 * s, (.o, .z, .o, .z), (.o, .z, .z, .t)),
    (4 * r * s ^ 2, (.o, .z, .o, .o), (.o, .z, .z, .o)),
    (- 2 * r * s ^ 2 + 2 * r * s, (.t, .z, .z, .o), (.z, .z, .o, .o)),
    (2 * s ^ 3 - 2 * s ^ 2, (.t, .z, .z, .t), (.z, .z, .o, .z)),
    (2 * r * s ^ 2 - 2 * r * s, (.t, .z, .o, .z), (.z, .z, .z, .t)),
    (- 2 * s ^ 3 + 2 * s ^ 2, (.t, .z, .o, .o), (.z, .z, .z, .o))]

noncomputable def twoLeavesMonos_22 (r s : ℝ) : List Mono :=
   [(2 * r ^ 3 - 2 * r ^ 2, (.z, .o, .z, .z), (.t, .z, .z, .t)),
    (- 4 * r ^ 2 * s, (.z, .o, .z, .o), (.t, .z, .z, .o)),
    (2 * r * s ^ 2 - 2 * r * s, (.z, .o, .z, .t), (.t, .z, .z, .z)),
    (- 2 * r ^ 3 + 2 * r ^ 2, (.o, .z, .z, .z), (.o, .o, .z, .t)),
    (4 * r ^ 2 * s, (.o, .z, .z, .o), (.o, .o, .z, .o)),
    (- 2 * r * s ^ 2 + 2 * r * s, (.o, .z, .z, .t), (.o, .o, .z, .z)),
    (- 2 * r ^ 2 * s + 2 * r * s, (.o, .o, .z, .z), (.o, .z, .z, .t)),
    (4 * r * s ^ 2, (.o, .o, .z, .o), (.o, .z, .z, .o)),
    (- 2 * s ^ 3 + 2 * s ^ 2, (.o, .o, .z, .t), (.o, .z, .z, .z)),
    (2 * r ^ 2 * s - 2 * r * s, (.t, .z, .z, .z), (.z, .o, .z, .t)),
    (- 4 * r * s ^ 2, (.t, .z, .z, .o), (.z, .o, .z, .o)),
    (2 * s ^ 3 - 2 * s ^ 2, (.t, .z, .z, .t), (.z, .o, .z, .z))]

noncomputable def twoLeavesMonos_23 (r s : ℝ) : List Mono :=
   [(- 2 * r ^ 3 + 2 * r ^ 2, (.z, .o, .z, .z), (.t, .z, .o, .o)),
    (2 * r ^ 2 * s + 2 * r * s, (.z, .o, .z, .o), (.t, .z, .o, .z)),
    (2 * r ^ 2 * s - 2 * r * s, (.z, .o, .o, .z), (.t, .z, .z, .o)),
    (- 2 * r * s ^ 2 + 2 * r * s, (.z, .o, .o, .o), (.t, .z, .z, .z)),
    (2 * r ^ 3 - 2 * r ^ 2, (.o, .z, .z, .z), (.o, .o, .o, .o)),
    (- 2 * r ^ 2 * s - 2 * r * s, (.o, .z, .z, .o), (.o, .o, .o, .z)),
    (- 2 * r ^ 2 * s + 2 * r * s, (.o, .z, .o, .z), (.o, .o, .z, .o)),
    (2 * r * s ^ 2 - 2 * r * s, (.o, .z, .o, .o), (.o, .o, .z, .z)),
    (2 * r ^ 2 * s - 2 * r * s, (.o, .o, .z, .z), (.o, .z, .o, .o)),
    (- 2 * r * s ^ 2 + 2 * r * s, (.o, .o, .z, .o), (.o, .z, .o, .z)),
    (- 2 * r * s ^ 2 - 2 * r * s, (.o, .o, .o, .z), (.o, .z, .z, .o)),
    (2 * s ^ 3 - 2 * s ^ 2, (.o, .o, .o, .o), (.o, .z, .z, .z)),
    (- 2 * r ^ 2 * s + 2 * r * s, (.t, .z, .z, .z), (.z, .o, .o, .o)),
    (2 * r * s ^ 2 - 2 * r * s, (.t, .z, .z, .o), (.z, .o, .o, .z)),
    (2 * r * s ^ 2 + 2 * r * s, (.t, .z, .o, .z), (.z, .o, .z, .o)),
    (- 2 * s ^ 3 + 2 * s ^ 2, (.t, .z, .o, .o), (.z, .o, .z, .z))]

noncomputable def twoLeavesMonos_24 (r s : ℝ) : List Mono :=
   [(r ^ 4 - 2 * r ^ 3 + r ^ 2, (.z, .z, .z, .z), (.t, .z, .t, .z)),
    (- 2 * r ^ 3 * s + 2 * r ^ 2 * s, (.z, .z, .o, .z), (.t, .z, .o, .z)),
    (r ^ 2 * s ^ 2 - r ^ 2 * s - r * s ^ 2 + r * s, (.z, .z, .t, .z), (.t, .z, .z, .z)),
    (- 2 * r ^ 3 * s + 2 * r ^ 2 * s, (.o, .z, .z, .z), (.o, .z, .t, .z)),
    (4 * r ^ 2 * s ^ 2, (.o, .z, .o, .z), (.o, .z, .o, .z)),
    (- 2 * r * s ^ 3 + 2 * r * s ^ 2, (.o, .z, .t, .z), (.o, .z, .z, .z)),
    (r ^ 2 * s ^ 2 - r ^ 2 * s - r * s ^ 2 + r * s, (.t, .z, .z, .z), (.z, .z, .t, .z)),
    (- 2 * r * s ^ 3 + 2 * r * s ^ 2, (.t, .z, .o, .z), (.z, .z, .o, .z)),
    (s ^ 4 - 2 * s ^ 3 + s ^ 2, (.t, .z, .t, .z), (.z, .z, .z, .z))]

noncomputable def twoLeavesMonos_25 (r s : ℝ) : List Mono :=
   [(- 2 * r ^ 2 + 2 * r, (.z, .o, .z, .o), (.t, .z, .t, .z)),
    (2 * r ^ 2 - 2 * r, (.z, .o, .o, .z), (.t, .z, .o, .o)),
    (2 * r * s, (.z, .o, .o, .o), (.t, .z, .o, .z)),
    (- 2 * r * s, (.z, .o, .t, .z), (.t, .z, .z, .o)),
    (2 * r ^ 2 - 2 * r, (.o, .z, .z, .o), (.o, .o, .t, .z)),
    (- 2 * r ^ 2 + 2 * r, (.o, .z, .o, .z), (.o, .o, .o, .o)),
    (- 2 * r * s, (.o, .z, .o, .o), (.o, .o, .o, .z)),
    (2 * r * s, (.o, .z, .t, .z), (.o, .o, .z, .o)),
    (2 * r * s, (.o, .o, .z, .o), (.o, .z, .t, .z)),
    (- 2 * r * s, (.o, .o, .o, .z), (.o, .z, .o, .o)),
    (- 2 * s ^ 2 + 2 * s, (.o, .o, .o, .o), (.o, .z, .o, .z)),
    (2 * s ^ 2 - 2 * s, (.o, .o, .t, .z), (.o, .z, .z, .o)),
    (- 2 * r * s, (.t, .z, .z, .o), (.z, .o, .t, .z)),
    (2 * r * s, (.t, .z, .o, .z), (.z, .o, .o, .o)),
    (2 * s ^ 2 - 2 * s, (.t, .z, .o, .o), (.z, .o, .o, .z)),
    (- 2 * s ^ 2 + 2 * s, (.t, .z, .t, .z), (.z, .o, .z, .o))]

noncomputable def twoLeavesMonos_26 (r s : ℝ) : List Mono :=
   [(- 2 * r ^ 3 + 2 * r ^ 2, (.z, .z, .z, .o), (.o, .o, .t, .z)),
    (2 * r ^ 3 - 2 * r ^ 2, (.z, .z, .o, .z), (.o, .o, .o, .o)),
    (2 * r ^ 2 * s - 2 * r * s, (.z, .z, .o, .o), (.o, .o, .o, .z)),
    (- 2 * r ^ 2 * s + 2 * r * s, (.z, .z, .t, .z), (.o, .o, .z, .o)),
    (2 * r ^ 2 * s - 2 * r * s, (.z, .o, .z, .o), (.o, .z, .t, .z)),
    (- 2 * r ^ 2 * s + 2 * r * s, (.z, .o, .o, .z), (.o, .z, .o, .o)),
    (- 2 * r * s ^ 2 - 2 * r * s, (.z, .o, .o, .o), (.o, .z, .o, .z)),
    (2 * r * s ^ 2 + 2 * r * s, (.z, .o, .t, .z), (.o, .z, .z, .o)),
    (2 * r ^ 2 * s + 2 * r * s, (.o, .z, .z, .o), (.z, .o, .t, .z)),
    (- 2 * r ^ 2 * s - 2 * r * s, (.o, .z, .o, .z), (.z, .o, .o, .o)),
    (- 2 * r * s ^ 2 + 2 * r * s, (.o, .z, .o, .o), (.z, .o, .o, .z)),
    (2 * r * s ^ 2 - 2 * r * s, (.o, .z, .t, .z), (.z, .o, .z, .o)),
    (- 2 * r * s ^ 2 + 2 * r * s, (.o, .o, .z, .o), (.z, .z, .t, .z)),
    (2 * r * s ^ 2 - 2 * r * s, (.o, .o, .o, .z), (.z, .z, .o, .o)),
    (2 * s ^ 3 - 2 * s ^ 2, (.o, .o, .o, .o), (.z, .z, .o, .z)),
    (- 2 * s ^ 3 + 2 * s ^ 2, (.o, .o, .t, .z), (.z, .z, .z, .o))]

noncomputable def twoLeavesMonos_27 (r s : ℝ) : List Mono :=
   [(2 * r ^ 3 - 2 * r ^ 2, (.z, .z, .z, .o), (.t, .z, .t, .z)),
    (- 2 * r ^ 3 + 2 * r ^ 2, (.z, .z, .o, .z), (.t, .z, .o, .o)),
    (- 2 * r ^ 2 * s + 2 * r * s, (.z, .z, .o, .o), (.t, .z, .o, .z)),
    (2 * r ^ 2 * s - 2 * r * s, (.z, .z, .t, .z), (.t, .z, .z, .o)),
    (- 4 * r ^ 2 * s, (.o, .z, .z, .o), (.o, .z, .t, .z)),
    (4 * r ^ 2 * s, (.o, .z, .o, .z), (.o, .z, .o, .o)),
    (4 * r * s ^ 2, (.o, .z, .o, .o), (.o, .z, .o, .z)),
    (- 4 * r * s ^ 2, (.o, .z, .t, .z), (.o, .z, .z, .o)),
    (2 * r * s ^ 2 - 2 * r * s, (.t, .z, .z, .o), (.z, .z, .t, .z)),
    (- 2 * r * s ^ 2 + 2 * r * s, (.t, .z, .o, .z), (.z, .z, .o, .o)),
    (- 2 * s ^ 3 + 2 * s ^ 2, (.t, .z, .o, .o), (.z, .z, .o, .z)),
    (2 * s ^ 3 - 2 * s ^ 2, (.t, .z, .t, .z), (.z, .z, .z, .o))]

noncomputable def twoLeavesMonos_28 (r s : ℝ) : List Mono :=
   [(- 2 * r ^ 3 + 2 * r ^ 2, (.z, .o, .z, .z), (.t, .z, .o, .o)),
    (2 * r ^ 2 * s - 2 * r * s, (.z, .o, .z, .o), (.t, .z, .o, .z)),
    (2 * r ^ 2 * s + 2 * r * s, (.z, .o, .o, .z), (.t, .z, .z, .o)),
    (- 2 * r * s ^ 2 + 2 * r * s, (.z, .o, .o, .o), (.t, .z, .z, .z)),
    (2 * r ^ 3 - 2 * r ^ 2, (.o, .z, .z, .z), (.o, .o, .o, .o)),
    (- 2 * r ^ 2 * s + 2 * r * s, (.o, .z, .z, .o), (.o, .o, .o, .z)),
    (- 2 * r ^ 2 * s - 2 * r * s, (.o, .z, .o, .z), (.o, .o, .z, .o)),
    (2 * r * s ^ 2 - 2 * r * s, (.o, .z, .o, .o), (.o, .o, .z, .z)),
    (2 * r ^ 2 * s - 2 * r * s, (.o, .o, .z, .z), (.o, .z, .o, .o)),
    (- 2 * r * s ^ 2 - 2 * r * s, (.o, .o, .z, .o), (.o, .z, .o, .z)),
    (- 2 * r * s ^ 2 + 2 * r * s, (.o, .o, .o, .z), (.o, .z, .z, .o)),
    (2 * s ^ 3 - 2 * s ^ 2, (.o, .o, .o, .o), (.o, .z, .z, .z)),
    (- 2 * r ^ 2 * s + 2 * r * s, (.t, .z, .z, .z), (.z, .o, .o, .o)),
    (2 * r * s ^ 2 + 2 * r * s, (.t, .z, .z, .o), (.z, .o, .o, .z)),
    (2 * r * s ^ 2 - 2 * r * s, (.t, .z, .o, .z), (.z, .o, .z, .o)),
    (- 2 * s ^ 3 + 2 * s ^ 2, (.t, .z, .o, .o), (.z, .o, .z, .z))]

noncomputable def twoLeavesMonos_29 (r s : ℝ) : List Mono :=
   [(2 * r ^ 3 - 2 * r ^ 2, (.z, .o, .z, .z), (.t, .z, .t, .z)),
    (- 4 * r ^ 2 * s, (.z, .o, .o, .z), (.t, .z, .o, .z)),
    (2 * r * s ^ 2 - 2 * r * s, (.z, .o, .t, .z), (.t, .z, .z, .z)),
    (- 2 * r ^ 3 + 2 * r ^ 2, (.o, .z, .z, .z), (.o, .o, .t, .z)),
    (4 * r ^ 2 * s, (.o, .z, .o, .z), (.o, .o, .o, .z)),
    (- 2 * r * s ^ 2 + 2 * r * s, (.o, .z, .t, .z), (.o, .o, .z, .z)),
    (- 2 * r ^ 2 * s + 2 * r * s, (.o, .o, .z, .z), (.o, .z, .t, .z)),
    (4 * r * s ^ 2, (.o, .o, .o, .z), (.o, .z, .o, .z)),
    (- 2 * s ^ 3 + 2 * s ^ 2, (.o, .o, .t, .z), (.o, .z, .z, .z)),
    (2 * r ^ 2 * s - 2 * r * s, (.t, .z, .z, .z), (.z, .o, .t, .z)),
    (- 4 * r * s ^ 2, (.t, .z, .o, .z), (.z, .o, .o, .z)),
    (2 * s ^ 3 - 2 * s ^ 2, (.t, .z, .t, .z), (.z, .o, .z, .z))]

noncomputable def twoLeavesMonos_30 (r s : ℝ) : List Mono :=
   [(1, (.z, .t, .z, .t), (.t, .z, .t, .z)),
    (- 2, (.z, .t, .o, .o), (.t, .z, .o, .o)),
    (1, (.z, .t, .t, .z), (.t, .z, .z, .t)),
    (- 2, (.o, .o, .z, .t), (.o, .o, .t, .z)),
    (4, (.o, .o, .o, .o), (.o, .o, .o, .o)),
    (- 2, (.o, .o, .t, .z), (.o, .o, .z, .t)),
    (1, (.t, .z, .z, .t), (.z, .t, .t, .z)),
    (- 2, (.t, .z, .o, .o), (.z, .t, .o, .o)),
    (1, (.t, .z, .t, .z), (.z, .t, .z, .t))]

noncomputable def twoLeavesMonos_31 (r s : ℝ) : List Mono :=
   [(2 * r, (.z, .o, .z, .t), (.o, .o, .t, .z)),
    (- 4 * r, (.z, .o, .o, .o), (.o, .o, .o, .o)),
    (2 * r, (.z, .o, .t, .z), (.o, .o, .z, .t)),
    (- 2 * s, (.z, .t, .z, .t), (.o, .z, .t, .z)),
    (4 * s, (.z, .t, .o, .o), (.o, .z, .o, .o)),
    (- 2 * s, (.z, .t, .t, .z), (.o, .z, .z, .t)),
    (- 2 * r, (.o, .z, .z, .t), (.z, .t, .t, .z)),
    (4 * r, (.o, .z, .o, .o), (.z, .t, .o, .o)),
    (- 2 * r, (.o, .z, .t, .z), (.z, .t, .z, .t)),
    (2 * s, (.o, .o, .z, .t), (.z, .o, .t, .z)),
    (- 4 * s, (.o, .o, .o, .o), (.z, .o, .o, .o)),
    (2 * s, (.o, .o, .t, .z), (.z, .o, .z, .t))]

noncomputable def twoLeavesMonos_32 (r s : ℝ) : List Mono :=
   [(- 2 * r, (.z, .o, .z, .t), (.t, .z, .t, .z)),
    (4 * r, (.z, .o, .o, .o), (.t, .z, .o, .o)),
    (- 2 * r, (.z, .o, .t, .z), (.t, .z, .z, .t)),
    (2 * r, (.o, .z, .z, .t), (.o, .o, .t, .z)),
    (- 4 * r, (.o, .z, .o, .o), (.o, .o, .o, .o)),
    (2 * r, (.o, .z, .t, .z), (.o, .o, .z, .t)),
    (2 * s, (.o, .o, .z, .t), (.o, .z, .t, .z)),
    (- 4 * s, (.o, .o, .o, .o), (.o, .z, .o, .o)),
    (2 * s, (.o, .o, .t, .z), (.o, .z, .z, .t)),
    (- 2 * s, (.t, .z, .z, .t), (.z, .o, .t, .z)),
    (4 * s, (.t, .z, .o, .o), (.z, .o, .o, .o)),
    (- 2 * s, (.t, .z, .t, .z), (.z, .o, .z, .t))]

noncomputable def twoLeavesMonos_33 (r s : ℝ) : List Mono :=
   [(2 * r, (.z, .t, .z, .o), (.t, .z, .o, .o)),
    (- 2 * s, (.z, .t, .z, .t), (.t, .z, .o, .z)),
    (- 2 * r, (.z, .t, .o, .z), (.t, .z, .z, .t)),
    (2 * s, (.z, .t, .o, .o), (.t, .z, .z, .o)),
    (- 4 * r, (.o, .o, .z, .o), (.o, .o, .o, .o)),
    (4 * s, (.o, .o, .z, .t), (.o, .o, .o, .z)),
    (4 * r, (.o, .o, .o, .z), (.o, .o, .z, .t)),
    (- 4 * s, (.o, .o, .o, .o), (.o, .o, .z, .o)),
    (2 * r, (.t, .z, .z, .o), (.z, .t, .o, .o)),
    (- 2 * s, (.t, .z, .z, .t), (.z, .t, .o, .z)),
    (- 2 * r, (.t, .z, .o, .z), (.z, .t, .z, .t)),
    (2 * s, (.t, .z, .o, .o), (.z, .t, .z, .o))]

noncomputable def twoLeavesMonos_34 (r s : ℝ) : List Mono :=
   [(- 2 * r, (.z, .t, .z, .o), (.t, .z, .t, .z)),
    (2 * r, (.z, .t, .o, .z), (.t, .z, .o, .o)),
    (2 * s, (.z, .t, .o, .o), (.t, .z, .o, .z)),
    (- 2 * s, (.z, .t, .t, .z), (.t, .z, .z, .o)),
    (4 * r, (.o, .o, .z, .o), (.o, .o, .t, .z)),
    (- 4 * r, (.o, .o, .o, .z), (.o, .o, .o, .o)),
    (- 4 * s, (.o, .o, .o, .o), (.o, .o, .o, .z)),
    (4 * s, (.o, .o, .t, .z), (.o, .o, .z, .o)),
    (- 2 * r, (.t, .z, .z, .o), (.z, .t, .t, .z)),
    (2 * r, (.t, .z, .o, .z), (.z, .t, .o, .o)),
    (2 * s, (.t, .z, .o, .o), (.z, .t, .o, .z)),
    (- 2 * s, (.t, .z, .t, .z), (.z, .t, .z, .o))]

noncomputable def twoLeavesMonos_35 (r s : ℝ) : List Mono :=
   [(r ^ 2 - r, (.z, .z, .z, .t), (.z, .t, .t, .z)),
    (- 2 * r ^ 2 + 2 * r, (.z, .z, .o, .o), (.z, .t, .o, .o)),
    (r ^ 2 - r, (.z, .z, .t, .z), (.z, .t, .z, .t)),
    (- 2 * r * s, (.z, .o, .z, .t), (.z, .o, .t, .z)),
    (4 * r * s, (.z, .o, .o, .o), (.z, .o, .o, .o)),
    (- 2 * r * s, (.z, .o, .t, .z), (.z, .o, .z, .t)),
    (s ^ 2 - s, (.z, .t, .z, .t), (.z, .z, .t, .z)),
    (- 2 * s ^ 2 + 2 * s, (.z, .t, .o, .o), (.z, .z, .o, .o)),
    (s ^ 2 - s, (.z, .t, .t, .z), (.z, .z, .z, .t))]

noncomputable def twoLeavesMonos_36 (r s : ℝ) : List Mono :=
   [(- 2 * r ^ 2 + 2 * r, (.z, .z, .z, .t), (.o, .o, .t, .z)),
    (4 * r ^ 2 - 4 * r, (.z, .z, .o, .o), (.o, .o, .o, .o)),
    (- 2 * r ^ 2 + 2 * r, (.z, .z, .t, .z), (.o, .o, .z, .t)),
    (2 * r * s, (.z, .o, .z, .t), (.o, .z, .t, .z)),
    (- 4 * r * s, (.z, .o, .o, .o), (.o, .z, .o, .o)),
    (2 * r * s, (.z, .o, .t, .z), (.o, .z, .z, .t)),
    (2 * r * s, (.o, .z, .z, .t), (.z, .o, .t, .z)),
    (- 4 * r * s, (.o, .z, .o, .o), (.z, .o, .o, .o)),
    (2 * r * s, (.o, .z, .t, .z), (.z, .o, .z, .t)),
    (- 2 * s ^ 2 + 2 * s, (.o, .o, .z, .t), (.z, .z, .t, .z)),
    (4 * s ^ 2 - 4 * s, (.o, .o, .o, .o), (.z, .z, .o, .o)),
    (- 2 * s ^ 2 + 2 * s, (.o, .o, .t, .z), (.z, .z, .z, .t))]

noncomputable def twoLeavesMonos_37 (r s : ℝ) : List Mono :=
   [(2 * r ^ 2 + 2 * r, (.z, .o, .z, .o), (.o, .o, .o, .o)),
    (- 2 * r * s, (.z, .o, .z, .t), (.o, .o, .o, .z)),
    (- 2 * r ^ 2 - 2 * r, (.z, .o, .o, .z), (.o, .o, .z, .t)),
    (2 * r * s, (.z, .o, .o, .o), (.o, .o, .z, .o)),
    (- 2 * r * s, (.z, .t, .z, .o), (.o, .z, .o, .o)),
    (2 * s ^ 2 + 2 * s, (.z, .t, .z, .t), (.o, .z, .o, .z)),
    (2 * r * s, (.z, .t, .o, .z), (.o, .z, .z, .t)),
    (- 2 * s ^ 2 - 2 * s, (.z, .t, .o, .o), (.o, .z, .z, .o)),
    (- 2 * r ^ 2 - 2 * r, (.o, .z, .z, .o), (.z, .t, .o, .o)),
    (2 * r * s, (.o, .z, .z, .t), (.z, .t, .o, .z)),
    (2 * r ^ 2 + 2 * r, (.o, .z, .o, .z), (.z, .t, .z, .t)),
    (- 2 * r * s, (.o, .z, .o, .o), (.z, .t, .z, .o)),
    (2 * r * s, (.o, .o, .z, .o), (.z, .o, .o, .o)),
    (- 2 * s ^ 2 - 2 * s, (.o, .o, .z, .t), (.z, .o, .o, .z)),
    (- 2 * r * s, (.o, .o, .o, .z), (.z, .o, .z, .t)),
    (2 * s ^ 2 + 2 * s, (.o, .o, .o, .o), (.z, .o, .z, .o))]

noncomputable def twoLeavesMonos_38 (r s : ℝ) : List Mono :=
   [(- 2 * r ^ 2 - 2 * r, (.z, .o, .z, .o), (.o, .o, .t, .z)),
    (2 * r ^ 2 + 2 * r, (.z, .o, .o, .z), (.o, .o, .o, .o)),
    (2 * r * s, (.z, .o, .o, .o), (.o, .o, .o, .z)),
    (- 2 * r * s, (.z, .o, .t, .z), (.o, .o, .z, .o)),
    (2 * r * s, (.z, .t, .z, .o), (.o, .z, .t, .z)),
    (- 2 * r * s, (.z, .t, .o, .z), (.o, .z, .o, .o)),
    (- 2 * s ^ 2 - 2 * s, (.z, .t, .o, .o), (.o, .z, .o, .z)),
    (2 * s ^ 2 + 2 * s, (.z, .t, .t, .z), (.o, .z, .z, .o)),
    (2 * r ^ 2 + 2 * r, (.o, .z, .z, .o), (.z, .t, .t, .z)),
    (- 2 * r ^ 2 - 2 * r, (.o, .z, .o, .z), (.z, .t, .o, .o)),
    (- 2 * r * s, (.o, .z, .o, .o), (.z, .t, .o, .z)),
    (2 * r * s, (.o, .z, .t, .z), (.z, .t, .z, .o)),
    (- 2 * r * s, (.o, .o, .z, .o), (.z, .o, .t, .z)),
    (2 * r * s, (.o, .o, .o, .z), (.z, .o, .o, .o)),
    (2 * s ^ 2 + 2 * s, (.o, .o, .o, .o), (.z, .o, .o, .z)),
    (- 2 * s ^ 2 - 2 * s, (.o, .o, .t, .z), (.z, .o, .z, .o))]

noncomputable def twoLeavesMonos_39 (r s : ℝ) : List Mono :=
   [(r ^ 2 - r, (.z, .z, .z, .t), (.t, .z, .t, .z)),
    (- 2 * r ^ 2 + 2 * r, (.z, .z, .o, .o), (.t, .z, .o, .o)),
    (r ^ 2 - r, (.z, .z, .t, .z), (.t, .z, .z, .t)),
    (- 2 * r * s, (.o, .z, .z, .t), (.o, .z, .t, .z)),
    (4 * r * s, (.o, .z, .o, .o), (.o, .z, .o, .o)),
    (- 2 * r * s, (.o, .z, .t, .z), (.o, .z, .z, .t)),
    (s ^ 2 - s, (.t, .z, .z, .t), (.z, .z, .t, .z)),
    (- 2 * s ^ 2 + 2 * s, (.t, .z, .o, .o), (.z, .z, .o, .o)),
    (s ^ 2 - s, (.t, .z, .t, .z), (.z, .z, .z, .t))]

noncomputable def twoLeavesMonos_40 (r s : ℝ) : List Mono :=
   [(- 2 * r ^ 2 - 2 * r, (.z, .o, .z, .o), (.t, .z, .o, .o)),
    (2 * r * s, (.z, .o, .z, .t), (.t, .z, .o, .z)),
    (2 * r ^ 2 + 2 * r, (.z, .o, .o, .z), (.t, .z, .z, .t)),
    (- 2 * r * s, (.z, .o, .o, .o), (.t, .z, .z, .o)),
    (2 * r ^ 2 + 2 * r, (.o, .z, .z, .o), (.o, .o, .o, .o)),
    (- 2 * r * s, (.o, .z, .z, .t), (.o, .o, .o, .z)),
    (- 2 * r ^ 2 - 2 * r, (.o, .z, .o, .z), (.o, .o, .z, .t)),
    (2 * r * s, (.o, .z, .o, .o), (.o, .o, .z, .o)),
    (2 * r * s, (.o, .o, .z, .o), (.o, .z, .o, .o)),
    (- 2 * s ^ 2 - 2 * s, (.o, .o, .z, .t), (.o, .z, .o, .z)),
    (- 2 * r * s, (.o, .o, .o, .z), (.o, .z, .z, .t)),
    (2 * s ^ 2 + 2 * s, (.o, .o, .o, .o), (.o, .z, .z, .o)),
    (- 2 * r * s, (.t, .z, .z, .o), (.z, .o, .o, .o)),
    (2 * s ^ 2 + 2 * s, (.t, .z, .z, .t), (.z, .o, .o, .z)),
    (2 * r * s, (.t, .z, .o, .z), (.z, .o, .z, .t)),
    (- 2 * s ^ 2 - 2 * s, (.t, .z, .o, .o), (.z, .o, .z, .o))]

noncomputable def twoLeavesMonos_41 (r s : ℝ) : List Mono :=
   [(2 * r ^ 2 + 2 * r, (.z, .o, .z, .o), (.t, .z, .t, .z)),
    (- 2 * r ^ 2 - 2 * r, (.z, .o, .o, .z), (.t, .z, .o, .o)),
    (- 2 * r * s, (.z, .o, .o, .o), (.t, .z, .o, .z)),
    (2 * r * s, (.z, .o, .t, .z), (.t, .z, .z, .o)),
    (- 2 * r ^ 2 - 2 * r, (.o, .z, .z, .o), (.o, .o, .t, .z)),
    (2 * r ^ 2 + 2 * r, (.o, .z, .o, .z), (.o, .o, .o, .o)),
    (2 * r * s, (.o, .z, .o, .o), (.o, .o, .o, .z)),
    (- 2 * r * s, (.o, .z, .t, .z), (.o, .o, .z, .o)),
    (- 2 * r * s, (.o, .o, .z, .o), (.o, .z, .t, .z)),
    (2 * r * s, (.o, .o, .o, .z), (.o, .z, .o, .o)),
    (2 * s ^ 2 + 2 * s, (.o, .o, .o, .o), (.o, .z, .o, .z)),
    (- 2 * s ^ 2 - 2 * s, (.o, .o, .t, .z), (.o, .z, .z, .o)),
    (2 * r * s, (.t, .z, .z, .o), (.z, .o, .t, .z)),
    (- 2 * r * s, (.t, .z, .o, .z), (.z, .o, .o, .o)),
    (- 2 * s ^ 2 - 2 * s, (.t, .z, .o, .o), (.z, .o, .o, .z)),
    (2 * s ^ 2 + 2 * s, (.t, .z, .t, .z), (.z, .o, .z, .o))]

noncomputable def twoLeavesMonos_42 (r s : ℝ) : List Mono :=
   [(r ^ 2 - r, (.z, .t, .z, .z), (.t, .z, .z, .t)),
    (- 2 * r * s, (.z, .t, .z, .o), (.t, .z, .z, .o)),
    (s ^ 2 - s, (.z, .t, .z, .t), (.t, .z, .z, .z)),
    (- 2 * r ^ 2 + 2 * r, (.o, .o, .z, .z), (.o, .o, .z, .t)),
    (4 * r * s, (.o, .o, .z, .o), (.o, .o, .z, .o)),
    (- 2 * s ^ 2 + 2 * s, (.o, .o, .z, .t), (.o, .o, .z, .z)),
    (r ^ 2 - r, (.t, .z, .z, .z), (.z, .t, .z, .t)),
    (- 2 * r * s, (.t, .z, .z, .o), (.z, .t, .z, .o)),
    (s ^ 2 - s, (.t, .z, .z, .t), (.z, .t, .z, .z))]

noncomputable def twoLeavesMonos_43 (r s : ℝ) : List Mono :=
   [(- 2 * r ^ 2 + 2 * r, (.z, .t, .z, .z), (.t, .z, .o, .o)),
    (2 * r * s, (.z, .t, .z, .o), (.t, .z, .o, .z)),
    (2 * r * s, (.z, .t, .o, .z), (.t, .z, .z, .o)),
    (- 2 * s ^ 2 + 2 * s, (.z, .t, .o, .o), (.t, .z, .z, .z)),
    (4 * r ^ 2 - 4 * r, (.o, .o, .z, .z), (.o, .o, .o, .o)),
    (- 4 * r * s, (.o, .o, .z, .o), (.o, .o, .o, .z)),
    (- 4 * r * s, (.o, .o, .o, .z), (.o, .o, .z, .o)),
    (4 * s ^ 2 - 4 * s, (.o, .o, .o, .o), (.o, .o, .z, .z)),
    (- 2 * r ^ 2 + 2 * r, (.t, .z, .z, .z), (.z, .t, .o, .o)),
    (2 * r * s, (.t, .z, .z, .o), (.z, .t, .o, .z)),
    (2 * r * s, (.t, .z, .o, .z), (.z, .t, .z, .o)),
    (- 2 * s ^ 2 + 2 * s, (.t, .z, .o, .o), (.z, .t, .z, .z))]

noncomputable def twoLeavesMonos_44 (r s : ℝ) : List Mono :=
   [(r ^ 2 - r, (.z, .t, .z, .z), (.t, .z, .t, .z)),
    (- 2 * r * s, (.z, .t, .o, .z), (.t, .z, .o, .z)),
    (s ^ 2 - s, (.z, .t, .t, .z), (.t, .z, .z, .z)),
    (- 2 * r ^ 2 + 2 * r, (.o, .o, .z, .z), (.o, .o, .t, .z)),
    (4 * r * s, (.o, .o, .o, .z), (.o, .o, .o, .z)),
    (- 2 * s ^ 2 + 2 * s, (.o, .o, .t, .z), (.o, .o, .z, .z)),
    (r ^ 2 - r, (.t, .z, .z, .z), (.z, .t, .t, .z)),
    (- 2 * r * s, (.t, .z, .o, .z), (.z, .t, .o, .z)),
    (s ^ 2 - s, (.t, .z, .t, .z), (.z, .t, .z, .z))]

noncomputable def twoLeavesRight (E k : Fin 4 → ℝ) (w r s : ℝ) : List (ℝ × List Mono) :=
  [(E 0 ^ 2, twoLeavesMonos_0 r s), (E 0 * E 1, twoLeavesMonos_1 r s), (E 0 * E 2, twoLeavesMonos_2 r s), (E 0 * E 3, twoLeavesMonos_3 r s), (E 0 * w, twoLeavesMonos_4 r s),
      (E 0 * k 0, twoLeavesMonos_5 r s), (E 0 * k 1, twoLeavesMonos_6 r s), (E 0 * k 2, twoLeavesMonos_7 r s), (E 0 * k 3, twoLeavesMonos_8 r s), (E 1 ^ 2, twoLeavesMonos_9 r
      s), (E 1 * E 2, twoLeavesMonos_10 r s), (E 1 * E 3, twoLeavesMonos_11 r s), (E 1 * w, twoLeavesMonos_12 r s), (E 1 * k 0, twoLeavesMonos_13 r s), (E 1 * k 1,
      twoLeavesMonos_14 r s), (E 1 * k 2, twoLeavesMonos_15 r s), (E 1 * k 3, twoLeavesMonos_16 r s), (E 2 ^ 2, twoLeavesMonos_17 r s), (E 2 * E 3, twoLeavesMonos_18 r s), (E
      2 * w, twoLeavesMonos_19 r s), (E 2 * k 0, twoLeavesMonos_20 r s), (E 2 * k 1, twoLeavesMonos_21 r s), (E 2 * k 2, twoLeavesMonos_22 r s), (E 2 * k 3, twoLeavesMonos_23
      r s), (E 3 ^ 2, twoLeavesMonos_24 r s), (E 3 * w, twoLeavesMonos_25 r s), (E 3 * k 0, twoLeavesMonos_26 r s), (E 3 * k 1, twoLeavesMonos_27 r s), (E 3 * k 2,
      twoLeavesMonos_28 r s), (E 3 * k 3, twoLeavesMonos_29 r s), (w ^ 2, twoLeavesMonos_30 r s), (w * k 0, twoLeavesMonos_31 r s), (w * k 1, twoLeavesMonos_32 r s), (w * k 2,
      twoLeavesMonos_33 r s), (w * k 3, twoLeavesMonos_34 r s), (k 0 ^ 2, twoLeavesMonos_35 r s), (k 0 * k 1, twoLeavesMonos_36 r s), (k 0 * k 2, twoLeavesMonos_37 r s), (k 0
      * k 3, twoLeavesMonos_38 r s), (k 1 ^ 2, twoLeavesMonos_39 r s), (k 1 * k 2, twoLeavesMonos_40 r s), (k 1 * k 3, twoLeavesMonos_41 r s), (k 2 ^ 2, twoLeavesMonos_42 r
      s), (k 2 * k 3, twoLeavesMonos_43 r s), (k 3 ^ 2, twoLeavesMonos_44 r s)]

noncomputable def cp_0 (a b : Fin 4 → ℝ) : ℝ := y4_0 a b

theorem cp_0_eq (a b : Fin 4 → ℝ) : cp_0 a b =
    a 0 ^ 2 * b 1 ^ 2 + a 0 ^ 2 * b 1 * b 2 + a 0 ^ 2 * b 1 * b 3 + a 0 ^ 2 * b 1 - 2 * a 0 * a 1 * b 0 * b 1 - a 0
      * a 1 * b 0 * b 2 - a 0 * a 1 * b 0 * b 3 - a 0 * a 1 * b 1 * b 2 - a 0 * a 1 * b 1 * b 3 - a 0 * a 1 * b 2 ^
      2 - 2 * a 0 * a 1 * b 2 * b 3 - a 0 * a 1 * b 2 - a 0 * a 1 * b 3 ^ 2 - a 0 * a 1 * b 3 - a 0 * a 2 * b 0 * b
      1 + a 0 * a 2 * b 1 ^ 2 + a 0 * a 2 * b 1 * b 2 + a 0 * a 2 * b 1 * b 3 + a 0 * a 2 * b 1 - a 0 * a 3 * b 0 *
      b 1 + a 0 * a 3 * b 1 ^ 2 + a 0 * a 3 * b 1 * b 2 + a 0 * a 3 * b 1 * b 3 + a 0 * a 3 * b 1 + a 0 * b 1 ^ 2 +
      a 0 * b 1 * b 2 + a 0 * b 1 * b 3 + a 0 * b 1 + a 1 ^ 2 * b 0 ^ 2 + a 1 ^ 2 * b 0 * b 2 + a 1 ^ 2 * b 0 * b 3
      + a 1 ^ 2 * b 0 + a 1 * a 2 * b 0 ^ 2 - a 1 * a 2 * b 0 * b 1 + a 1 * a 2 * b 0 * b 2 + a 1 * a 2 * b 0 * b 3
      + a 1 * a 2 * b 0 + a 1 * a 3 * b 0 ^ 2 - a 1 * a 3 * b 0 * b 1 + a 1 * a 3 * b 0 * b 2 + a 1 * a 3 * b 0 * b
      3 + a 1 * a 3 * b 0 + a 1 * b 0 ^ 2 + a 1 * b 0 * b 2 + a 1 * b 0 * b 3 + a 1 * b 0 - a 2 ^ 2 * b 0 * b 1 - 2
      * a 2 * a 3 * b 0 * b 1 - a 2 * b 0 * b 1 - a 3 ^ 2 * b 0 * b 1 - a 3 * b 0 * b 1 := by
  simp only [cp_0, y4_0]
  all_goals ring

noncomputable def cq_0 (a b : Fin 4 → ℝ) : ℝ := y13_0 a b

theorem cq_0_eq (a b : Fin 4 → ℝ) : cq_0 a b =
    - a 0 ^ 2 * b 2 * b 3 - 2 * a 0 * a 1 * b 2 * b 3 + a 0 * a 2 * b 0 * b 3 + a 0 * a 2 * b 1 * b 3 - a 0 * a 2 *
      b 2 * b 3 + a 0 * a 2 * b 3 ^ 2 + a 0 * a 2 * b 3 + a 0 * a 3 * b 0 * b 2 + a 0 * a 3 * b 1 * b 2 + a 0 * a 3
      * b 2 ^ 2 - a 0 * a 3 * b 2 * b 3 + a 0 * a 3 * b 2 - a 0 * b 2 * b 3 - a 1 ^ 2 * b 2 * b 3 + a 1 * a 2 * b 0
      * b 3 + a 1 * a 2 * b 1 * b 3 - a 1 * a 2 * b 2 * b 3 + a 1 * a 2 * b 3 ^ 2 + a 1 * a 2 * b 3 + a 1 * a 3 * b
      0 * b 2 + a 1 * a 3 * b 1 * b 2 + a 1 * a 3 * b 2 ^ 2 - a 1 * a 3 * b 2 * b 3 + a 1 * a 3 * b 2 - a 1 * b 2 *
      b 3 + a 2 ^ 2 * b 0 * b 3 + a 2 ^ 2 * b 1 * b 3 + a 2 ^ 2 * b 3 ^ 2 + a 2 ^ 2 * b 3 - a 2 * a 3 * b 0 ^ 2 - 2
      * a 2 * a 3 * b 0 * b 1 - a 2 * a 3 * b 0 * b 2 - a 2 * a 3 * b 0 * b 3 - a 2 * a 3 * b 0 - a 2 * a 3 * b 1 ^
      2 - a 2 * a 3 * b 1 * b 2 - a 2 * a 3 * b 1 * b 3 - a 2 * a 3 * b 1 - 2 * a 2 * a 3 * b 2 * b 3 + a 2 * b 0 *
      b 3 + a 2 * b 1 * b 3 + a 2 * b 3 ^ 2 + a 2 * b 3 + a 3 ^ 2 * b 0 * b 2 + a 3 ^ 2 * b 1 * b 2 + a 3 ^ 2 * b 2
      ^ 2 + a 3 ^ 2 * b 2 + a 3 * b 0 * b 2 + a 3 * b 1 * b 2 + a 3 * b 2 ^ 2 + a 3 * b 2 := by
  simp only [cq_0, y13_0]
  all_goals ring

noncomputable def ce_0 (a b : Fin 4 → ℝ) : ℝ := y7_0 a b

theorem ce_0_eq (a b : Fin 4 → ℝ) : ce_0 a b =
    a 0 ^ 2 * b 1 * b 2 + a 0 ^ 2 * b 2 ^ 2 + a 0 ^ 2 * b 2 * b 3 + a 0 ^ 2 * b 2 - a 0 * a 1 * b 0 * b 2 + a 0 * a
      1 * b 1 * b 2 + a 0 * a 1 * b 2 ^ 2 + a 0 * a 1 * b 2 * b 3 + a 0 * a 1 * b 2 - a 0 * a 2 * b 0 * b 1 - 2 * a
      0 * a 2 * b 0 * b 2 - a 0 * a 2 * b 0 * b 3 - a 0 * a 2 * b 1 ^ 2 - a 0 * a 2 * b 1 * b 2 - 2 * a 0 * a 2 * b
      1 * b 3 - a 0 * a 2 * b 1 - a 0 * a 2 * b 2 * b 3 - a 0 * a 2 * b 3 ^ 2 - a 0 * a 2 * b 3 - a 0 * a 3 * b 0 *
      b 2 + a 0 * a 3 * b 1 * b 2 + a 0 * a 3 * b 2 ^ 2 + a 0 * a 3 * b 2 * b 3 + a 0 * a 3 * b 2 + a 0 * b 1 * b 2
      + a 0 * b 2 ^ 2 + a 0 * b 2 * b 3 + a 0 * b 2 - a 1 ^ 2 * b 0 * b 2 + a 1 * a 2 * b 0 ^ 2 + a 1 * a 2 * b 0 *
      b 1 - a 1 * a 2 * b 0 * b 2 + a 1 * a 2 * b 0 * b 3 + a 1 * a 2 * b 0 - 2 * a 1 * a 3 * b 0 * b 2 - a 1 * b 0
      * b 2 + a 2 ^ 2 * b 0 ^ 2 + a 2 ^ 2 * b 0 * b 1 + a 2 ^ 2 * b 0 * b 3 + a 2 ^ 2 * b 0 + a 2 * a 3 * b 0 ^ 2 +
      a 2 * a 3 * b 0 * b 1 - a 2 * a 3 * b 0 * b 2 + a 2 * a 3 * b 0 * b 3 + a 2 * a 3 * b 0 + a 2 * b 0 ^ 2 + a 2
      * b 0 * b 1 + a 2 * b 0 * b 3 + a 2 * b 0 - a 3 ^ 2 * b 0 * b 2 - a 3 * b 0 * b 2 := by
  simp only [ce_0, y7_0]
  all_goals ring

noncomputable def cf_0 (a b : Fin 4 → ℝ) : ℝ := y10_0 a b

theorem cf_0_eq (a b : Fin 4 → ℝ) : cf_0 a b =
    - a 0 ^ 2 * b 1 * b 2 + a 0 * a 1 * b 0 * b 2 - a 0 * a 1 * b 1 * b 2 + a 0 * a 1 * b 2 ^ 2 + a 0 * a 1 * b 2 *
      b 3 + a 0 * a 1 * b 2 + a 0 * a 2 * b 0 * b 1 + a 0 * a 2 * b 1 ^ 2 - a 0 * a 2 * b 1 * b 2 + a 0 * a 2 * b 1
      * b 3 + a 0 * a 2 * b 1 - 2 * a 0 * a 3 * b 1 * b 2 - a 0 * b 1 * b 2 + a 1 ^ 2 * b 0 * b 2 + a 1 ^ 2 * b 2 ^
      2 + a 1 ^ 2 * b 2 * b 3 + a 1 ^ 2 * b 2 - a 1 * a 2 * b 0 ^ 2 - a 1 * a 2 * b 0 * b 1 - a 1 * a 2 * b 0 * b 2
      - 2 * a 1 * a 2 * b 0 * b 3 - a 1 * a 2 * b 0 - 2 * a 1 * a 2 * b 1 * b 2 - a 1 * a 2 * b 1 * b 3 - a 1 * a 2
      * b 2 * b 3 - a 1 * a 2 * b 3 ^ 2 - a 1 * a 2 * b 3 + a 1 * a 3 * b 0 * b 2 - a 1 * a 3 * b 1 * b 2 + a 1 * a
      3 * b 2 ^ 2 + a 1 * a 3 * b 2 * b 3 + a 1 * a 3 * b 2 + a 1 * b 0 * b 2 + a 1 * b 2 ^ 2 + a 1 * b 2 * b 3 + a
      1 * b 2 + a 2 ^ 2 * b 0 * b 1 + a 2 ^ 2 * b 1 ^ 2 + a 2 ^ 2 * b 1 * b 3 + a 2 ^ 2 * b 1 + a 2 * a 3 * b 0 * b
      1 + a 2 * a 3 * b 1 ^ 2 - a 2 * a 3 * b 1 * b 2 + a 2 * a 3 * b 1 * b 3 + a 2 * a 3 * b 1 + a 2 * b 0 * b 1 +
      a 2 * b 1 ^ 2 + a 2 * b 1 * b 3 + a 2 * b 1 - a 3 ^ 2 * b 1 * b 2 - a 3 * b 1 * b 2 := by
  simp only [cf_0, y10_0]
  all_goals ring

noncomputable def cg_0 (a b : Fin 4 → ℝ) : ℝ := y11_0 a b

theorem cg_0_eq (a b : Fin 4 → ℝ) : cg_0 a b =
    a 0 ^ 2 * b 1 * b 3 + a 0 ^ 2 * b 2 * b 3 + a 0 ^ 2 * b 3 ^ 2 + a 0 ^ 2 * b 3 - a 0 * a 1 * b 0 * b 3 + a 0 * a
      1 * b 1 * b 3 + a 0 * a 1 * b 2 * b 3 + a 0 * a 1 * b 3 ^ 2 + a 0 * a 1 * b 3 - a 0 * a 2 * b 0 * b 3 + a 0 *
      a 2 * b 1 * b 3 + a 0 * a 2 * b 2 * b 3 + a 0 * a 2 * b 3 ^ 2 + a 0 * a 2 * b 3 - a 0 * a 3 * b 0 * b 1 - a 0
      * a 3 * b 0 * b 2 - 2 * a 0 * a 3 * b 0 * b 3 - a 0 * a 3 * b 1 ^ 2 - 2 * a 0 * a 3 * b 1 * b 2 - a 0 * a 3 *
      b 1 * b 3 - a 0 * a 3 * b 1 - a 0 * a 3 * b 2 ^ 2 - a 0 * a 3 * b 2 * b 3 - a 0 * a 3 * b 2 + a 0 * b 1 * b 3
      + a 0 * b 2 * b 3 + a 0 * b 3 ^ 2 + a 0 * b 3 - a 1 ^ 2 * b 0 * b 3 - 2 * a 1 * a 2 * b 0 * b 3 + a 1 * a 3 *
      b 0 ^ 2 + a 1 * a 3 * b 0 * b 1 + a 1 * a 3 * b 0 * b 2 - a 1 * a 3 * b 0 * b 3 + a 1 * a 3 * b 0 - a 1 * b 0
      * b 3 - a 2 ^ 2 * b 0 * b 3 + a 2 * a 3 * b 0 ^ 2 + a 2 * a 3 * b 0 * b 1 + a 2 * a 3 * b 0 * b 2 - a 2 * a 3
      * b 0 * b 3 + a 2 * a 3 * b 0 - a 2 * b 0 * b 3 + a 3 ^ 2 * b 0 ^ 2 + a 3 ^ 2 * b 0 * b 1 + a 3 ^ 2 * b 0 * b
      2 + a 3 ^ 2 * b 0 + a 3 * b 0 ^ 2 + a 3 * b 0 * b 1 + a 3 * b 0 * b 2 + a 3 * b 0 := by
  simp only [cg_0, y11_0]
  all_goals ring

noncomputable def ch_0 (a b : Fin 4 → ℝ) : ℝ := y12_0 a b

theorem ch_0_eq (a b : Fin 4 → ℝ) : ch_0 a b =
    - a 0 ^ 2 * b 1 * b 3 + a 0 * a 1 * b 0 * b 3 - a 0 * a 1 * b 1 * b 3 + a 0 * a 1 * b 2 * b 3 + a 0 * a 1 * b 3
      ^ 2 + a 0 * a 1 * b 3 - 2 * a 0 * a 2 * b 1 * b 3 + a 0 * a 3 * b 0 * b 1 + a 0 * a 3 * b 1 ^ 2 + a 0 * a 3 *
      b 1 * b 2 - a 0 * a 3 * b 1 * b 3 + a 0 * a 3 * b 1 - a 0 * b 1 * b 3 + a 1 ^ 2 * b 0 * b 3 + a 1 ^ 2 * b 2 *
      b 3 + a 1 ^ 2 * b 3 ^ 2 + a 1 ^ 2 * b 3 + a 1 * a 2 * b 0 * b 3 - a 1 * a 2 * b 1 * b 3 + a 1 * a 2 * b 2 * b
      3 + a 1 * a 2 * b 3 ^ 2 + a 1 * a 2 * b 3 - a 1 * a 3 * b 0 ^ 2 - a 1 * a 3 * b 0 * b 1 - 2 * a 1 * a 3 * b 0
      * b 2 - a 1 * a 3 * b 0 * b 3 - a 1 * a 3 * b 0 - a 1 * a 3 * b 1 * b 2 - 2 * a 1 * a 3 * b 1 * b 3 - a 1 * a
      3 * b 2 ^ 2 - a 1 * a 3 * b 2 * b 3 - a 1 * a 3 * b 2 + a 1 * b 0 * b 3 + a 1 * b 2 * b 3 + a 1 * b 3 ^ 2 + a
      1 * b 3 - a 2 ^ 2 * b 1 * b 3 + a 2 * a 3 * b 0 * b 1 + a 2 * a 3 * b 1 ^ 2 + a 2 * a 3 * b 1 * b 2 - a 2 * a
      3 * b 1 * b 3 + a 2 * a 3 * b 1 - a 2 * b 1 * b 3 + a 3 ^ 2 * b 0 * b 1 + a 3 ^ 2 * b 1 ^ 2 + a 3 ^ 2 * b 1 *
      b 2 + a 3 ^ 2 * b 1 + a 3 * b 0 * b 1 + a 3 * b 1 ^ 2 + a 3 * b 1 * b 2 + a 3 * b 1 := by
  simp only [ch_0, y12_0]
  all_goals ring

noncomputable def ca_0 (a b : Fin 4 → ℝ) : ℝ := y11_0 a b + y12_0 a b + y13_0 a b

theorem ca_0_eq (a b : Fin 4 → ℝ) : ca_0 a b =
    a 0 ^ 2 * b 3 ^ 2 + a 0 ^ 2 * b 3 + 2 * a 0 * a 1 * b 3 ^ 2 + 2 * a 0 * a 1 * b 3 + 2 * a 0 * a 2 * b 3 ^ 2 + 2
      * a 0 * a 2 * b 3 - 2 * a 0 * a 3 * b 0 * b 3 - 2 * a 0 * a 3 * b 1 * b 3 - 2 * a 0 * a 3 * b 2 * b 3 + a 0 *
      b 3 ^ 2 + a 0 * b 3 + a 1 ^ 2 * b 3 ^ 2 + a 1 ^ 2 * b 3 + 2 * a 1 * a 2 * b 3 ^ 2 + 2 * a 1 * a 2 * b 3 - 2 *
      a 1 * a 3 * b 0 * b 3 - 2 * a 1 * a 3 * b 1 * b 3 - 2 * a 1 * a 3 * b 2 * b 3 + a 1 * b 3 ^ 2 + a 1 * b 3 + a
      2 ^ 2 * b 3 ^ 2 + a 2 ^ 2 * b 3 - 2 * a 2 * a 3 * b 0 * b 3 - 2 * a 2 * a 3 * b 1 * b 3 - 2 * a 2 * a 3 * b 2
      * b 3 + a 2 * b 3 ^ 2 + a 2 * b 3 + a 3 ^ 2 * b 0 ^ 2 + 2 * a 3 ^ 2 * b 0 * b 1 + 2 * a 3 ^ 2 * b 0 * b 2 + a
      3 ^ 2 * b 0 + a 3 ^ 2 * b 1 ^ 2 + 2 * a 3 ^ 2 * b 1 * b 2 + a 3 ^ 2 * b 1 + a 3 ^ 2 * b 2 ^ 2 + a 3 ^ 2 * b 2
      + a 3 * b 0 ^ 2 + 2 * a 3 * b 0 * b 1 + 2 * a 3 * b 0 * b 2 + a 3 * b 0 + a 3 * b 1 ^ 2 + 2 * a 3 * b 1 * b 2
      + a 3 * b 1 + a 3 * b 2 ^ 2 + a 3 * b 2 := by
  simp only [ca_0, y11_0, y12_0, y13_0]
  all_goals ring

noncomputable def cb_0 (a b : Fin 4 → ℝ) : ℝ := y7_0 a b + y10_0 a b + y13_0 a b

theorem cb_0_eq (a b : Fin 4 → ℝ) : cb_0 a b =
    a 0 ^ 2 * b 2 ^ 2 + a 0 ^ 2 * b 2 + 2 * a 0 * a 1 * b 2 ^ 2 + 2 * a 0 * a 1 * b 2 - 2 * a 0 * a 2 * b 0 * b 2 -
      2 * a 0 * a 2 * b 1 * b 2 - 2 * a 0 * a 2 * b 2 * b 3 + 2 * a 0 * a 3 * b 2 ^ 2 + 2 * a 0 * a 3 * b 2 + a 0 *
      b 2 ^ 2 + a 0 * b 2 + a 1 ^ 2 * b 2 ^ 2 + a 1 ^ 2 * b 2 - 2 * a 1 * a 2 * b 0 * b 2 - 2 * a 1 * a 2 * b 1 * b
      2 - 2 * a 1 * a 2 * b 2 * b 3 + 2 * a 1 * a 3 * b 2 ^ 2 + 2 * a 1 * a 3 * b 2 + a 1 * b 2 ^ 2 + a 1 * b 2 + a
      2 ^ 2 * b 0 ^ 2 + 2 * a 2 ^ 2 * b 0 * b 1 + 2 * a 2 ^ 2 * b 0 * b 3 + a 2 ^ 2 * b 0 + a 2 ^ 2 * b 1 ^ 2 + 2 *
      a 2 ^ 2 * b 1 * b 3 + a 2 ^ 2 * b 1 + a 2 ^ 2 * b 3 ^ 2 + a 2 ^ 2 * b 3 - 2 * a 2 * a 3 * b 0 * b 2 - 2 * a 2
      * a 3 * b 1 * b 2 - 2 * a 2 * a 3 * b 2 * b 3 + a 2 * b 0 ^ 2 + 2 * a 2 * b 0 * b 1 + 2 * a 2 * b 0 * b 3 + a
      2 * b 0 + a 2 * b 1 ^ 2 + 2 * a 2 * b 1 * b 3 + a 2 * b 1 + a 2 * b 3 ^ 2 + a 2 * b 3 + a 3 ^ 2 * b 2 ^ 2 + a
      3 ^ 2 * b 2 + a 3 * b 2 ^ 2 + a 3 * b 2 := by
  simp only [cb_0, y7_0, y10_0, y13_0]
  all_goals ring

noncomputable def cc_0 (a b : Fin 4 → ℝ) : ℝ := y4_0 a b + y10_0 a b + y12_0 a b

theorem cc_0_eq (a b : Fin 4 → ℝ) : cc_0 a b =
    a 0 ^ 2 * b 1 ^ 2 + a 0 ^ 2 * b 1 - 2 * a 0 * a 1 * b 0 * b 1 - 2 * a 0 * a 1 * b 1 * b 2 - 2 * a 0 * a 1 * b 1
      * b 3 + 2 * a 0 * a 2 * b 1 ^ 2 + 2 * a 0 * a 2 * b 1 + 2 * a 0 * a 3 * b 1 ^ 2 + 2 * a 0 * a 3 * b 1 + a 0 *
      b 1 ^ 2 + a 0 * b 1 + a 1 ^ 2 * b 0 ^ 2 + 2 * a 1 ^ 2 * b 0 * b 2 + 2 * a 1 ^ 2 * b 0 * b 3 + a 1 ^ 2 * b 0 +
      a 1 ^ 2 * b 2 ^ 2 + 2 * a 1 ^ 2 * b 2 * b 3 + a 1 ^ 2 * b 2 + a 1 ^ 2 * b 3 ^ 2 + a 1 ^ 2 * b 3 - 2 * a 1 * a
      2 * b 0 * b 1 - 2 * a 1 * a 2 * b 1 * b 2 - 2 * a 1 * a 2 * b 1 * b 3 - 2 * a 1 * a 3 * b 0 * b 1 - 2 * a 1 *
      a 3 * b 1 * b 2 - 2 * a 1 * a 3 * b 1 * b 3 + a 1 * b 0 ^ 2 + 2 * a 1 * b 0 * b 2 + 2 * a 1 * b 0 * b 3 + a 1
      * b 0 + a 1 * b 2 ^ 2 + 2 * a 1 * b 2 * b 3 + a 1 * b 2 + a 1 * b 3 ^ 2 + a 1 * b 3 + a 2 ^ 2 * b 1 ^ 2 + a 2
      ^ 2 * b 1 + 2 * a 2 * a 3 * b 1 ^ 2 + 2 * a 2 * a 3 * b 1 + a 2 * b 1 ^ 2 + a 2 * b 1 + a 3 ^ 2 * b 1 ^ 2 + a
      3 ^ 2 * b 1 + a 3 * b 1 ^ 2 + a 3 * b 1 := by
  simp only [cc_0, y4_0, y10_0, y12_0]
  all_goals ring

noncomputable def cd_0 (a b : Fin 4 → ℝ) : ℝ := y4_0 a b + y7_0 a b + y11_0 a b

theorem cd_0_eq (a b : Fin 4 → ℝ) : cd_0 a b =
    a 0 ^ 2 * b 1 ^ 2 + 2 * a 0 ^ 2 * b 1 * b 2 + 2 * a 0 ^ 2 * b 1 * b 3 + a 0 ^ 2 * b 1 + a 0 ^ 2 * b 2 ^ 2 + 2 *
      a 0 ^ 2 * b 2 * b 3 + a 0 ^ 2 * b 2 + a 0 ^ 2 * b 3 ^ 2 + a 0 ^ 2 * b 3 - 2 * a 0 * a 1 * b 0 * b 1 - 2 * a 0
      * a 1 * b 0 * b 2 - 2 * a 0 * a 1 * b 0 * b 3 - 2 * a 0 * a 2 * b 0 * b 1 - 2 * a 0 * a 2 * b 0 * b 2 - 2 * a
      0 * a 2 * b 0 * b 3 - 2 * a 0 * a 3 * b 0 * b 1 - 2 * a 0 * a 3 * b 0 * b 2 - 2 * a 0 * a 3 * b 0 * b 3 + a 0
      * b 1 ^ 2 + 2 * a 0 * b 1 * b 2 + 2 * a 0 * b 1 * b 3 + a 0 * b 1 + a 0 * b 2 ^ 2 + 2 * a 0 * b 2 * b 3 + a 0
      * b 2 + a 0 * b 3 ^ 2 + a 0 * b 3 + a 1 ^ 2 * b 0 ^ 2 + a 1 ^ 2 * b 0 + 2 * a 1 * a 2 * b 0 ^ 2 + 2 * a 1 * a
      2 * b 0 + 2 * a 1 * a 3 * b 0 ^ 2 + 2 * a 1 * a 3 * b 0 + a 1 * b 0 ^ 2 + a 1 * b 0 + a 2 ^ 2 * b 0 ^ 2 + a 2
      ^ 2 * b 0 + 2 * a 2 * a 3 * b 0 ^ 2 + 2 * a 2 * a 3 * b 0 + a 2 * b 0 ^ 2 + a 2 * b 0 + a 3 ^ 2 * b 0 ^ 2 + a
      3 ^ 2 * b 0 + a 3 * b 0 ^ 2 + a 3 * b 0 := by
  simp only [cd_0, y4_0, y7_0, y11_0]
  all_goals ring

noncomputable def cn_0 (a b : Fin 4 → ℝ) : ℝ := y7_0 a b + y10_0 a b + y11_0 a b + y12_0 a b

theorem cn_0_eq (a b : Fin 4 → ℝ) : cn_0 a b =
    a 0 ^ 2 * b 2 ^ 2 + 2 * a 0 ^ 2 * b 2 * b 3 + a 0 ^ 2 * b 2 + a 0 ^ 2 * b 3 ^ 2 + a 0 ^ 2 * b 3 + 2 * a 0 * a 1
      * b 2 ^ 2 + 4 * a 0 * a 1 * b 2 * b 3 + 2 * a 0 * a 1 * b 2 + 2 * a 0 * a 1 * b 3 ^ 2 + 2 * a 0 * a 1 * b 3 -
      2 * a 0 * a 2 * b 0 * b 2 - 2 * a 0 * a 2 * b 0 * b 3 - 2 * a 0 * a 2 * b 1 * b 2 - 2 * a 0 * a 2 * b 1 * b 3
      - 2 * a 0 * a 3 * b 0 * b 2 - 2 * a 0 * a 3 * b 0 * b 3 - 2 * a 0 * a 3 * b 1 * b 2 - 2 * a 0 * a 3 * b 1 * b
      3 + a 0 * b 2 ^ 2 + 2 * a 0 * b 2 * b 3 + a 0 * b 2 + a 0 * b 3 ^ 2 + a 0 * b 3 + a 1 ^ 2 * b 2 ^ 2 + 2 * a 1
      ^ 2 * b 2 * b 3 + a 1 ^ 2 * b 2 + a 1 ^ 2 * b 3 ^ 2 + a 1 ^ 2 * b 3 - 2 * a 1 * a 2 * b 0 * b 2 - 2 * a 1 * a
      2 * b 0 * b 3 - 2 * a 1 * a 2 * b 1 * b 2 - 2 * a 1 * a 2 * b 1 * b 3 - 2 * a 1 * a 3 * b 0 * b 2 - 2 * a 1 *
      a 3 * b 0 * b 3 - 2 * a 1 * a 3 * b 1 * b 2 - 2 * a 1 * a 3 * b 1 * b 3 + a 1 * b 2 ^ 2 + 2 * a 1 * b 2 * b 3
      + a 1 * b 2 + a 1 * b 3 ^ 2 + a 1 * b 3 + a 2 ^ 2 * b 0 ^ 2 + 2 * a 2 ^ 2 * b 0 * b 1 + a 2 ^ 2 * b 0 + a 2 ^
      2 * b 1 ^ 2 + a 2 ^ 2 * b 1 + 2 * a 2 * a 3 * b 0 ^ 2 + 4 * a 2 * a 3 * b 0 * b 1 + 2 * a 2 * a 3 * b 0 + 2 *
      a 2 * a 3 * b 1 ^ 2 + 2 * a 2 * a 3 * b 1 + a 2 * b 0 ^ 2 + 2 * a 2 * b 0 * b 1 + a 2 * b 0 + a 2 * b 1 ^ 2 +
      a 2 * b 1 + a 3 ^ 2 * b 0 ^ 2 + 2 * a 3 ^ 2 * b 0 * b 1 + a 3 ^ 2 * b 0 + a 3 ^ 2 * b 1 ^ 2 + a 3 ^ 2 * b 1 +
      a 3 * b 0 ^ 2 + 2 * a 3 * b 0 * b 1 + a 3 * b 0 + a 3 * b 1 ^ 2 + a 3 * b 1 := by
  simp only [cn_0, y7_0, y10_0, y11_0, y12_0]
  all_goals ring

noncomputable def cx_0 (a b : Fin 4 → ℝ) : ℝ := y1_0 a b + y2_0 a b + y6_0 a b + y8_0 a b

theorem cx_0_eq (a b : Fin 4 → ℝ) : cx_0 a b =
    a 0 ^ 2 * a 1 * b 2 ^ 2 + 2 * a 0 ^ 2 * a 1 * b 2 * b 3 + a 0 ^ 2 * a 1 * b 2 + a 0 ^ 2 * a 1 * b 3 ^ 2 + a 0 ^
      2 * a 1 * b 3 + a 0 ^ 2 * a 2 * b 1 ^ 2 + a 0 ^ 2 * a 2 * b 1 + a 0 ^ 2 * a 3 * b 1 ^ 2 + a 0 ^ 2 * a 3 * b 1
      + a 0 ^ 2 * b 1 ^ 2 * b 2 + a 0 ^ 2 * b 1 ^ 2 * b 3 + a 0 ^ 2 * b 1 * b 2 ^ 2 + 2 * a 0 ^ 2 * b 1 * b 2 * b 3
      + a 0 ^ 2 * b 1 * b 2 + a 0 ^ 2 * b 1 * b 3 ^ 2 + a 0 ^ 2 * b 1 * b 3 + a 0 * a 1 ^ 2 * b 2 ^ 2 + 2 * a 0 * a
      1 ^ 2 * b 2 * b 3 + a 0 * a 1 ^ 2 * b 2 + a 0 * a 1 ^ 2 * b 3 ^ 2 + a 0 * a 1 ^ 2 * b 3 - 2 * a 0 * a 1 * a 2
      * b 0 * b 1 - 2 * a 0 * a 1 * a 2 * b 0 * b 2 - 2 * a 0 * a 1 * a 2 * b 0 * b 3 - 2 * a 0 * a 1 * a 2 * b 1 *
      b 2 - 2 * a 0 * a 1 * a 2 * b 1 * b 3 - 2 * a 0 * a 1 * a 3 * b 0 * b 1 - 2 * a 0 * a 1 * a 3 * b 0 * b 2 - 2
      * a 0 * a 1 * a 3 * b 0 * b 3 - 2 * a 0 * a 1 * a 3 * b 1 * b 2 - 2 * a 0 * a 1 * a 3 * b 1 * b 3 - 2 * a 0 *
      a 1 * b 0 * b 1 * b 2 - 2 * a 0 * a 1 * b 0 * b 1 * b 3 + a 0 * a 1 * b 0 * b 2 + a 0 * a 1 * b 0 * b 3 + a 0
      * a 1 * b 1 * b 2 + a 0 * a 1 * b 1 * b 3 + a 0 * a 1 * b 2 ^ 2 + 2 * a 0 * a 1 * b 2 * b 3 + a 0 * a 1 * b 2
      + a 0 * a 1 * b 3 ^ 2 + a 0 * a 1 * b 3 + a 0 * a 2 ^ 2 * b 1 ^ 2 + a 0 * a 2 ^ 2 * b 1 + 2 * a 0 * a 2 * a 3
      * b 1 ^ 2 + 2 * a 0 * a 2 * a 3 * b 1 - 2 * a 0 * a 2 * b 0 * b 1 * b 2 - 2 * a 0 * a 2 * b 0 * b 1 * b 3 + a
      0 * a 2 * b 0 * b 1 + a 0 * a 2 * b 1 ^ 2 + a 0 * a 2 * b 1 * b 2 + a 0 * a 2 * b 1 * b 3 + a 0 * a 2 * b 1 +
      a 0 * a 3 ^ 2 * b 1 ^ 2 + a 0 * a 3 ^ 2 * b 1 - 2 * a 0 * a 3 * b 0 * b 1 * b 2 - 2 * a 0 * a 3 * b 0 * b 1 *
      b 3 + a 0 * a 3 * b 0 * b 1 + a 0 * a 3 * b 1 ^ 2 + a 0 * a 3 * b 1 * b 2 + a 0 * a 3 * b 1 * b 3 + a 0 * a 3
      * b 1 + a 0 * b 1 ^ 2 * b 2 + a 0 * b 1 ^ 2 * b 3 + a 0 * b 1 * b 2 ^ 2 + 2 * a 0 * b 1 * b 2 * b 3 + a 0 * b
      1 * b 2 + a 0 * b 1 * b 3 ^ 2 + a 0 * b 1 * b 3 + a 1 ^ 2 * a 2 * b 0 ^ 2 + a 1 ^ 2 * a 2 * b 0 + a 1 ^ 2 * a
      3 * b 0 ^ 2 + a 1 ^ 2 * a 3 * b 0 + a 1 ^ 2 * b 0 ^ 2 * b 2 + a 1 ^ 2 * b 0 ^ 2 * b 3 + a 1 ^ 2 * b 0 * b 2 ^
      2 + 2 * a 1 ^ 2 * b 0 * b 2 * b 3 + a 1 ^ 2 * b 0 * b 2 + a 1 ^ 2 * b 0 * b 3 ^ 2 + a 1 ^ 2 * b 0 * b 3 + a 1
      * a 2 ^ 2 * b 0 ^ 2 + a 1 * a 2 ^ 2 * b 0 + 2 * a 1 * a 2 * a 3 * b 0 ^ 2 + 2 * a 1 * a 2 * a 3 * b 0 + a 1 *
      a 2 * b 0 ^ 2 - 2 * a 1 * a 2 * b 0 * b 1 * b 2 - 2 * a 1 * a 2 * b 0 * b 1 * b 3 + a 1 * a 2 * b 0 * b 1 + a
      1 * a 2 * b 0 * b 2 + a 1 * a 2 * b 0 * b 3 + a 1 * a 2 * b 0 + a 1 * a 3 ^ 2 * b 0 ^ 2 + a 1 * a 3 ^ 2 * b 0
      + a 1 * a 3 * b 0 ^ 2 - 2 * a 1 * a 3 * b 0 * b 1 * b 2 - 2 * a 1 * a 3 * b 0 * b 1 * b 3 + a 1 * a 3 * b 0 *
      b 1 + a 1 * a 3 * b 0 * b 2 + a 1 * a 3 * b 0 * b 3 + a 1 * a 3 * b 0 + a 1 * b 0 ^ 2 * b 2 + a 1 * b 0 ^ 2 *
      b 3 + a 1 * b 0 * b 2 ^ 2 + 2 * a 1 * b 0 * b 2 * b 3 + a 1 * b 0 * b 2 + a 1 * b 0 * b 3 ^ 2 + a 1 * b 0 * b
      3 + a 2 ^ 2 * b 0 ^ 2 * b 1 + a 2 ^ 2 * b 0 * b 1 ^ 2 + a 2 ^ 2 * b 0 * b 1 + 2 * a 2 * a 3 * b 0 ^ 2 * b 1 +
      2 * a 2 * a 3 * b 0 * b 1 ^ 2 + 2 * a 2 * a 3 * b 0 * b 1 + a 2 * b 0 ^ 2 * b 1 + a 2 * b 0 * b 1 ^ 2 + a 2 *
      b 0 * b 1 + a 3 ^ 2 * b 0 ^ 2 * b 1 + a 3 ^ 2 * b 0 * b 1 ^ 2 + a 3 ^ 2 * b 0 * b 1 + a 3 * b 0 ^ 2 * b 1 + a
      3 * b 0 * b 1 ^ 2 + a 3 * b 0 * b 1 := by
  simp only [cx_0, y1_0, y2_0, y6_0, y8_0]
  all_goals ring

noncomputable def cx_1 (a b : Fin 4 → ℝ) : ℝ := y1_1 a b + y2_1 a b + y6_1 a b + y8_1 a b

theorem cx_1_eq (a b : Fin 4 → ℝ) : cx_1 a b =
    a 1 ^ 2 * b 2 ^ 2 + 2 * a 1 ^ 2 * b 2 * b 3 + a 1 ^ 2 * b 2 + a 1 ^ 2 * b 3 ^ 2 + a 1 ^ 2 * b 3 - 2 * a 1 * a 2
      * b 1 * b 2 - 2 * a 1 * a 2 * b 1 * b 3 - 2 * a 1 * a 3 * b 1 * b 2 - 2 * a 1 * a 3 * b 1 * b 3 + a 1 * b 2 ^
      2 + 2 * a 1 * b 2 * b 3 + a 1 * b 2 + a 1 * b 3 ^ 2 + a 1 * b 3 + a 2 ^ 2 * b 1 ^ 2 + a 2 ^ 2 * b 1 + 2 * a 2
      * a 3 * b 1 ^ 2 + 2 * a 2 * a 3 * b 1 + a 2 * b 1 ^ 2 + a 2 * b 1 + a 3 ^ 2 * b 1 ^ 2 + a 3 ^ 2 * b 1 + a 3 *
      b 1 ^ 2 + a 3 * b 1 := by
  simp only [cx_1, y1_1, y2_1, y6_1, y8_1]
  all_goals ring

noncomputable def cx_2 (a b : Fin 4 → ℝ) : ℝ := y1_2 a b + y2_2 a b + y6_2 a b + y8_2 a b

theorem cx_2_eq (a b : Fin 4 → ℝ) : cx_2 a b =
    a 0 ^ 2 * b 2 ^ 2 + 2 * a 0 ^ 2 * b 2 * b 3 + a 0 ^ 2 * b 2 + a 0 ^ 2 * b 3 ^ 2 + a 0 ^ 2 * b 3 - 2 * a 0 * a 2
      * b 0 * b 2 - 2 * a 0 * a 2 * b 0 * b 3 - 2 * a 0 * a 3 * b 0 * b 2 - 2 * a 0 * a 3 * b 0 * b 3 + a 0 * b 2 ^
      2 + 2 * a 0 * b 2 * b 3 + a 0 * b 2 + a 0 * b 3 ^ 2 + a 0 * b 3 + a 2 ^ 2 * b 0 ^ 2 + a 2 ^ 2 * b 0 + 2 * a 2
      * a 3 * b 0 ^ 2 + 2 * a 2 * a 3 * b 0 + a 2 * b 0 ^ 2 + a 2 * b 0 + a 3 ^ 2 * b 0 ^ 2 + a 3 ^ 2 * b 0 + a 3 *
      b 0 ^ 2 + a 3 * b 0 := by
  simp only [cx_2, y1_2, y2_2, y6_2, y8_2]
  all_goals ring

noncomputable def cx_3 (a b : Fin 4 → ℝ) : ℝ := y1_3 a b + y2_3 a b + y6_3 a b + y8_3 a b

theorem cx_3_eq (a b : Fin 4 → ℝ) : cx_3 a b =
    a 0 ^ 2 * b 1 ^ 2 + a 0 ^ 2 * b 1 - 2 * a 0 * a 1 * b 0 * b 1 + a 0 * b 1 ^ 2 + a 0 * b 1 + a 1 ^ 2 * b 0 ^ 2 +
      a 1 ^ 2 * b 0 + a 1 * b 0 ^ 2 + a 1 * b 0 := by
  simp only [cx_3, y1_3, y2_3, y6_3, y8_3]
  all_goals ring

noncomputable def cx_4 (a b : Fin 4 → ℝ) : ℝ := y1_4 a b + y2_4 a b + y6_4 a b + y8_4 a b

theorem cx_4_eq (a b : Fin 4 → ℝ) : cx_4 a b =
    a 0 ^ 2 * b 1 ^ 2 + a 0 ^ 2 * b 1 - 2 * a 0 * a 1 * b 0 * b 1 + a 0 * b 1 ^ 2 + a 0 * b 1 + a 1 ^ 2 * b 0 ^ 2 +
      a 1 ^ 2 * b 0 + a 1 * b 0 ^ 2 + a 1 * b 0 := by
  simp only [cx_4, y1_4, y2_4, y6_4, y8_4]
  all_goals ring

noncomputable def cy_0 (a b : Fin 4 → ℝ) : ℝ := y5_0 a b + y6_0 a b + y8_0 a b + y9_0 a b

theorem cy_0_eq (a b : Fin 4 → ℝ) : cy_0 a b =
    a 0 ^ 2 * a 2 * b 3 ^ 2 + a 0 ^ 2 * a 2 * b 3 + a 0 ^ 2 * a 3 * b 2 ^ 2 + a 0 ^ 2 * a 3 * b 2 + a 0 ^ 2 * b 2 ^
      2 * b 3 + a 0 ^ 2 * b 2 * b 3 ^ 2 + a 0 ^ 2 * b 2 * b 3 + 2 * a 0 * a 1 * a 2 * b 3 ^ 2 + 2 * a 0 * a 1 * a 2
      * b 3 + 2 * a 0 * a 1 * a 3 * b 2 ^ 2 + 2 * a 0 * a 1 * a 3 * b 2 + 2 * a 0 * a 1 * b 2 ^ 2 * b 3 + 2 * a 0 *
      a 1 * b 2 * b 3 ^ 2 + 2 * a 0 * a 1 * b 2 * b 3 + a 0 * a 2 ^ 2 * b 3 ^ 2 + a 0 * a 2 ^ 2 * b 3 - 2 * a 0 * a
      2 * a 3 * b 0 * b 2 - 2 * a 0 * a 2 * a 3 * b 0 * b 3 - 2 * a 0 * a 2 * a 3 * b 1 * b 2 - 2 * a 0 * a 2 * a 3
      * b 1 * b 3 - 2 * a 0 * a 2 * a 3 * b 2 * b 3 - 2 * a 0 * a 2 * b 0 * b 2 * b 3 + a 0 * a 2 * b 0 * b 3 - 2 *
      a 0 * a 2 * b 1 * b 2 * b 3 + a 0 * a 2 * b 1 * b 3 + a 0 * a 2 * b 2 * b 3 + a 0 * a 2 * b 3 ^ 2 + a 0 * a 2
      * b 3 + a 0 * a 3 ^ 2 * b 2 ^ 2 + a 0 * a 3 ^ 2 * b 2 - 2 * a 0 * a 3 * b 0 * b 2 * b 3 + a 0 * a 3 * b 0 * b
      2 - 2 * a 0 * a 3 * b 1 * b 2 * b 3 + a 0 * a 3 * b 1 * b 2 + a 0 * a 3 * b 2 ^ 2 + a 0 * a 3 * b 2 * b 3 + a
      0 * a 3 * b 2 + a 0 * b 2 ^ 2 * b 3 + a 0 * b 2 * b 3 ^ 2 + a 0 * b 2 * b 3 + a 1 ^ 2 * a 2 * b 3 ^ 2 + a 1 ^
      2 * a 2 * b 3 + a 1 ^ 2 * a 3 * b 2 ^ 2 + a 1 ^ 2 * a 3 * b 2 + a 1 ^ 2 * b 2 ^ 2 * b 3 + a 1 ^ 2 * b 2 * b 3
      ^ 2 + a 1 ^ 2 * b 2 * b 3 + a 1 * a 2 ^ 2 * b 3 ^ 2 + a 1 * a 2 ^ 2 * b 3 - 2 * a 1 * a 2 * a 3 * b 0 * b 2 -
      2 * a 1 * a 2 * a 3 * b 0 * b 3 - 2 * a 1 * a 2 * a 3 * b 1 * b 2 - 2 * a 1 * a 2 * a 3 * b 1 * b 3 - 2 * a 1
      * a 2 * a 3 * b 2 * b 3 - 2 * a 1 * a 2 * b 0 * b 2 * b 3 + a 1 * a 2 * b 0 * b 3 - 2 * a 1 * a 2 * b 1 * b 2
      * b 3 + a 1 * a 2 * b 1 * b 3 + a 1 * a 2 * b 2 * b 3 + a 1 * a 2 * b 3 ^ 2 + a 1 * a 2 * b 3 + a 1 * a 3 ^ 2
      * b 2 ^ 2 + a 1 * a 3 ^ 2 * b 2 - 2 * a 1 * a 3 * b 0 * b 2 * b 3 + a 1 * a 3 * b 0 * b 2 - 2 * a 1 * a 3 * b
      1 * b 2 * b 3 + a 1 * a 3 * b 1 * b 2 + a 1 * a 3 * b 2 ^ 2 + a 1 * a 3 * b 2 * b 3 + a 1 * a 3 * b 2 + a 1 *
      b 2 ^ 2 * b 3 + a 1 * b 2 * b 3 ^ 2 + a 1 * b 2 * b 3 + a 2 ^ 2 * a 3 * b 0 ^ 2 + 2 * a 2 ^ 2 * a 3 * b 0 * b
      1 + a 2 ^ 2 * a 3 * b 0 + a 2 ^ 2 * a 3 * b 1 ^ 2 + a 2 ^ 2 * a 3 * b 1 + a 2 ^ 2 * b 0 ^ 2 * b 3 + 2 * a 2 ^
      2 * b 0 * b 1 * b 3 + a 2 ^ 2 * b 0 * b 3 ^ 2 + a 2 ^ 2 * b 0 * b 3 + a 2 ^ 2 * b 1 ^ 2 * b 3 + a 2 ^ 2 * b 1
      * b 3 ^ 2 + a 2 ^ 2 * b 1 * b 3 + a 2 * a 3 ^ 2 * b 0 ^ 2 + 2 * a 2 * a 3 ^ 2 * b 0 * b 1 + a 2 * a 3 ^ 2 * b
      0 + a 2 * a 3 ^ 2 * b 1 ^ 2 + a 2 * a 3 ^ 2 * b 1 + a 2 * a 3 * b 0 ^ 2 + 2 * a 2 * a 3 * b 0 * b 1 - 2 * a 2
      * a 3 * b 0 * b 2 * b 3 + a 2 * a 3 * b 0 * b 2 + a 2 * a 3 * b 0 * b 3 + a 2 * a 3 * b 0 + a 2 * a 3 * b 1 ^
      2 - 2 * a 2 * a 3 * b 1 * b 2 * b 3 + a 2 * a 3 * b 1 * b 2 + a 2 * a 3 * b 1 * b 3 + a 2 * a 3 * b 1 + a 2 *
      b 0 ^ 2 * b 3 + 2 * a 2 * b 0 * b 1 * b 3 + a 2 * b 0 * b 3 ^ 2 + a 2 * b 0 * b 3 + a 2 * b 1 ^ 2 * b 3 + a 2
      * b 1 * b 3 ^ 2 + a 2 * b 1 * b 3 + a 3 ^ 2 * b 0 ^ 2 * b 2 + 2 * a 3 ^ 2 * b 0 * b 1 * b 2 + a 3 ^ 2 * b 0 *
      b 2 ^ 2 + a 3 ^ 2 * b 0 * b 2 + a 3 ^ 2 * b 1 ^ 2 * b 2 + a 3 ^ 2 * b 1 * b 2 ^ 2 + a 3 ^ 2 * b 1 * b 2 + a 3
      * b 0 ^ 2 * b 2 + 2 * a 3 * b 0 * b 1 * b 2 + a 3 * b 0 * b 2 ^ 2 + a 3 * b 0 * b 2 + a 3 * b 1 ^ 2 * b 2 + a
      3 * b 1 * b 2 ^ 2 + a 3 * b 1 * b 2 := by
  simp only [cy_0, y5_0, y6_0, y8_0, y9_0]
  all_goals ring

noncomputable def cy_1 (a b : Fin 4 → ℝ) : ℝ := y5_1 a b + y6_1 a b + y8_1 a b + y9_1 a b

theorem cy_1_eq (a b : Fin 4 → ℝ) : cy_1 a b =
    a 2 ^ 2 * b 3 ^ 2 + a 2 ^ 2 * b 3 - 2 * a 2 * a 3 * b 2 * b 3 + a 2 * b 3 ^ 2 + a 2 * b 3 + a 3 ^ 2 * b 2 ^ 2 +
      a 3 ^ 2 * b 2 + a 3 * b 2 ^ 2 + a 3 * b 2 := by
  simp only [cy_1, y5_1, y6_1, y8_1, y9_1]
  all_goals ring

noncomputable def cy_2 (a b : Fin 4 → ℝ) : ℝ := y5_2 a b + y6_2 a b + y8_2 a b + y9_2 a b

theorem cy_2_eq (a b : Fin 4 → ℝ) : cy_2 a b =
    a 2 ^ 2 * b 3 ^ 2 + a 2 ^ 2 * b 3 - 2 * a 2 * a 3 * b 2 * b 3 + a 2 * b 3 ^ 2 + a 2 * b 3 + a 3 ^ 2 * b 2 ^ 2 +
      a 3 ^ 2 * b 2 + a 3 * b 2 ^ 2 + a 3 * b 2 := by
  simp only [cy_2, y5_2, y6_2, y8_2, y9_2]
  all_goals ring

noncomputable def cy_3 (a b : Fin 4 → ℝ) : ℝ := y5_3 a b + y6_3 a b + y8_3 a b + y9_3 a b

theorem cy_3_eq (a b : Fin 4 → ℝ) : cy_3 a b =
    a 0 ^ 2 * b 3 ^ 2 + a 0 ^ 2 * b 3 + 2 * a 0 * a 1 * b 3 ^ 2 + 2 * a 0 * a 1 * b 3 - 2 * a 0 * a 3 * b 0 * b 3 -
      2 * a 0 * a 3 * b 1 * b 3 + a 0 * b 3 ^ 2 + a 0 * b 3 + a 1 ^ 2 * b 3 ^ 2 + a 1 ^ 2 * b 3 - 2 * a 1 * a 3 * b
      0 * b 3 - 2 * a 1 * a 3 * b 1 * b 3 + a 1 * b 3 ^ 2 + a 1 * b 3 + a 3 ^ 2 * b 0 ^ 2 + 2 * a 3 ^ 2 * b 0 * b 1
      + a 3 ^ 2 * b 0 + a 3 ^ 2 * b 1 ^ 2 + a 3 ^ 2 * b 1 + a 3 * b 0 ^ 2 + 2 * a 3 * b 0 * b 1 + a 3 * b 0 + a 3 *
      b 1 ^ 2 + a 3 * b 1 := by
  simp only [cy_3, y5_3, y6_3, y8_3, y9_3]
  all_goals ring

noncomputable def cy_4 (a b : Fin 4 → ℝ) : ℝ := y5_4 a b + y6_4 a b + y8_4 a b + y9_4 a b

theorem cy_4_eq (a b : Fin 4 → ℝ) : cy_4 a b =
    a 0 ^ 2 * b 2 ^ 2 + a 0 ^ 2 * b 2 + 2 * a 0 * a 1 * b 2 ^ 2 + 2 * a 0 * a 1 * b 2 - 2 * a 0 * a 2 * b 0 * b 2 -
      2 * a 0 * a 2 * b 1 * b 2 + a 0 * b 2 ^ 2 + a 0 * b 2 + a 1 ^ 2 * b 2 ^ 2 + a 1 ^ 2 * b 2 - 2 * a 1 * a 2 * b
      0 * b 2 - 2 * a 1 * a 2 * b 1 * b 2 + a 1 * b 2 ^ 2 + a 1 * b 2 + a 2 ^ 2 * b 0 ^ 2 + 2 * a 2 ^ 2 * b 0 * b 1
      + a 2 ^ 2 * b 0 + a 2 ^ 2 * b 1 ^ 2 + a 2 ^ 2 * b 1 + a 2 * b 0 ^ 2 + 2 * a 2 * b 0 * b 1 + a 2 * b 0 + a 2 *
      b 1 ^ 2 + a 2 * b 1 := by
  simp only [cy_4, y5_4, y6_4, y8_4, y9_4]
  all_goals ring

noncomputable def cs_0 (a b : Fin 4 → ℝ) : ℝ := y2_0 a b + y3_0 a b + y8_0 a b + y9_0 a b

theorem cs_0_eq (a b : Fin 4 → ℝ) : cs_0 a b =
    a 0 ^ 2 * a 1 * b 3 ^ 2 + a 0 ^ 2 * a 1 * b 3 + a 0 ^ 2 * a 3 * b 1 ^ 2 + a 0 ^ 2 * a 3 * b 1 + a 0 ^ 2 * b 1 ^
      2 * b 3 + a 0 ^ 2 * b 1 * b 3 ^ 2 + a 0 ^ 2 * b 1 * b 3 + a 0 * a 1 ^ 2 * b 3 ^ 2 + a 0 * a 1 ^ 2 * b 3 + 2 *
      a 0 * a 1 * a 2 * b 3 ^ 2 + 2 * a 0 * a 1 * a 2 * b 3 - 2 * a 0 * a 1 * a 3 * b 0 * b 1 - 2 * a 0 * a 1 * a 3
      * b 0 * b 3 - 2 * a 0 * a 1 * a 3 * b 1 * b 2 - 2 * a 0 * a 1 * a 3 * b 1 * b 3 - 2 * a 0 * a 1 * a 3 * b 2 *
      b 3 - 2 * a 0 * a 1 * b 0 * b 1 * b 3 + a 0 * a 1 * b 0 * b 3 - 2 * a 0 * a 1 * b 1 * b 2 * b 3 + a 0 * a 1 *
      b 1 * b 3 + a 0 * a 1 * b 2 * b 3 + a 0 * a 1 * b 3 ^ 2 + a 0 * a 1 * b 3 + 2 * a 0 * a 2 * a 3 * b 1 ^ 2 + 2
      * a 0 * a 2 * a 3 * b 1 + 2 * a 0 * a 2 * b 1 ^ 2 * b 3 + 2 * a 0 * a 2 * b 1 * b 3 ^ 2 + 2 * a 0 * a 2 * b 1
      * b 3 + a 0 * a 3 ^ 2 * b 1 ^ 2 + a 0 * a 3 ^ 2 * b 1 - 2 * a 0 * a 3 * b 0 * b 1 * b 3 + a 0 * a 3 * b 0 * b
      1 + a 0 * a 3 * b 1 ^ 2 - 2 * a 0 * a 3 * b 1 * b 2 * b 3 + a 0 * a 3 * b 1 * b 2 + a 0 * a 3 * b 1 * b 3 + a
      0 * a 3 * b 1 + a 0 * b 1 ^ 2 * b 3 + a 0 * b 1 * b 3 ^ 2 + a 0 * b 1 * b 3 + a 1 ^ 2 * a 2 * b 3 ^ 2 + a 1 ^
      2 * a 2 * b 3 + a 1 ^ 2 * a 3 * b 0 ^ 2 + 2 * a 1 ^ 2 * a 3 * b 0 * b 2 + a 1 ^ 2 * a 3 * b 0 + a 1 ^ 2 * a 3
      * b 2 ^ 2 + a 1 ^ 2 * a 3 * b 2 + a 1 ^ 2 * b 0 ^ 2 * b 3 + 2 * a 1 ^ 2 * b 0 * b 2 * b 3 + a 1 ^ 2 * b 0 * b
      3 ^ 2 + a 1 ^ 2 * b 0 * b 3 + a 1 ^ 2 * b 2 ^ 2 * b 3 + a 1 ^ 2 * b 2 * b 3 ^ 2 + a 1 ^ 2 * b 2 * b 3 + a 1 *
      a 2 ^ 2 * b 3 ^ 2 + a 1 * a 2 ^ 2 * b 3 - 2 * a 1 * a 2 * a 3 * b 0 * b 1 - 2 * a 1 * a 2 * a 3 * b 0 * b 3 -
      2 * a 1 * a 2 * a 3 * b 1 * b 2 - 2 * a 1 * a 2 * a 3 * b 1 * b 3 - 2 * a 1 * a 2 * a 3 * b 2 * b 3 - 2 * a 1
      * a 2 * b 0 * b 1 * b 3 + a 1 * a 2 * b 0 * b 3 - 2 * a 1 * a 2 * b 1 * b 2 * b 3 + a 1 * a 2 * b 1 * b 3 + a
      1 * a 2 * b 2 * b 3 + a 1 * a 2 * b 3 ^ 2 + a 1 * a 2 * b 3 + a 1 * a 3 ^ 2 * b 0 ^ 2 + 2 * a 1 * a 3 ^ 2 * b
      0 * b 2 + a 1 * a 3 ^ 2 * b 0 + a 1 * a 3 ^ 2 * b 2 ^ 2 + a 1 * a 3 ^ 2 * b 2 + a 1 * a 3 * b 0 ^ 2 - 2 * a 1
      * a 3 * b 0 * b 1 * b 3 + a 1 * a 3 * b 0 * b 1 + 2 * a 1 * a 3 * b 0 * b 2 + a 1 * a 3 * b 0 * b 3 + a 1 * a
      3 * b 0 - 2 * a 1 * a 3 * b 1 * b 2 * b 3 + a 1 * a 3 * b 1 * b 2 + a 1 * a 3 * b 2 ^ 2 + a 1 * a 3 * b 2 * b
      3 + a 1 * a 3 * b 2 + a 1 * b 0 ^ 2 * b 3 + 2 * a 1 * b 0 * b 2 * b 3 + a 1 * b 0 * b 3 ^ 2 + a 1 * b 0 * b 3
      + a 1 * b 2 ^ 2 * b 3 + a 1 * b 2 * b 3 ^ 2 + a 1 * b 2 * b 3 + a 2 ^ 2 * a 3 * b 1 ^ 2 + a 2 ^ 2 * a 3 * b 1
      + a 2 ^ 2 * b 1 ^ 2 * b 3 + a 2 ^ 2 * b 1 * b 3 ^ 2 + a 2 ^ 2 * b 1 * b 3 + a 2 * a 3 ^ 2 * b 1 ^ 2 + a 2 * a
      3 ^ 2 * b 1 - 2 * a 2 * a 3 * b 0 * b 1 * b 3 + a 2 * a 3 * b 0 * b 1 + a 2 * a 3 * b 1 ^ 2 - 2 * a 2 * a 3 *
      b 1 * b 2 * b 3 + a 2 * a 3 * b 1 * b 2 + a 2 * a 3 * b 1 * b 3 + a 2 * a 3 * b 1 + a 2 * b 1 ^ 2 * b 3 + a 2
      * b 1 * b 3 ^ 2 + a 2 * b 1 * b 3 + a 3 ^ 2 * b 0 ^ 2 * b 1 + a 3 ^ 2 * b 0 * b 1 ^ 2 + 2 * a 3 ^ 2 * b 0 * b
      1 * b 2 + a 3 ^ 2 * b 0 * b 1 + a 3 ^ 2 * b 1 ^ 2 * b 2 + a 3 ^ 2 * b 1 * b 2 ^ 2 + a 3 ^ 2 * b 1 * b 2 + a 3
      * b 0 ^ 2 * b 1 + a 3 * b 0 * b 1 ^ 2 + 2 * a 3 * b 0 * b 1 * b 2 + a 3 * b 0 * b 1 + a 3 * b 1 ^ 2 * b 2 + a
      3 * b 1 * b 2 ^ 2 + a 3 * b 1 * b 2 := by
  simp only [cs_0, y2_0, y3_0, y8_0, y9_0]
  all_goals ring

noncomputable def cs_1 (a b : Fin 4 → ℝ) : ℝ := y2_1 a b + y3_1 a b + y8_1 a b + y9_1 a b

theorem cs_1_eq (a b : Fin 4 → ℝ) : cs_1 a b =
    a 1 ^ 2 * b 3 ^ 2 + a 1 ^ 2 * b 3 - 2 * a 1 * a 3 * b 1 * b 3 + a 1 * b 3 ^ 2 + a 1 * b 3 + a 3 ^ 2 * b 1 ^ 2 +
      a 3 ^ 2 * b 1 + a 3 * b 1 ^ 2 + a 3 * b 1 := by
  simp only [cs_1, y2_1, y3_1, y8_1, y9_1]
  all_goals ring

noncomputable def cs_2 (a b : Fin 4 → ℝ) : ℝ := y2_2 a b + y3_2 a b + y8_2 a b + y9_2 a b

theorem cs_2_eq (a b : Fin 4 → ℝ) : cs_2 a b =
    a 0 ^ 2 * b 3 ^ 2 + a 0 ^ 2 * b 3 + 2 * a 0 * a 2 * b 3 ^ 2 + 2 * a 0 * a 2 * b 3 - 2 * a 0 * a 3 * b 0 * b 3 -
      2 * a 0 * a 3 * b 2 * b 3 + a 0 * b 3 ^ 2 + a 0 * b 3 + a 2 ^ 2 * b 3 ^ 2 + a 2 ^ 2 * b 3 - 2 * a 2 * a 3 * b
      0 * b 3 - 2 * a 2 * a 3 * b 2 * b 3 + a 2 * b 3 ^ 2 + a 2 * b 3 + a 3 ^ 2 * b 0 ^ 2 + 2 * a 3 ^ 2 * b 0 * b 2
      + a 3 ^ 2 * b 0 + a 3 ^ 2 * b 2 ^ 2 + a 3 ^ 2 * b 2 + a 3 * b 0 ^ 2 + 2 * a 3 * b 0 * b 2 + a 3 * b 0 + a 3 *
      b 2 ^ 2 + a 3 * b 2 := by
  simp only [cs_2, y2_2, y3_2, y8_2, y9_2]
  all_goals ring

noncomputable def cs_3 (a b : Fin 4 → ℝ) : ℝ := y2_3 a b + y3_3 a b + y8_3 a b + y9_3 a b

theorem cs_3_eq (a b : Fin 4 → ℝ) : cs_3 a b =
    a 1 ^ 2 * b 3 ^ 2 + a 1 ^ 2 * b 3 - 2 * a 1 * a 3 * b 1 * b 3 + a 1 * b 3 ^ 2 + a 1 * b 3 + a 3 ^ 2 * b 1 ^ 2 +
      a 3 ^ 2 * b 1 + a 3 * b 1 ^ 2 + a 3 * b 1 := by
  simp only [cs_3, y2_3, y3_3, y8_3, y9_3]
  all_goals ring

noncomputable def cs_4 (a b : Fin 4 → ℝ) : ℝ := y2_4 a b + y3_4 a b + y8_4 a b + y9_4 a b

theorem cs_4_eq (a b : Fin 4 → ℝ) : cs_4 a b =
    a 0 ^ 2 * b 1 ^ 2 + a 0 ^ 2 * b 1 - 2 * a 0 * a 1 * b 0 * b 1 - 2 * a 0 * a 1 * b 1 * b 2 + 2 * a 0 * a 2 * b 1
      ^ 2 + 2 * a 0 * a 2 * b 1 + a 0 * b 1 ^ 2 + a 0 * b 1 + a 1 ^ 2 * b 0 ^ 2 + 2 * a 1 ^ 2 * b 0 * b 2 + a 1 ^ 2
      * b 0 + a 1 ^ 2 * b 2 ^ 2 + a 1 ^ 2 * b 2 - 2 * a 1 * a 2 * b 0 * b 1 - 2 * a 1 * a 2 * b 1 * b 2 + a 1 * b 0
      ^ 2 + 2 * a 1 * b 0 * b 2 + a 1 * b 0 + a 1 * b 2 ^ 2 + a 1 * b 2 + a 2 ^ 2 * b 1 ^ 2 + a 2 ^ 2 * b 1 + a 2 *
      b 1 ^ 2 + a 2 * b 1 := by
  simp only [cs_4, y2_4, y3_4, y8_4, y9_4]
  all_goals ring

noncomputable def ct_0 (a b : Fin 4 → ℝ) : ℝ := y1_0 a b + y3_0 a b + y6_0 a b + y9_0 a b

theorem ct_0_eq (a b : Fin 4 → ℝ) : ct_0 a b =
    a 0 ^ 2 * a 1 * b 2 ^ 2 + a 0 ^ 2 * a 1 * b 2 + a 0 ^ 2 * a 2 * b 1 ^ 2 + a 0 ^ 2 * a 2 * b 1 + a 0 ^ 2 * b 1 ^
      2 * b 2 + a 0 ^ 2 * b 1 * b 2 ^ 2 + a 0 ^ 2 * b 1 * b 2 + a 0 * a 1 ^ 2 * b 2 ^ 2 + a 0 * a 1 ^ 2 * b 2 - 2 *
      a 0 * a 1 * a 2 * b 0 * b 1 - 2 * a 0 * a 1 * a 2 * b 0 * b 2 - 2 * a 0 * a 1 * a 2 * b 1 * b 2 - 2 * a 0 * a
      1 * a 2 * b 1 * b 3 - 2 * a 0 * a 1 * a 2 * b 2 * b 3 + 2 * a 0 * a 1 * a 3 * b 2 ^ 2 + 2 * a 0 * a 1 * a 3 *
      b 2 - 2 * a 0 * a 1 * b 0 * b 1 * b 2 + a 0 * a 1 * b 0 * b 2 - 2 * a 0 * a 1 * b 1 * b 2 * b 3 + a 0 * a 1 *
      b 1 * b 2 + a 0 * a 1 * b 2 ^ 2 + a 0 * a 1 * b 2 * b 3 + a 0 * a 1 * b 2 + a 0 * a 2 ^ 2 * b 1 ^ 2 + a 0 * a
      2 ^ 2 * b 1 + 2 * a 0 * a 2 * a 3 * b 1 ^ 2 + 2 * a 0 * a 2 * a 3 * b 1 - 2 * a 0 * a 2 * b 0 * b 1 * b 2 + a
      0 * a 2 * b 0 * b 1 + a 0 * a 2 * b 1 ^ 2 - 2 * a 0 * a 2 * b 1 * b 2 * b 3 + a 0 * a 2 * b 1 * b 2 + a 0 * a
      2 * b 1 * b 3 + a 0 * a 2 * b 1 + 2 * a 0 * a 3 * b 1 ^ 2 * b 2 + 2 * a 0 * a 3 * b 1 * b 2 ^ 2 + 2 * a 0 * a
      3 * b 1 * b 2 + a 0 * b 1 ^ 2 * b 2 + a 0 * b 1 * b 2 ^ 2 + a 0 * b 1 * b 2 + a 1 ^ 2 * a 2 * b 0 ^ 2 + 2 * a
      1 ^ 2 * a 2 * b 0 * b 3 + a 1 ^ 2 * a 2 * b 0 + a 1 ^ 2 * a 2 * b 3 ^ 2 + a 1 ^ 2 * a 2 * b 3 + a 1 ^ 2 * a 3
      * b 2 ^ 2 + a 1 ^ 2 * a 3 * b 2 + a 1 ^ 2 * b 0 ^ 2 * b 2 + a 1 ^ 2 * b 0 * b 2 ^ 2 + 2 * a 1 ^ 2 * b 0 * b 2
      * b 3 + a 1 ^ 2 * b 0 * b 2 + a 1 ^ 2 * b 2 ^ 2 * b 3 + a 1 ^ 2 * b 2 * b 3 ^ 2 + a 1 ^ 2 * b 2 * b 3 + a 1 *
      a 2 ^ 2 * b 0 ^ 2 + 2 * a 1 * a 2 ^ 2 * b 0 * b 3 + a 1 * a 2 ^ 2 * b 0 + a 1 * a 2 ^ 2 * b 3 ^ 2 + a 1 * a 2
      ^ 2 * b 3 - 2 * a 1 * a 2 * a 3 * b 0 * b 1 - 2 * a 1 * a 2 * a 3 * b 0 * b 2 - 2 * a 1 * a 2 * a 3 * b 1 * b
      2 - 2 * a 1 * a 2 * a 3 * b 1 * b 3 - 2 * a 1 * a 2 * a 3 * b 2 * b 3 + a 1 * a 2 * b 0 ^ 2 - 2 * a 1 * a 2 *
      b 0 * b 1 * b 2 + a 1 * a 2 * b 0 * b 1 + a 1 * a 2 * b 0 * b 2 + 2 * a 1 * a 2 * b 0 * b 3 + a 1 * a 2 * b 0
      - 2 * a 1 * a 2 * b 1 * b 2 * b 3 + a 1 * a 2 * b 1 * b 3 + a 1 * a 2 * b 2 * b 3 + a 1 * a 2 * b 3 ^ 2 + a 1
      * a 2 * b 3 + a 1 * a 3 ^ 2 * b 2 ^ 2 + a 1 * a 3 ^ 2 * b 2 - 2 * a 1 * a 3 * b 0 * b 1 * b 2 + a 1 * a 3 * b
      0 * b 2 - 2 * a 1 * a 3 * b 1 * b 2 * b 3 + a 1 * a 3 * b 1 * b 2 + a 1 * a 3 * b 2 ^ 2 + a 1 * a 3 * b 2 * b
      3 + a 1 * a 3 * b 2 + a 1 * b 0 ^ 2 * b 2 + a 1 * b 0 * b 2 ^ 2 + 2 * a 1 * b 0 * b 2 * b 3 + a 1 * b 0 * b 2
      + a 1 * b 2 ^ 2 * b 3 + a 1 * b 2 * b 3 ^ 2 + a 1 * b 2 * b 3 + a 2 ^ 2 * a 3 * b 1 ^ 2 + a 2 ^ 2 * a 3 * b 1
      + a 2 ^ 2 * b 0 ^ 2 * b 1 + a 2 ^ 2 * b 0 * b 1 ^ 2 + 2 * a 2 ^ 2 * b 0 * b 1 * b 3 + a 2 ^ 2 * b 0 * b 1 + a
      2 ^ 2 * b 1 ^ 2 * b 3 + a 2 ^ 2 * b 1 * b 3 ^ 2 + a 2 ^ 2 * b 1 * b 3 + a 2 * a 3 ^ 2 * b 1 ^ 2 + a 2 * a 3 ^
      2 * b 1 - 2 * a 2 * a 3 * b 0 * b 1 * b 2 + a 2 * a 3 * b 0 * b 1 + a 2 * a 3 * b 1 ^ 2 - 2 * a 2 * a 3 * b 1
      * b 2 * b 3 + a 2 * a 3 * b 1 * b 2 + a 2 * a 3 * b 1 * b 3 + a 2 * a 3 * b 1 + a 2 * b 0 ^ 2 * b 1 + a 2 * b
      0 * b 1 ^ 2 + 2 * a 2 * b 0 * b 1 * b 3 + a 2 * b 0 * b 1 + a 2 * b 1 ^ 2 * b 3 + a 2 * b 1 * b 3 ^ 2 + a 2 *
      b 1 * b 3 + a 3 ^ 2 * b 1 ^ 2 * b 2 + a 3 ^ 2 * b 1 * b 2 ^ 2 + a 3 ^ 2 * b 1 * b 2 + a 3 * b 1 ^ 2 * b 2 + a
      3 * b 1 * b 2 ^ 2 + a 3 * b 1 * b 2 := by
  simp only [ct_0, y1_0, y3_0, y6_0, y9_0]
  all_goals ring

noncomputable def ct_1 (a b : Fin 4 → ℝ) : ℝ := y1_1 a b + y3_1 a b + y6_1 a b + y9_1 a b

theorem ct_1_eq (a b : Fin 4 → ℝ) : ct_1 a b =
    a 1 ^ 2 * b 2 ^ 2 + a 1 ^ 2 * b 2 - 2 * a 1 * a 2 * b 1 * b 2 + a 1 * b 2 ^ 2 + a 1 * b 2 + a 2 ^ 2 * b 1 ^ 2 +
      a 2 ^ 2 * b 1 + a 2 * b 1 ^ 2 + a 2 * b 1 := by
  simp only [ct_1, y1_1, y3_1, y6_1, y9_1]
  all_goals ring

noncomputable def ct_2 (a b : Fin 4 → ℝ) : ℝ := y1_2 a b + y3_2 a b + y6_2 a b + y9_2 a b

theorem ct_2_eq (a b : Fin 4 → ℝ) : ct_2 a b =
    a 0 ^ 2 * b 2 ^ 2 + a 0 ^ 2 * b 2 - 2 * a 0 * a 2 * b 0 * b 2 - 2 * a 0 * a 2 * b 2 * b 3 + 2 * a 0 * a 3 * b 2
      ^ 2 + 2 * a 0 * a 3 * b 2 + a 0 * b 2 ^ 2 + a 0 * b 2 + a 2 ^ 2 * b 0 ^ 2 + 2 * a 2 ^ 2 * b 0 * b 3 + a 2 ^ 2
      * b 0 + a 2 ^ 2 * b 3 ^ 2 + a 2 ^ 2 * b 3 - 2 * a 2 * a 3 * b 0 * b 2 - 2 * a 2 * a 3 * b 2 * b 3 + a 2 * b 0
      ^ 2 + 2 * a 2 * b 0 * b 3 + a 2 * b 0 + a 2 * b 3 ^ 2 + a 2 * b 3 + a 3 ^ 2 * b 2 ^ 2 + a 3 ^ 2 * b 2 + a 3 *
      b 2 ^ 2 + a 3 * b 2 := by
  simp only [ct_2, y1_2, y3_2, y6_2, y9_2]
  all_goals ring

noncomputable def ct_3 (a b : Fin 4 → ℝ) : ℝ := y1_3 a b + y3_3 a b + y6_3 a b + y9_3 a b

theorem ct_3_eq (a b : Fin 4 → ℝ) : ct_3 a b =
    a 0 ^ 2 * b 1 ^ 2 + a 0 ^ 2 * b 1 - 2 * a 0 * a 1 * b 0 * b 1 - 2 * a 0 * a 1 * b 1 * b 3 + 2 * a 0 * a 3 * b 1
      ^ 2 + 2 * a 0 * a 3 * b 1 + a 0 * b 1 ^ 2 + a 0 * b 1 + a 1 ^ 2 * b 0 ^ 2 + 2 * a 1 ^ 2 * b 0 * b 3 + a 1 ^ 2
      * b 0 + a 1 ^ 2 * b 3 ^ 2 + a 1 ^ 2 * b 3 - 2 * a 1 * a 3 * b 0 * b 1 - 2 * a 1 * a 3 * b 1 * b 3 + a 1 * b 0
      ^ 2 + 2 * a 1 * b 0 * b 3 + a 1 * b 0 + a 1 * b 3 ^ 2 + a 1 * b 3 + a 3 ^ 2 * b 1 ^ 2 + a 3 ^ 2 * b 1 + a 3 *
      b 1 ^ 2 + a 3 * b 1 := by
  simp only [ct_3, y1_3, y3_3, y6_3, y9_3]
  all_goals ring

noncomputable def ct_4 (a b : Fin 4 → ℝ) : ℝ := y1_4 a b + y3_4 a b + y6_4 a b + y9_4 a b

theorem ct_4_eq (a b : Fin 4 → ℝ) : ct_4 a b =
    a 1 ^ 2 * b 2 ^ 2 + a 1 ^ 2 * b 2 - 2 * a 1 * a 2 * b 1 * b 2 + a 1 * b 2 ^ 2 + a 1 * b 2 + a 2 ^ 2 * b 1 ^ 2 +
      a 2 ^ 2 * b 1 + a 2 * b 1 ^ 2 + a 2 * b 1 := by
  simp only [ct_4, y1_4, y3_4, y6_4, y9_4]
  all_goals ring

noncomputable def cu_0 (a b : Fin 4 → ℝ) : ℝ := y2_0 a b + y3_0 a b + y5_0 a b + y6_0 a b

theorem cu_0_eq (a b : Fin 4 → ℝ) : cu_0 a b =
    a 0 ^ 2 * a 1 * b 3 ^ 2 + a 0 ^ 2 * a 1 * b 3 + a 0 ^ 2 * a 2 * b 3 ^ 2 + a 0 ^ 2 * a 2 * b 3 + a 0 ^ 2 * a 3 *
      b 1 ^ 2 + 2 * a 0 ^ 2 * a 3 * b 1 * b 2 + a 0 ^ 2 * a 3 * b 1 + a 0 ^ 2 * a 3 * b 2 ^ 2 + a 0 ^ 2 * a 3 * b 2
      + a 0 ^ 2 * b 1 ^ 2 * b 3 + 2 * a 0 ^ 2 * b 1 * b 2 * b 3 + a 0 ^ 2 * b 1 * b 3 ^ 2 + a 0 ^ 2 * b 1 * b 3 + a
      0 ^ 2 * b 2 ^ 2 * b 3 + a 0 ^ 2 * b 2 * b 3 ^ 2 + a 0 ^ 2 * b 2 * b 3 + a 0 * a 1 ^ 2 * b 3 ^ 2 + a 0 * a 1 ^
      2 * b 3 + 2 * a 0 * a 1 * a 2 * b 3 ^ 2 + 2 * a 0 * a 1 * a 2 * b 3 - 2 * a 0 * a 1 * a 3 * b 0 * b 1 - 2 * a
      0 * a 1 * a 3 * b 0 * b 2 - 2 * a 0 * a 1 * a 3 * b 0 * b 3 - 2 * a 0 * a 1 * a 3 * b 1 * b 3 - 2 * a 0 * a 1
      * a 3 * b 2 * b 3 - 2 * a 0 * a 1 * b 0 * b 1 * b 3 - 2 * a 0 * a 1 * b 0 * b 2 * b 3 + a 0 * a 1 * b 0 * b 3
      + a 0 * a 1 * b 1 * b 3 + a 0 * a 1 * b 2 * b 3 + a 0 * a 1 * b 3 ^ 2 + a 0 * a 1 * b 3 + a 0 * a 2 ^ 2 * b 3
      ^ 2 + a 0 * a 2 ^ 2 * b 3 - 2 * a 0 * a 2 * a 3 * b 0 * b 1 - 2 * a 0 * a 2 * a 3 * b 0 * b 2 - 2 * a 0 * a 2
      * a 3 * b 0 * b 3 - 2 * a 0 * a 2 * a 3 * b 1 * b 3 - 2 * a 0 * a 2 * a 3 * b 2 * b 3 - 2 * a 0 * a 2 * b 0 *
      b 1 * b 3 - 2 * a 0 * a 2 * b 0 * b 2 * b 3 + a 0 * a 2 * b 0 * b 3 + a 0 * a 2 * b 1 * b 3 + a 0 * a 2 * b 2
      * b 3 + a 0 * a 2 * b 3 ^ 2 + a 0 * a 2 * b 3 + a 0 * a 3 ^ 2 * b 1 ^ 2 + 2 * a 0 * a 3 ^ 2 * b 1 * b 2 + a 0
      * a 3 ^ 2 * b 1 + a 0 * a 3 ^ 2 * b 2 ^ 2 + a 0 * a 3 ^ 2 * b 2 - 2 * a 0 * a 3 * b 0 * b 1 * b 3 + a 0 * a 3
      * b 0 * b 1 - 2 * a 0 * a 3 * b 0 * b 2 * b 3 + a 0 * a 3 * b 0 * b 2 + a 0 * a 3 * b 1 ^ 2 + 2 * a 0 * a 3 *
      b 1 * b 2 + a 0 * a 3 * b 1 * b 3 + a 0 * a 3 * b 1 + a 0 * a 3 * b 2 ^ 2 + a 0 * a 3 * b 2 * b 3 + a 0 * a 3
      * b 2 + a 0 * b 1 ^ 2 * b 3 + 2 * a 0 * b 1 * b 2 * b 3 + a 0 * b 1 * b 3 ^ 2 + a 0 * b 1 * b 3 + a 0 * b 2 ^
      2 * b 3 + a 0 * b 2 * b 3 ^ 2 + a 0 * b 2 * b 3 + a 1 ^ 2 * a 3 * b 0 ^ 2 + a 1 ^ 2 * a 3 * b 0 + a 1 ^ 2 * b
      0 ^ 2 * b 3 + a 1 ^ 2 * b 0 * b 3 ^ 2 + a 1 ^ 2 * b 0 * b 3 + 2 * a 1 * a 2 * a 3 * b 0 ^ 2 + 2 * a 1 * a 2 *
      a 3 * b 0 + 2 * a 1 * a 2 * b 0 ^ 2 * b 3 + 2 * a 1 * a 2 * b 0 * b 3 ^ 2 + 2 * a 1 * a 2 * b 0 * b 3 + a 1 *
      a 3 ^ 2 * b 0 ^ 2 + a 1 * a 3 ^ 2 * b 0 + a 1 * a 3 * b 0 ^ 2 - 2 * a 1 * a 3 * b 0 * b 1 * b 3 + a 1 * a 3 *
      b 0 * b 1 - 2 * a 1 * a 3 * b 0 * b 2 * b 3 + a 1 * a 3 * b 0 * b 2 + a 1 * a 3 * b 0 * b 3 + a 1 * a 3 * b 0
      + a 1 * b 0 ^ 2 * b 3 + a 1 * b 0 * b 3 ^ 2 + a 1 * b 0 * b 3 + a 2 ^ 2 * a 3 * b 0 ^ 2 + a 2 ^ 2 * a 3 * b 0
      + a 2 ^ 2 * b 0 ^ 2 * b 3 + a 2 ^ 2 * b 0 * b 3 ^ 2 + a 2 ^ 2 * b 0 * b 3 + a 2 * a 3 ^ 2 * b 0 ^ 2 + a 2 * a
      3 ^ 2 * b 0 + a 2 * a 3 * b 0 ^ 2 - 2 * a 2 * a 3 * b 0 * b 1 * b 3 + a 2 * a 3 * b 0 * b 1 - 2 * a 2 * a 3 *
      b 0 * b 2 * b 3 + a 2 * a 3 * b 0 * b 2 + a 2 * a 3 * b 0 * b 3 + a 2 * a 3 * b 0 + a 2 * b 0 ^ 2 * b 3 + a 2
      * b 0 * b 3 ^ 2 + a 2 * b 0 * b 3 + a 3 ^ 2 * b 0 ^ 2 * b 1 + a 3 ^ 2 * b 0 ^ 2 * b 2 + a 3 ^ 2 * b 0 * b 1 ^
      2 + 2 * a 3 ^ 2 * b 0 * b 1 * b 2 + a 3 ^ 2 * b 0 * b 1 + a 3 ^ 2 * b 0 * b 2 ^ 2 + a 3 ^ 2 * b 0 * b 2 + a 3
      * b 0 ^ 2 * b 1 + a 3 * b 0 ^ 2 * b 2 + a 3 * b 0 * b 1 ^ 2 + 2 * a 3 * b 0 * b 1 * b 2 + a 3 * b 0 * b 1 + a
      3 * b 0 * b 2 ^ 2 + a 3 * b 0 * b 2 := by
  simp only [cu_0, y2_0, y3_0, y5_0, y6_0]
  all_goals ring

noncomputable def cu_1 (a b : Fin 4 → ℝ) : ℝ := y2_1 a b + y3_1 a b + y5_1 a b + y6_1 a b

theorem cu_1_eq (a b : Fin 4 → ℝ) : cu_1 a b =
    a 1 ^ 2 * b 3 ^ 2 + a 1 ^ 2 * b 3 + 2 * a 1 * a 2 * b 3 ^ 2 + 2 * a 1 * a 2 * b 3 - 2 * a 1 * a 3 * b 1 * b 3 -
      2 * a 1 * a 3 * b 2 * b 3 + a 1 * b 3 ^ 2 + a 1 * b 3 + a 2 ^ 2 * b 3 ^ 2 + a 2 ^ 2 * b 3 - 2 * a 2 * a 3 * b
      1 * b 3 - 2 * a 2 * a 3 * b 2 * b 3 + a 2 * b 3 ^ 2 + a 2 * b 3 + a 3 ^ 2 * b 1 ^ 2 + 2 * a 3 ^ 2 * b 1 * b 2
      + a 3 ^ 2 * b 1 + a 3 ^ 2 * b 2 ^ 2 + a 3 ^ 2 * b 2 + a 3 * b 1 ^ 2 + 2 * a 3 * b 1 * b 2 + a 3 * b 1 + a 3 *
      b 2 ^ 2 + a 3 * b 2 := by
  simp only [cu_1, y2_1, y3_1, y5_1, y6_1]
  all_goals ring

noncomputable def cu_2 (a b : Fin 4 → ℝ) : ℝ := y2_2 a b + y3_2 a b + y5_2 a b + y6_2 a b

theorem cu_2_eq (a b : Fin 4 → ℝ) : cu_2 a b =
    a 0 ^ 2 * b 3 ^ 2 + a 0 ^ 2 * b 3 - 2 * a 0 * a 3 * b 0 * b 3 + a 0 * b 3 ^ 2 + a 0 * b 3 + a 3 ^ 2 * b 0 ^ 2 +
      a 3 ^ 2 * b 0 + a 3 * b 0 ^ 2 + a 3 * b 0 := by
  simp only [cu_2, y2_2, y3_2, y5_2, y6_2]
  all_goals ring

noncomputable def cu_3 (a b : Fin 4 → ℝ) : ℝ := y2_3 a b + y3_3 a b + y5_3 a b + y6_3 a b

theorem cu_3_eq (a b : Fin 4 → ℝ) : cu_3 a b =
    a 0 ^ 2 * b 3 ^ 2 + a 0 ^ 2 * b 3 - 2 * a 0 * a 3 * b 0 * b 3 + a 0 * b 3 ^ 2 + a 0 * b 3 + a 3 ^ 2 * b 0 ^ 2 +
      a 3 ^ 2 * b 0 + a 3 * b 0 ^ 2 + a 3 * b 0 := by
  simp only [cu_3, y2_3, y3_3, y5_3, y6_3]
  all_goals ring

noncomputable def cu_4 (a b : Fin 4 → ℝ) : ℝ := y2_4 a b + y3_4 a b + y5_4 a b + y6_4 a b

theorem cu_4_eq (a b : Fin 4 → ℝ) : cu_4 a b =
    a 0 ^ 2 * b 1 ^ 2 + 2 * a 0 ^ 2 * b 1 * b 2 + a 0 ^ 2 * b 1 + a 0 ^ 2 * b 2 ^ 2 + a 0 ^ 2 * b 2 - 2 * a 0 * a 1
      * b 0 * b 1 - 2 * a 0 * a 1 * b 0 * b 2 - 2 * a 0 * a 2 * b 0 * b 1 - 2 * a 0 * a 2 * b 0 * b 2 + a 0 * b 1 ^
      2 + 2 * a 0 * b 1 * b 2 + a 0 * b 1 + a 0 * b 2 ^ 2 + a 0 * b 2 + a 1 ^ 2 * b 0 ^ 2 + a 1 ^ 2 * b 0 + 2 * a 1
      * a 2 * b 0 ^ 2 + 2 * a 1 * a 2 * b 0 + a 1 * b 0 ^ 2 + a 1 * b 0 + a 2 ^ 2 * b 0 ^ 2 + a 2 ^ 2 * b 0 + a 2 *
      b 0 ^ 2 + a 2 * b 0 := by
  simp only [cu_4, y2_4, y3_4, y5_4, y6_4]
  all_goals ring

noncomputable def cv_0 (a b : Fin 4 → ℝ) : ℝ := y1_0 a b + y3_0 a b + y5_0 a b + y8_0 a b

theorem cv_0_eq (a b : Fin 4 → ℝ) : cv_0 a b =
    a 0 ^ 2 * a 1 * b 2 ^ 2 + a 0 ^ 2 * a 1 * b 2 + a 0 ^ 2 * a 2 * b 1 ^ 2 + 2 * a 0 ^ 2 * a 2 * b 1 * b 3 + a 0 ^
      2 * a 2 * b 1 + a 0 ^ 2 * a 2 * b 3 ^ 2 + a 0 ^ 2 * a 2 * b 3 + a 0 ^ 2 * a 3 * b 2 ^ 2 + a 0 ^ 2 * a 3 * b 2
      + a 0 ^ 2 * b 1 ^ 2 * b 2 + a 0 ^ 2 * b 1 * b 2 ^ 2 + 2 * a 0 ^ 2 * b 1 * b 2 * b 3 + a 0 ^ 2 * b 1 * b 2 + a
      0 ^ 2 * b 2 ^ 2 * b 3 + a 0 ^ 2 * b 2 * b 3 ^ 2 + a 0 ^ 2 * b 2 * b 3 + a 0 * a 1 ^ 2 * b 2 ^ 2 + a 0 * a 1 ^
      2 * b 2 - 2 * a 0 * a 1 * a 2 * b 0 * b 1 - 2 * a 0 * a 1 * a 2 * b 0 * b 2 - 2 * a 0 * a 1 * a 2 * b 0 * b 3
      - 2 * a 0 * a 1 * a 2 * b 1 * b 2 - 2 * a 0 * a 1 * a 2 * b 2 * b 3 + 2 * a 0 * a 1 * a 3 * b 2 ^ 2 + 2 * a 0
      * a 1 * a 3 * b 2 - 2 * a 0 * a 1 * b 0 * b 1 * b 2 - 2 * a 0 * a 1 * b 0 * b 2 * b 3 + a 0 * a 1 * b 0 * b 2
      + a 0 * a 1 * b 1 * b 2 + a 0 * a 1 * b 2 ^ 2 + a 0 * a 1 * b 2 * b 3 + a 0 * a 1 * b 2 + a 0 * a 2 ^ 2 * b 1
      ^ 2 + 2 * a 0 * a 2 ^ 2 * b 1 * b 3 + a 0 * a 2 ^ 2 * b 1 + a 0 * a 2 ^ 2 * b 3 ^ 2 + a 0 * a 2 ^ 2 * b 3 - 2
      * a 0 * a 2 * a 3 * b 0 * b 1 - 2 * a 0 * a 2 * a 3 * b 0 * b 2 - 2 * a 0 * a 2 * a 3 * b 0 * b 3 - 2 * a 0 *
      a 2 * a 3 * b 1 * b 2 - 2 * a 0 * a 2 * a 3 * b 2 * b 3 - 2 * a 0 * a 2 * b 0 * b 1 * b 2 + a 0 * a 2 * b 0 *
      b 1 - 2 * a 0 * a 2 * b 0 * b 2 * b 3 + a 0 * a 2 * b 0 * b 3 + a 0 * a 2 * b 1 ^ 2 + a 0 * a 2 * b 1 * b 2 +
      2 * a 0 * a 2 * b 1 * b 3 + a 0 * a 2 * b 1 + a 0 * a 2 * b 2 * b 3 + a 0 * a 2 * b 3 ^ 2 + a 0 * a 2 * b 3 +
      a 0 * a 3 ^ 2 * b 2 ^ 2 + a 0 * a 3 ^ 2 * b 2 - 2 * a 0 * a 3 * b 0 * b 1 * b 2 - 2 * a 0 * a 3 * b 0 * b 2 *
      b 3 + a 0 * a 3 * b 0 * b 2 + a 0 * a 3 * b 1 * b 2 + a 0 * a 3 * b 2 ^ 2 + a 0 * a 3 * b 2 * b 3 + a 0 * a 3
      * b 2 + a 0 * b 1 ^ 2 * b 2 + a 0 * b 1 * b 2 ^ 2 + 2 * a 0 * b 1 * b 2 * b 3 + a 0 * b 1 * b 2 + a 0 * b 2 ^
      2 * b 3 + a 0 * b 2 * b 3 ^ 2 + a 0 * b 2 * b 3 + a 1 ^ 2 * a 2 * b 0 ^ 2 + a 1 ^ 2 * a 2 * b 0 + a 1 ^ 2 * b
      0 ^ 2 * b 2 + a 1 ^ 2 * b 0 * b 2 ^ 2 + a 1 ^ 2 * b 0 * b 2 + a 1 * a 2 ^ 2 * b 0 ^ 2 + a 1 * a 2 ^ 2 * b 0 +
      2 * a 1 * a 2 * a 3 * b 0 ^ 2 + 2 * a 1 * a 2 * a 3 * b 0 + a 1 * a 2 * b 0 ^ 2 - 2 * a 1 * a 2 * b 0 * b 1 *
      b 2 + a 1 * a 2 * b 0 * b 1 - 2 * a 1 * a 2 * b 0 * b 2 * b 3 + a 1 * a 2 * b 0 * b 2 + a 1 * a 2 * b 0 * b 3
      + a 1 * a 2 * b 0 + 2 * a 1 * a 3 * b 0 ^ 2 * b 2 + 2 * a 1 * a 3 * b 0 * b 2 ^ 2 + 2 * a 1 * a 3 * b 0 * b 2
      + a 1 * b 0 ^ 2 * b 2 + a 1 * b 0 * b 2 ^ 2 + a 1 * b 0 * b 2 + a 2 ^ 2 * a 3 * b 0 ^ 2 + a 2 ^ 2 * a 3 * b 0
      + a 2 ^ 2 * b 0 ^ 2 * b 1 + a 2 ^ 2 * b 0 ^ 2 * b 3 + a 2 ^ 2 * b 0 * b 1 ^ 2 + 2 * a 2 ^ 2 * b 0 * b 1 * b 3
      + a 2 ^ 2 * b 0 * b 1 + a 2 ^ 2 * b 0 * b 3 ^ 2 + a 2 ^ 2 * b 0 * b 3 + a 2 * a 3 ^ 2 * b 0 ^ 2 + a 2 * a 3 ^
      2 * b 0 + a 2 * a 3 * b 0 ^ 2 - 2 * a 2 * a 3 * b 0 * b 1 * b 2 + a 2 * a 3 * b 0 * b 1 - 2 * a 2 * a 3 * b 0
      * b 2 * b 3 + a 2 * a 3 * b 0 * b 2 + a 2 * a 3 * b 0 * b 3 + a 2 * a 3 * b 0 + a 2 * b 0 ^ 2 * b 1 + a 2 * b
      0 ^ 2 * b 3 + a 2 * b 0 * b 1 ^ 2 + 2 * a 2 * b 0 * b 1 * b 3 + a 2 * b 0 * b 1 + a 2 * b 0 * b 3 ^ 2 + a 2 *
      b 0 * b 3 + a 3 ^ 2 * b 0 ^ 2 * b 2 + a 3 ^ 2 * b 0 * b 2 ^ 2 + a 3 ^ 2 * b 0 * b 2 + a 3 * b 0 ^ 2 * b 2 + a
      3 * b 0 * b 2 ^ 2 + a 3 * b 0 * b 2 := by
  simp only [cv_0, y1_0, y3_0, y5_0, y8_0]
  all_goals ring

noncomputable def cv_1 (a b : Fin 4 → ℝ) : ℝ := y1_1 a b + y3_1 a b + y5_1 a b + y8_1 a b

theorem cv_1_eq (a b : Fin 4 → ℝ) : cv_1 a b =
    a 1 ^ 2 * b 2 ^ 2 + a 1 ^ 2 * b 2 - 2 * a 1 * a 2 * b 1 * b 2 - 2 * a 1 * a 2 * b 2 * b 3 + 2 * a 1 * a 3 * b 2
      ^ 2 + 2 * a 1 * a 3 * b 2 + a 1 * b 2 ^ 2 + a 1 * b 2 + a 2 ^ 2 * b 1 ^ 2 + 2 * a 2 ^ 2 * b 1 * b 3 + a 2 ^ 2
      * b 1 + a 2 ^ 2 * b 3 ^ 2 + a 2 ^ 2 * b 3 - 2 * a 2 * a 3 * b 1 * b 2 - 2 * a 2 * a 3 * b 2 * b 3 + a 2 * b 1
      ^ 2 + 2 * a 2 * b 1 * b 3 + a 2 * b 1 + a 2 * b 3 ^ 2 + a 2 * b 3 + a 3 ^ 2 * b 2 ^ 2 + a 3 ^ 2 * b 2 + a 3 *
      b 2 ^ 2 + a 3 * b 2 := by
  simp only [cv_1, y1_1, y3_1, y5_1, y8_1]
  all_goals ring

noncomputable def cv_2 (a b : Fin 4 → ℝ) : ℝ := y1_2 a b + y3_2 a b + y5_2 a b + y8_2 a b

theorem cv_2_eq (a b : Fin 4 → ℝ) : cv_2 a b =
    a 0 ^ 2 * b 2 ^ 2 + a 0 ^ 2 * b 2 - 2 * a 0 * a 2 * b 0 * b 2 + a 0 * b 2 ^ 2 + a 0 * b 2 + a 2 ^ 2 * b 0 ^ 2 +
      a 2 ^ 2 * b 0 + a 2 * b 0 ^ 2 + a 2 * b 0 := by
  simp only [cv_2, y1_2, y3_2, y5_2, y8_2]
  all_goals ring

noncomputable def cv_3 (a b : Fin 4 → ℝ) : ℝ := y1_3 a b + y3_3 a b + y5_3 a b + y8_3 a b

theorem cv_3_eq (a b : Fin 4 → ℝ) : cv_3 a b =
    a 0 ^ 2 * b 1 ^ 2 + 2 * a 0 ^ 2 * b 1 * b 3 + a 0 ^ 2 * b 1 + a 0 ^ 2 * b 3 ^ 2 + a 0 ^ 2 * b 3 - 2 * a 0 * a 1
      * b 0 * b 1 - 2 * a 0 * a 1 * b 0 * b 3 - 2 * a 0 * a 3 * b 0 * b 1 - 2 * a 0 * a 3 * b 0 * b 3 + a 0 * b 1 ^
      2 + 2 * a 0 * b 1 * b 3 + a 0 * b 1 + a 0 * b 3 ^ 2 + a 0 * b 3 + a 1 ^ 2 * b 0 ^ 2 + a 1 ^ 2 * b 0 + 2 * a 1
      * a 3 * b 0 ^ 2 + 2 * a 1 * a 3 * b 0 + a 1 * b 0 ^ 2 + a 1 * b 0 + a 3 ^ 2 * b 0 ^ 2 + a 3 ^ 2 * b 0 + a 3 *
      b 0 ^ 2 + a 3 * b 0 := by
  simp only [cv_3, y1_3, y3_3, y5_3, y8_3]
  all_goals ring

noncomputable def cv_4 (a b : Fin 4 → ℝ) : ℝ := y1_4 a b + y3_4 a b + y5_4 a b + y8_4 a b

theorem cv_4_eq (a b : Fin 4 → ℝ) : cv_4 a b =
    a 0 ^ 2 * b 2 ^ 2 + a 0 ^ 2 * b 2 - 2 * a 0 * a 2 * b 0 * b 2 + a 0 * b 2 ^ 2 + a 0 * b 2 + a 2 ^ 2 * b 0 ^ 2 +
      a 2 ^ 2 * b 0 + a 2 * b 0 ^ 2 + a 2 * b 0 := by
  simp only [cv_4, y1_4, y3_4, y5_4, y8_4]
  all_goals ring

noncomputable def cw_0 (a b : Fin 4 → ℝ) : ℝ := y1_0 a b + y2_0 a b + y4_0 a b + y6_0 a b + y8_0 a b

theorem cw_0_eq (a b : Fin 4 → ℝ) : cw_0 a b =
    a 0 ^ 2 * a 1 * b 2 ^ 2 + 2 * a 0 ^ 2 * a 1 * b 2 * b 3 + a 0 ^ 2 * a 1 * b 2 + a 0 ^ 2 * a 1 * b 3 ^ 2 + a 0 ^
      2 * a 1 * b 3 + a 0 ^ 2 * a 2 * b 1 ^ 2 + a 0 ^ 2 * a 2 * b 1 + a 0 ^ 2 * a 3 * b 1 ^ 2 + a 0 ^ 2 * a 3 * b 1
      + a 0 ^ 2 * b 1 ^ 2 * b 2 + a 0 ^ 2 * b 1 ^ 2 * b 3 + a 0 ^ 2 * b 1 ^ 2 + a 0 ^ 2 * b 1 * b 2 ^ 2 + 2 * a 0 ^
      2 * b 1 * b 2 * b 3 + 2 * a 0 ^ 2 * b 1 * b 2 + a 0 ^ 2 * b 1 * b 3 ^ 2 + 2 * a 0 ^ 2 * b 1 * b 3 + a 0 ^ 2 *
      b 1 + a 0 * a 1 ^ 2 * b 2 ^ 2 + 2 * a 0 * a 1 ^ 2 * b 2 * b 3 + a 0 * a 1 ^ 2 * b 2 + a 0 * a 1 ^ 2 * b 3 ^ 2
      + a 0 * a 1 ^ 2 * b 3 - 2 * a 0 * a 1 * a 2 * b 0 * b 1 - 2 * a 0 * a 1 * a 2 * b 0 * b 2 - 2 * a 0 * a 1 * a
      2 * b 0 * b 3 - 2 * a 0 * a 1 * a 2 * b 1 * b 2 - 2 * a 0 * a 1 * a 2 * b 1 * b 3 - 2 * a 0 * a 1 * a 3 * b 0
      * b 1 - 2 * a 0 * a 1 * a 3 * b 0 * b 2 - 2 * a 0 * a 1 * a 3 * b 0 * b 3 - 2 * a 0 * a 1 * a 3 * b 1 * b 2 -
      2 * a 0 * a 1 * a 3 * b 1 * b 3 - 2 * a 0 * a 1 * b 0 * b 1 * b 2 - 2 * a 0 * a 1 * b 0 * b 1 * b 3 - 2 * a 0
      * a 1 * b 0 * b 1 + a 0 * a 2 ^ 2 * b 1 ^ 2 + a 0 * a 2 ^ 2 * b 1 + 2 * a 0 * a 2 * a 3 * b 1 ^ 2 + 2 * a 0 *
      a 2 * a 3 * b 1 - 2 * a 0 * a 2 * b 0 * b 1 * b 2 - 2 * a 0 * a 2 * b 0 * b 1 * b 3 + 2 * a 0 * a 2 * b 1 ^ 2
      + 2 * a 0 * a 2 * b 1 * b 2 + 2 * a 0 * a 2 * b 1 * b 3 + 2 * a 0 * a 2 * b 1 + a 0 * a 3 ^ 2 * b 1 ^ 2 + a 0
      * a 3 ^ 2 * b 1 - 2 * a 0 * a 3 * b 0 * b 1 * b 2 - 2 * a 0 * a 3 * b 0 * b 1 * b 3 + 2 * a 0 * a 3 * b 1 ^ 2
      + 2 * a 0 * a 3 * b 1 * b 2 + 2 * a 0 * a 3 * b 1 * b 3 + 2 * a 0 * a 3 * b 1 + a 0 * b 1 ^ 2 * b 2 + a 0 * b
      1 ^ 2 * b 3 + a 0 * b 1 ^ 2 + a 0 * b 1 * b 2 ^ 2 + 2 * a 0 * b 1 * b 2 * b 3 + 2 * a 0 * b 1 * b 2 + a 0 * b
      1 * b 3 ^ 2 + 2 * a 0 * b 1 * b 3 + a 0 * b 1 + a 1 ^ 2 * a 2 * b 0 ^ 2 + a 1 ^ 2 * a 2 * b 0 + a 1 ^ 2 * a 3
      * b 0 ^ 2 + a 1 ^ 2 * a 3 * b 0 + a 1 ^ 2 * b 0 ^ 2 * b 2 + a 1 ^ 2 * b 0 ^ 2 * b 3 + a 1 ^ 2 * b 0 ^ 2 + a 1
      ^ 2 * b 0 * b 2 ^ 2 + 2 * a 1 ^ 2 * b 0 * b 2 * b 3 + 2 * a 1 ^ 2 * b 0 * b 2 + a 1 ^ 2 * b 0 * b 3 ^ 2 + 2 *
      a 1 ^ 2 * b 0 * b 3 + a 1 ^ 2 * b 0 + a 1 * a 2 ^ 2 * b 0 ^ 2 + a 1 * a 2 ^ 2 * b 0 + 2 * a 1 * a 2 * a 3 * b
      0 ^ 2 + 2 * a 1 * a 2 * a 3 * b 0 + 2 * a 1 * a 2 * b 0 ^ 2 - 2 * a 1 * a 2 * b 0 * b 1 * b 2 - 2 * a 1 * a 2
      * b 0 * b 1 * b 3 + 2 * a 1 * a 2 * b 0 * b 2 + 2 * a 1 * a 2 * b 0 * b 3 + 2 * a 1 * a 2 * b 0 + a 1 * a 3 ^
      2 * b 0 ^ 2 + a 1 * a 3 ^ 2 * b 0 + 2 * a 1 * a 3 * b 0 ^ 2 - 2 * a 1 * a 3 * b 0 * b 1 * b 2 - 2 * a 1 * a 3
      * b 0 * b 1 * b 3 + 2 * a 1 * a 3 * b 0 * b 2 + 2 * a 1 * a 3 * b 0 * b 3 + 2 * a 1 * a 3 * b 0 + a 1 * b 0 ^
      2 * b 2 + a 1 * b 0 ^ 2 * b 3 + a 1 * b 0 ^ 2 + a 1 * b 0 * b 2 ^ 2 + 2 * a 1 * b 0 * b 2 * b 3 + 2 * a 1 * b
      0 * b 2 + a 1 * b 0 * b 3 ^ 2 + 2 * a 1 * b 0 * b 3 + a 1 * b 0 + a 2 ^ 2 * b 0 ^ 2 * b 1 + a 2 ^ 2 * b 0 * b
      1 ^ 2 + 2 * a 2 * a 3 * b 0 ^ 2 * b 1 + 2 * a 2 * a 3 * b 0 * b 1 ^ 2 + a 2 * b 0 ^ 2 * b 1 + a 2 * b 0 * b 1
      ^ 2 + a 3 ^ 2 * b 0 ^ 2 * b 1 + a 3 ^ 2 * b 0 * b 1 ^ 2 + a 3 * b 0 ^ 2 * b 1 + a 3 * b 0 * b 1 ^ 2 := by
  simp only [cw_0, y1_0, y2_0, y4_0, y6_0, y8_0]
  all_goals ring

noncomputable def cw_1 (a b : Fin 4 → ℝ) : ℝ := y1_1 a b + y2_1 a b + y6_1 a b + y8_1 a b

theorem cw_1_eq (a b : Fin 4 → ℝ) : cw_1 a b =
    a 1 ^ 2 * b 2 ^ 2 + 2 * a 1 ^ 2 * b 2 * b 3 + a 1 ^ 2 * b 2 + a 1 ^ 2 * b 3 ^ 2 + a 1 ^ 2 * b 3 - 2 * a 1 * a 2
      * b 1 * b 2 - 2 * a 1 * a 2 * b 1 * b 3 - 2 * a 1 * a 3 * b 1 * b 2 - 2 * a 1 * a 3 * b 1 * b 3 + a 1 * b 2 ^
      2 + 2 * a 1 * b 2 * b 3 + a 1 * b 2 + a 1 * b 3 ^ 2 + a 1 * b 3 + a 2 ^ 2 * b 1 ^ 2 + a 2 ^ 2 * b 1 + 2 * a 2
      * a 3 * b 1 ^ 2 + 2 * a 2 * a 3 * b 1 + a 2 * b 1 ^ 2 + a 2 * b 1 + a 3 ^ 2 * b 1 ^ 2 + a 3 ^ 2 * b 1 + a 3 *
      b 1 ^ 2 + a 3 * b 1 := by
  simp only [cw_1, y1_1, y2_1, y6_1, y8_1]
  all_goals ring

noncomputable def cw_2 (a b : Fin 4 → ℝ) : ℝ := y1_2 a b + y2_2 a b + y6_2 a b + y8_2 a b

theorem cw_2_eq (a b : Fin 4 → ℝ) : cw_2 a b =
    a 0 ^ 2 * b 2 ^ 2 + 2 * a 0 ^ 2 * b 2 * b 3 + a 0 ^ 2 * b 2 + a 0 ^ 2 * b 3 ^ 2 + a 0 ^ 2 * b 3 - 2 * a 0 * a 2
      * b 0 * b 2 - 2 * a 0 * a 2 * b 0 * b 3 - 2 * a 0 * a 3 * b 0 * b 2 - 2 * a 0 * a 3 * b 0 * b 3 + a 0 * b 2 ^
      2 + 2 * a 0 * b 2 * b 3 + a 0 * b 2 + a 0 * b 3 ^ 2 + a 0 * b 3 + a 2 ^ 2 * b 0 ^ 2 + a 2 ^ 2 * b 0 + 2 * a 2
      * a 3 * b 0 ^ 2 + 2 * a 2 * a 3 * b 0 + a 2 * b 0 ^ 2 + a 2 * b 0 + a 3 ^ 2 * b 0 ^ 2 + a 3 ^ 2 * b 0 + a 3 *
      b 0 ^ 2 + a 3 * b 0 := by
  simp only [cw_2, y1_2, y2_2, y6_2, y8_2]
  all_goals ring

noncomputable def cw_3 (a b : Fin 4 → ℝ) : ℝ := y1_3 a b + y2_3 a b + y6_3 a b + y8_3 a b

theorem cw_3_eq (a b : Fin 4 → ℝ) : cw_3 a b =
    a 0 ^ 2 * b 1 ^ 2 + a 0 ^ 2 * b 1 - 2 * a 0 * a 1 * b 0 * b 1 + a 0 * b 1 ^ 2 + a 0 * b 1 + a 1 ^ 2 * b 0 ^ 2 +
      a 1 ^ 2 * b 0 + a 1 * b 0 ^ 2 + a 1 * b 0 := by
  simp only [cw_3, y1_3, y2_3, y6_3, y8_3]
  all_goals ring

noncomputable def cw_4 (a b : Fin 4 → ℝ) : ℝ := y1_4 a b + y2_4 a b + y6_4 a b + y8_4 a b

theorem cw_4_eq (a b : Fin 4 → ℝ) : cw_4 a b =
    a 0 ^ 2 * b 1 ^ 2 + a 0 ^ 2 * b 1 - 2 * a 0 * a 1 * b 0 * b 1 + a 0 * b 1 ^ 2 + a 0 * b 1 + a 1 ^ 2 * b 0 ^ 2 +
      a 1 ^ 2 * b 0 + a 1 * b 0 ^ 2 + a 1 * b 0 := by
  simp only [cw_4, y1_4, y2_4, y6_4, y8_4]
  all_goals ring

noncomputable def cz_0 (a b : Fin 4 → ℝ) : ℝ := y5_0 a b + y6_0 a b + y8_0 a b + y9_0 a b + y13_0 a b

theorem cz_0_eq (a b : Fin 4 → ℝ) : cz_0 a b =
    a 0 ^ 2 * a 2 * b 3 ^ 2 + a 0 ^ 2 * a 2 * b 3 + a 0 ^ 2 * a 3 * b 2 ^ 2 + a 0 ^ 2 * a 3 * b 2 + a 0 ^ 2 * b 2 ^
      2 * b 3 + a 0 ^ 2 * b 2 * b 3 ^ 2 + 2 * a 0 * a 1 * a 2 * b 3 ^ 2 + 2 * a 0 * a 1 * a 2 * b 3 + 2 * a 0 * a 1
      * a 3 * b 2 ^ 2 + 2 * a 0 * a 1 * a 3 * b 2 + 2 * a 0 * a 1 * b 2 ^ 2 * b 3 + 2 * a 0 * a 1 * b 2 * b 3 ^ 2 +
      a 0 * a 2 ^ 2 * b 3 ^ 2 + a 0 * a 2 ^ 2 * b 3 - 2 * a 0 * a 2 * a 3 * b 0 * b 2 - 2 * a 0 * a 2 * a 3 * b 0 *
      b 3 - 2 * a 0 * a 2 * a 3 * b 1 * b 2 - 2 * a 0 * a 2 * a 3 * b 1 * b 3 - 2 * a 0 * a 2 * a 3 * b 2 * b 3 - 2
      * a 0 * a 2 * b 0 * b 2 * b 3 + 2 * a 0 * a 2 * b 0 * b 3 - 2 * a 0 * a 2 * b 1 * b 2 * b 3 + 2 * a 0 * a 2 *
      b 1 * b 3 + 2 * a 0 * a 2 * b 3 ^ 2 + 2 * a 0 * a 2 * b 3 + a 0 * a 3 ^ 2 * b 2 ^ 2 + a 0 * a 3 ^ 2 * b 2 - 2
      * a 0 * a 3 * b 0 * b 2 * b 3 + 2 * a 0 * a 3 * b 0 * b 2 - 2 * a 0 * a 3 * b 1 * b 2 * b 3 + 2 * a 0 * a 3 *
      b 1 * b 2 + 2 * a 0 * a 3 * b 2 ^ 2 + 2 * a 0 * a 3 * b 2 + a 0 * b 2 ^ 2 * b 3 + a 0 * b 2 * b 3 ^ 2 + a 1 ^
      2 * a 2 * b 3 ^ 2 + a 1 ^ 2 * a 2 * b 3 + a 1 ^ 2 * a 3 * b 2 ^ 2 + a 1 ^ 2 * a 3 * b 2 + a 1 ^ 2 * b 2 ^ 2 *
      b 3 + a 1 ^ 2 * b 2 * b 3 ^ 2 + a 1 * a 2 ^ 2 * b 3 ^ 2 + a 1 * a 2 ^ 2 * b 3 - 2 * a 1 * a 2 * a 3 * b 0 * b
      2 - 2 * a 1 * a 2 * a 3 * b 0 * b 3 - 2 * a 1 * a 2 * a 3 * b 1 * b 2 - 2 * a 1 * a 2 * a 3 * b 1 * b 3 - 2 *
      a 1 * a 2 * a 3 * b 2 * b 3 - 2 * a 1 * a 2 * b 0 * b 2 * b 3 + 2 * a 1 * a 2 * b 0 * b 3 - 2 * a 1 * a 2 * b
      1 * b 2 * b 3 + 2 * a 1 * a 2 * b 1 * b 3 + 2 * a 1 * a 2 * b 3 ^ 2 + 2 * a 1 * a 2 * b 3 + a 1 * a 3 ^ 2 * b
      2 ^ 2 + a 1 * a 3 ^ 2 * b 2 - 2 * a 1 * a 3 * b 0 * b 2 * b 3 + 2 * a 1 * a 3 * b 0 * b 2 - 2 * a 1 * a 3 * b
      1 * b 2 * b 3 + 2 * a 1 * a 3 * b 1 * b 2 + 2 * a 1 * a 3 * b 2 ^ 2 + 2 * a 1 * a 3 * b 2 + a 1 * b 2 ^ 2 * b
      3 + a 1 * b 2 * b 3 ^ 2 + a 2 ^ 2 * a 3 * b 0 ^ 2 + 2 * a 2 ^ 2 * a 3 * b 0 * b 1 + a 2 ^ 2 * a 3 * b 0 + a 2
      ^ 2 * a 3 * b 1 ^ 2 + a 2 ^ 2 * a 3 * b 1 + a 2 ^ 2 * b 0 ^ 2 * b 3 + 2 * a 2 ^ 2 * b 0 * b 1 * b 3 + a 2 ^ 2
      * b 0 * b 3 ^ 2 + 2 * a 2 ^ 2 * b 0 * b 3 + a 2 ^ 2 * b 1 ^ 2 * b 3 + a 2 ^ 2 * b 1 * b 3 ^ 2 + 2 * a 2 ^ 2 *
      b 1 * b 3 + a 2 ^ 2 * b 3 ^ 2 + a 2 ^ 2 * b 3 + a 2 * a 3 ^ 2 * b 0 ^ 2 + 2 * a 2 * a 3 ^ 2 * b 0 * b 1 + a 2
      * a 3 ^ 2 * b 0 + a 2 * a 3 ^ 2 * b 1 ^ 2 + a 2 * a 3 ^ 2 * b 1 - 2 * a 2 * a 3 * b 0 * b 2 * b 3 - 2 * a 2 *
      a 3 * b 1 * b 2 * b 3 - 2 * a 2 * a 3 * b 2 * b 3 + a 2 * b 0 ^ 2 * b 3 + 2 * a 2 * b 0 * b 1 * b 3 + a 2 * b
      0 * b 3 ^ 2 + 2 * a 2 * b 0 * b 3 + a 2 * b 1 ^ 2 * b 3 + a 2 * b 1 * b 3 ^ 2 + 2 * a 2 * b 1 * b 3 + a 2 * b
      3 ^ 2 + a 2 * b 3 + a 3 ^ 2 * b 0 ^ 2 * b 2 + 2 * a 3 ^ 2 * b 0 * b 1 * b 2 + a 3 ^ 2 * b 0 * b 2 ^ 2 + 2 * a
      3 ^ 2 * b 0 * b 2 + a 3 ^ 2 * b 1 ^ 2 * b 2 + a 3 ^ 2 * b 1 * b 2 ^ 2 + 2 * a 3 ^ 2 * b 1 * b 2 + a 3 ^ 2 * b
      2 ^ 2 + a 3 ^ 2 * b 2 + a 3 * b 0 ^ 2 * b 2 + 2 * a 3 * b 0 * b 1 * b 2 + a 3 * b 0 * b 2 ^ 2 + 2 * a 3 * b 0
      * b 2 + a 3 * b 1 ^ 2 * b 2 + a 3 * b 1 * b 2 ^ 2 + 2 * a 3 * b 1 * b 2 + a 3 * b 2 ^ 2 + a 3 * b 2 := by
  simp only [cz_0, y5_0, y6_0, y8_0, y9_0, y13_0]
  all_goals ring

noncomputable def cz_1 (a b : Fin 4 → ℝ) : ℝ := y5_1 a b + y6_1 a b + y8_1 a b + y9_1 a b

theorem cz_1_eq (a b : Fin 4 → ℝ) : cz_1 a b =
    a 2 ^ 2 * b 3 ^ 2 + a 2 ^ 2 * b 3 - 2 * a 2 * a 3 * b 2 * b 3 + a 2 * b 3 ^ 2 + a 2 * b 3 + a 3 ^ 2 * b 2 ^ 2 +
      a 3 ^ 2 * b 2 + a 3 * b 2 ^ 2 + a 3 * b 2 := by
  simp only [cz_1, y5_1, y6_1, y8_1, y9_1]
  all_goals ring

noncomputable def cz_2 (a b : Fin 4 → ℝ) : ℝ := y5_2 a b + y6_2 a b + y8_2 a b + y9_2 a b

theorem cz_2_eq (a b : Fin 4 → ℝ) : cz_2 a b =
    a 2 ^ 2 * b 3 ^ 2 + a 2 ^ 2 * b 3 - 2 * a 2 * a 3 * b 2 * b 3 + a 2 * b 3 ^ 2 + a 2 * b 3 + a 3 ^ 2 * b 2 ^ 2 +
      a 3 ^ 2 * b 2 + a 3 * b 2 ^ 2 + a 3 * b 2 := by
  simp only [cz_2, y5_2, y6_2, y8_2, y9_2]
  all_goals ring

noncomputable def cz_3 (a b : Fin 4 → ℝ) : ℝ := y5_3 a b + y6_3 a b + y8_3 a b + y9_3 a b

theorem cz_3_eq (a b : Fin 4 → ℝ) : cz_3 a b =
    a 0 ^ 2 * b 3 ^ 2 + a 0 ^ 2 * b 3 + 2 * a 0 * a 1 * b 3 ^ 2 + 2 * a 0 * a 1 * b 3 - 2 * a 0 * a 3 * b 0 * b 3 -
      2 * a 0 * a 3 * b 1 * b 3 + a 0 * b 3 ^ 2 + a 0 * b 3 + a 1 ^ 2 * b 3 ^ 2 + a 1 ^ 2 * b 3 - 2 * a 1 * a 3 * b
      0 * b 3 - 2 * a 1 * a 3 * b 1 * b 3 + a 1 * b 3 ^ 2 + a 1 * b 3 + a 3 ^ 2 * b 0 ^ 2 + 2 * a 3 ^ 2 * b 0 * b 1
      + a 3 ^ 2 * b 0 + a 3 ^ 2 * b 1 ^ 2 + a 3 ^ 2 * b 1 + a 3 * b 0 ^ 2 + 2 * a 3 * b 0 * b 1 + a 3 * b 0 + a 3 *
      b 1 ^ 2 + a 3 * b 1 := by
  simp only [cz_3, y5_3, y6_3, y8_3, y9_3]
  all_goals ring

noncomputable def cz_4 (a b : Fin 4 → ℝ) : ℝ := y5_4 a b + y6_4 a b + y8_4 a b + y9_4 a b

theorem cz_4_eq (a b : Fin 4 → ℝ) : cz_4 a b =
    a 0 ^ 2 * b 2 ^ 2 + a 0 ^ 2 * b 2 + 2 * a 0 * a 1 * b 2 ^ 2 + 2 * a 0 * a 1 * b 2 - 2 * a 0 * a 2 * b 0 * b 2 -
      2 * a 0 * a 2 * b 1 * b 2 + a 0 * b 2 ^ 2 + a 0 * b 2 + a 1 ^ 2 * b 2 ^ 2 + a 1 ^ 2 * b 2 - 2 * a 1 * a 2 * b
      0 * b 2 - 2 * a 1 * a 2 * b 1 * b 2 + a 1 * b 2 ^ 2 + a 1 * b 2 + a 2 ^ 2 * b 0 ^ 2 + 2 * a 2 ^ 2 * b 0 * b 1
      + a 2 ^ 2 * b 0 + a 2 ^ 2 * b 1 ^ 2 + a 2 ^ 2 * b 1 + a 2 * b 0 ^ 2 + 2 * a 2 * b 0 * b 1 + a 2 * b 0 + a 2 *
      b 1 ^ 2 + a 2 * b 1 := by
  simp only [cz_4, y5_4, y6_4, y8_4, y9_4]
  all_goals ring

noncomputable def cr_0 (a b : Fin 4 → ℝ) : ℝ := y0_0 a b + y3_0 a b - y6_0 a b - y8_0 a b

theorem cr_0_eq (a b : Fin 4 → ℝ) : cr_0 a b =
    a 0 ^ 2 * a 1 * a 2 * b 3 ^ 2 + a 0 ^ 2 * a 1 * a 2 * b 3 + a 0 ^ 2 * a 1 * a 3 * b 2 ^ 2 + a 0 ^ 2 * a 1 * a 3
      * b 2 + a 0 ^ 2 * a 1 * b 2 ^ 2 * b 3 + a 0 ^ 2 * a 1 * b 2 * b 3 ^ 2 + a 0 ^ 2 * a 2 * a 3 * b 1 ^ 2 + a 0 ^
      2 * a 2 * a 3 * b 1 + a 0 ^ 2 * a 2 * b 1 ^ 2 * b 3 + a 0 ^ 2 * a 2 * b 1 * b 3 ^ 2 + 2 * a 0 ^ 2 * a 2 * b 1
      * b 3 + a 0 ^ 2 * a 3 * b 1 ^ 2 * b 2 + a 0 ^ 2 * a 3 * b 1 * b 2 ^ 2 + 2 * a 0 ^ 2 * a 3 * b 1 * b 2 + a 0 ^
      2 * b 1 ^ 2 * b 2 * b 3 + a 0 ^ 2 * b 1 * b 2 ^ 2 * b 3 + a 0 ^ 2 * b 1 * b 2 * b 3 ^ 2 + a 0 ^ 2 * b 1 * b 2
      * b 3 + a 0 * a 1 ^ 2 * a 2 * b 3 ^ 2 + a 0 * a 1 ^ 2 * a 2 * b 3 + a 0 * a 1 ^ 2 * a 3 * b 2 ^ 2 + a 0 * a 1
      ^ 2 * a 3 * b 2 + a 0 * a 1 ^ 2 * b 2 ^ 2 * b 3 + a 0 * a 1 ^ 2 * b 2 * b 3 ^ 2 + a 0 * a 1 * a 2 ^ 2 * b 3 ^
      2 + a 0 * a 1 * a 2 ^ 2 * b 3 - 2 * a 0 * a 1 * a 2 * a 3 * b 0 * b 1 - 2 * a 0 * a 1 * a 2 * a 3 * b 0 * b 2
      - 2 * a 0 * a 1 * a 2 * a 3 * b 0 * b 3 - 2 * a 0 * a 1 * a 2 * a 3 * b 1 * b 2 - 2 * a 0 * a 1 * a 2 * a 3 *
      b 1 * b 3 - 2 * a 0 * a 1 * a 2 * a 3 * b 2 * b 3 - 2 * a 0 * a 1 * a 2 * b 0 * b 1 * b 3 - 2 * a 0 * a 1 * a
      2 * b 0 * b 2 * b 3 + 2 * a 0 * a 1 * a 2 * b 0 * b 3 - 2 * a 0 * a 1 * a 2 * b 1 * b 2 * b 3 + 2 * a 0 * a 1
      * a 2 * b 1 * b 3 + a 0 * a 1 * a 2 * b 3 ^ 2 + a 0 * a 1 * a 2 * b 3 + a 0 * a 1 * a 3 ^ 2 * b 2 ^ 2 + a 0 *
      a 1 * a 3 ^ 2 * b 2 - 2 * a 0 * a 1 * a 3 * b 0 * b 1 * b 2 - 2 * a 0 * a 1 * a 3 * b 0 * b 2 * b 3 + 2 * a 0
      * a 1 * a 3 * b 0 * b 2 - 2 * a 0 * a 1 * a 3 * b 1 * b 2 * b 3 + 2 * a 0 * a 1 * a 3 * b 1 * b 2 + a 0 * a 1
      * a 3 * b 2 ^ 2 + a 0 * a 1 * a 3 * b 2 - 2 * a 0 * a 1 * b 0 * b 1 * b 2 * b 3 + a 0 * a 2 ^ 2 * a 3 * b 1 ^
      2 + a 0 * a 2 ^ 2 * a 3 * b 1 + a 0 * a 2 ^ 2 * b 1 ^ 2 * b 3 + a 0 * a 2 ^ 2 * b 1 * b 3 ^ 2 + 2 * a 0 * a 2
      ^ 2 * b 1 * b 3 + a 0 * a 2 * a 3 ^ 2 * b 1 ^ 2 + a 0 * a 2 * a 3 ^ 2 * b 1 - 2 * a 0 * a 2 * a 3 * b 0 * b 1
      * b 2 - 2 * a 0 * a 2 * a 3 * b 0 * b 1 * b 3 + a 0 * a 2 * a 3 * b 1 ^ 2 - 2 * a 0 * a 2 * a 3 * b 1 * b 2 *
      b 3 + 2 * a 0 * a 2 * a 3 * b 1 * b 2 + 2 * a 0 * a 2 * a 3 * b 1 * b 3 + a 0 * a 2 * a 3 * b 1 - 2 * a 0 * a
      2 * b 0 * b 1 * b 2 * b 3 + 2 * a 0 * a 2 * b 0 * b 1 * b 3 + 2 * a 0 * a 2 * b 1 ^ 2 * b 3 + 2 * a 0 * a 2 *
      b 1 * b 2 * b 3 + 2 * a 0 * a 2 * b 1 * b 3 ^ 2 + 2 * a 0 * a 2 * b 1 * b 3 + a 0 * a 3 ^ 2 * b 1 ^ 2 * b 2 +
      a 0 * a 3 ^ 2 * b 1 * b 2 ^ 2 + 2 * a 0 * a 3 ^ 2 * b 1 * b 2 - 2 * a 0 * a 3 * b 0 * b 1 * b 2 * b 3 + 2 * a
      0 * a 3 * b 0 * b 1 * b 2 + 2 * a 0 * a 3 * b 1 ^ 2 * b 2 + 2 * a 0 * a 3 * b 1 * b 2 ^ 2 + 2 * a 0 * a 3 * b
      1 * b 2 * b 3 + 2 * a 0 * a 3 * b 1 * b 2 + a 0 * b 1 ^ 2 * b 2 * b 3 + a 0 * b 1 * b 2 ^ 2 * b 3 + a 0 * b 1
      * b 2 * b 3 ^ 2 + a 0 * b 1 * b 2 * b 3 + a 1 ^ 2 * a 2 * a 3 * b 0 ^ 2 + a 1 ^ 2 * a 2 * a 3 * b 0 + a 1 ^ 2
      * a 2 * b 0 ^ 2 * b 3 + a 1 ^ 2 * a 2 * b 0 * b 3 ^ 2 + 2 * a 1 ^ 2 * a 2 * b 0 * b 3 + a 1 ^ 2 * a 3 * b 0 ^
      2 * b 2 + a 1 ^ 2 * a 3 * b 0 * b 2 ^ 2 + 2 * a 1 ^ 2 * a 3 * b 0 * b 2 + a 1 ^ 2 * b 0 ^ 2 * b 2 * b 3 + a 1
      ^ 2 * b 0 * b 2 ^ 2 * b 3 + a 1 ^ 2 * b 0 * b 2 * b 3 ^ 2 + a 1 ^ 2 * b 0 * b 2 * b 3 + a 1 * a 2 ^ 2 * a 3 *
      b 0 ^ 2 + a 1 * a 2 ^ 2 * a 3 * b 0 + a 1 * a 2 ^ 2 * b 0 ^ 2 * b 3 + a 1 * a 2 ^ 2 * b 0 * b 3 ^ 2 + 2 * a 1
      * a 2 ^ 2 * b 0 * b 3 + a 1 * a 2 * a 3 ^ 2 * b 0 ^ 2 + a 1 * a 2 * a 3 ^ 2 * b 0 + a 1 * a 2 * a 3 * b 0 ^ 2
      - 2 * a 1 * a 2 * a 3 * b 0 * b 1 * b 2 - 2 * a 1 * a 2 * a 3 * b 0 * b 1 * b 3 - 2 * a 1 * a 2 * a 3 * b 0 *
      b 2 * b 3 + 2 * a 1 * a 2 * a 3 * b 0 * b 2 + 2 * a 1 * a 2 * a 3 * b 0 * b 3 + a 1 * a 2 * a 3 * b 0 + 2 * a
      1 * a 2 * b 0 ^ 2 * b 3 - 2 * a 1 * a 2 * b 0 * b 1 * b 2 * b 3 + 2 * a 1 * a 2 * b 0 * b 1 * b 3 + 2 * a 1 *
      a 2 * b 0 * b 2 * b 3 + 2 * a 1 * a 2 * b 0 * b 3 ^ 2 + 2 * a 1 * a 2 * b 0 * b 3 + a 1 * a 3 ^ 2 * b 0 ^ 2 *
      b 2 + a 1 * a 3 ^ 2 * b 0 * b 2 ^ 2 + 2 * a 1 * a 3 ^ 2 * b 0 * b 2 + 2 * a 1 * a 3 * b 0 ^ 2 * b 2 - 2 * a 1
      * a 3 * b 0 * b 1 * b 2 * b 3 + 2 * a 1 * a 3 * b 0 * b 1 * b 2 + 2 * a 1 * a 3 * b 0 * b 2 ^ 2 + 2 * a 1 * a
      3 * b 0 * b 2 * b 3 + 2 * a 1 * a 3 * b 0 * b 2 + a 1 * b 0 ^ 2 * b 2 * b 3 + a 1 * b 0 * b 2 ^ 2 * b 3 + a 1
      * b 0 * b 2 * b 3 ^ 2 + a 1 * b 0 * b 2 * b 3 + a 2 ^ 2 * a 3 * b 0 ^ 2 * b 1 + a 2 ^ 2 * a 3 * b 0 * b 1 ^ 2
      + a 2 ^ 2 * b 0 ^ 2 * b 1 * b 3 + a 2 ^ 2 * b 0 * b 1 ^ 2 * b 3 + a 2 ^ 2 * b 0 * b 1 * b 3 ^ 2 + a 2 ^ 2 * b
      0 * b 1 * b 3 + a 2 * a 3 ^ 2 * b 0 ^ 2 * b 1 + a 2 * a 3 ^ 2 * b 0 * b 1 ^ 2 - 2 * a 2 * a 3 * b 0 * b 1 * b
      2 * b 3 + a 2 * b 0 ^ 2 * b 1 * b 3 + a 2 * b 0 * b 1 ^ 2 * b 3 + a 2 * b 0 * b 1 * b 3 ^ 2 + a 2 * b 0 * b 1
      * b 3 + a 3 ^ 2 * b 0 ^ 2 * b 1 * b 2 + a 3 ^ 2 * b 0 * b 1 ^ 2 * b 2 + a 3 ^ 2 * b 0 * b 1 * b 2 ^ 2 + a 3 ^
      2 * b 0 * b 1 * b 2 + a 3 * b 0 ^ 2 * b 1 * b 2 + a 3 * b 0 * b 1 ^ 2 * b 2 + a 3 * b 0 * b 1 * b 2 ^ 2 + a 3
      * b 0 * b 1 * b 2 := by
  simp only [cr_0, y0_0, y3_0, y6_0, y8_0]
  all_goals ring

noncomputable def cr_1 (a b : Fin 4 → ℝ) : ℝ := y0_1 a b + y3_1 a b - y6_1 a b - y8_1 a b

theorem cr_1_eq (a b : Fin 4 → ℝ) : cr_1 a b =
    a 1 ^ 2 * a 2 * b 3 ^ 2 + a 1 ^ 2 * a 2 * b 3 + a 1 ^ 2 * a 3 * b 2 ^ 2 + a 1 ^ 2 * a 3 * b 2 + a 1 ^ 2 * b 2 ^
      2 * b 3 + a 1 ^ 2 * b 2 * b 3 ^ 2 + a 1 * a 2 ^ 2 * b 3 ^ 2 + a 1 * a 2 ^ 2 * b 3 - 2 * a 1 * a 2 * a 3 * b 1
      * b 2 - 2 * a 1 * a 2 * a 3 * b 1 * b 3 - 2 * a 1 * a 2 * a 3 * b 2 * b 3 - 2 * a 1 * a 2 * b 1 * b 2 * b 3 +
      2 * a 1 * a 2 * b 1 * b 3 + 2 * a 1 * a 2 * b 3 ^ 2 + 2 * a 1 * a 2 * b 3 + a 1 * a 3 ^ 2 * b 2 ^ 2 + a 1 * a
      3 ^ 2 * b 2 - 2 * a 1 * a 3 * b 1 * b 2 * b 3 + 2 * a 1 * a 3 * b 1 * b 2 + 2 * a 1 * a 3 * b 2 ^ 2 + 2 * a 1
      * a 3 * b 2 + a 1 * b 2 ^ 2 * b 3 + a 1 * b 2 * b 3 ^ 2 + a 2 ^ 2 * a 3 * b 1 ^ 2 + a 2 ^ 2 * a 3 * b 1 + a 2
      ^ 2 * b 1 ^ 2 * b 3 + a 2 ^ 2 * b 1 * b 3 ^ 2 + 2 * a 2 ^ 2 * b 1 * b 3 + a 2 * a 3 ^ 2 * b 1 ^ 2 + a 2 * a 3
      ^ 2 * b 1 - 2 * a 2 * a 3 * b 1 * b 2 * b 3 + a 2 * b 1 ^ 2 * b 3 + a 2 * b 1 * b 3 ^ 2 + 2 * a 2 * b 1 * b 3
      + a 3 ^ 2 * b 1 ^ 2 * b 2 + a 3 ^ 2 * b 1 * b 2 ^ 2 + 2 * a 3 ^ 2 * b 1 * b 2 + a 3 * b 1 ^ 2 * b 2 + a 3 * b
      1 * b 2 ^ 2 + 2 * a 3 * b 1 * b 2 := by
  simp only [cr_1, y0_1, y3_1, y6_1, y8_1]
  all_goals ring

noncomputable def cr_2 (a b : Fin 4 → ℝ) : ℝ := y0_2 a b + y3_2 a b - y6_2 a b - y8_2 a b

theorem cr_2_eq (a b : Fin 4 → ℝ) : cr_2 a b =
    a 0 ^ 2 * a 2 * b 3 ^ 2 + a 0 ^ 2 * a 2 * b 3 + a 0 ^ 2 * a 3 * b 2 ^ 2 + a 0 ^ 2 * a 3 * b 2 + a 0 ^ 2 * b 2 ^
      2 * b 3 + a 0 ^ 2 * b 2 * b 3 ^ 2 + a 0 * a 2 ^ 2 * b 3 ^ 2 + a 0 * a 2 ^ 2 * b 3 - 2 * a 0 * a 2 * a 3 * b 0
      * b 2 - 2 * a 0 * a 2 * a 3 * b 0 * b 3 - 2 * a 0 * a 2 * a 3 * b 2 * b 3 - 2 * a 0 * a 2 * b 0 * b 2 * b 3 +
      2 * a 0 * a 2 * b 0 * b 3 + 2 * a 0 * a 2 * b 3 ^ 2 + 2 * a 0 * a 2 * b 3 + a 0 * a 3 ^ 2 * b 2 ^ 2 + a 0 * a
      3 ^ 2 * b 2 - 2 * a 0 * a 3 * b 0 * b 2 * b 3 + 2 * a 0 * a 3 * b 0 * b 2 + 2 * a 0 * a 3 * b 2 ^ 2 + 2 * a 0
      * a 3 * b 2 + a 0 * b 2 ^ 2 * b 3 + a 0 * b 2 * b 3 ^ 2 + a 2 ^ 2 * a 3 * b 0 ^ 2 + a 2 ^ 2 * a 3 * b 0 + a 2
      ^ 2 * b 0 ^ 2 * b 3 + a 2 ^ 2 * b 0 * b 3 ^ 2 + 2 * a 2 ^ 2 * b 0 * b 3 + a 2 * a 3 ^ 2 * b 0 ^ 2 + a 2 * a 3
      ^ 2 * b 0 - 2 * a 2 * a 3 * b 0 * b 2 * b 3 + a 2 * b 0 ^ 2 * b 3 + a 2 * b 0 * b 3 ^ 2 + 2 * a 2 * b 0 * b 3
      + a 3 ^ 2 * b 0 ^ 2 * b 2 + a 3 ^ 2 * b 0 * b 2 ^ 2 + 2 * a 3 ^ 2 * b 0 * b 2 + a 3 * b 0 ^ 2 * b 2 + a 3 * b
      0 * b 2 ^ 2 + 2 * a 3 * b 0 * b 2 := by
  simp only [cr_2, y0_2, y3_2, y6_2, y8_2]
  all_goals ring

noncomputable def cr_3 (a b : Fin 4 → ℝ) : ℝ := y0_3 a b + y3_3 a b - y6_3 a b - y8_3 a b

theorem cr_3_eq (a b : Fin 4 → ℝ) : cr_3 a b =
    a 0 ^ 2 * a 1 * b 3 ^ 2 + a 0 ^ 2 * a 1 * b 3 + a 0 ^ 2 * a 3 * b 1 ^ 2 + a 0 ^ 2 * a 3 * b 1 + a 0 ^ 2 * b 1 ^
      2 * b 3 + a 0 ^ 2 * b 1 * b 3 ^ 2 + 2 * a 0 ^ 2 * b 1 * b 3 + a 0 * a 1 ^ 2 * b 3 ^ 2 + a 0 * a 1 ^ 2 * b 3 -
      2 * a 0 * a 1 * a 3 * b 0 * b 1 - 2 * a 0 * a 1 * a 3 * b 0 * b 3 - 2 * a 0 * a 1 * a 3 * b 1 * b 3 - 2 * a 0
      * a 1 * b 0 * b 1 * b 3 + a 0 * a 3 ^ 2 * b 1 ^ 2 + a 0 * a 3 ^ 2 * b 1 - 2 * a 0 * a 3 * b 0 * b 1 * b 3 + 2
      * a 0 * a 3 * b 1 ^ 2 + 2 * a 0 * a 3 * b 1 * b 3 + 2 * a 0 * a 3 * b 1 + a 0 * b 1 ^ 2 * b 3 + a 0 * b 1 * b
      3 ^ 2 + 2 * a 0 * b 1 * b 3 + a 1 ^ 2 * a 3 * b 0 ^ 2 + a 1 ^ 2 * a 3 * b 0 + a 1 ^ 2 * b 0 ^ 2 * b 3 + a 1 ^
      2 * b 0 * b 3 ^ 2 + 2 * a 1 ^ 2 * b 0 * b 3 + a 1 * a 3 ^ 2 * b 0 ^ 2 + a 1 * a 3 ^ 2 * b 0 + 2 * a 1 * a 3 *
      b 0 ^ 2 - 2 * a 1 * a 3 * b 0 * b 1 * b 3 + 2 * a 1 * a 3 * b 0 * b 3 + 2 * a 1 * a 3 * b 0 + a 1 * b 0 ^ 2 *
      b 3 + a 1 * b 0 * b 3 ^ 2 + 2 * a 1 * b 0 * b 3 + a 3 ^ 2 * b 0 ^ 2 * b 1 + a 3 ^ 2 * b 0 * b 1 ^ 2 + a 3 * b
      0 ^ 2 * b 1 + a 3 * b 0 * b 1 ^ 2 := by
  simp only [cr_3, y0_3, y3_3, y6_3, y8_3]
  all_goals ring

noncomputable def cr_4 (a b : Fin 4 → ℝ) : ℝ := y0_4 a b + y3_4 a b - y6_4 a b - y8_4 a b

theorem cr_4_eq (a b : Fin 4 → ℝ) : cr_4 a b =
    a 0 ^ 2 * a 1 * b 2 ^ 2 + a 0 ^ 2 * a 1 * b 2 + a 0 ^ 2 * a 2 * b 1 ^ 2 + a 0 ^ 2 * a 2 * b 1 + a 0 ^ 2 * b 1 ^
      2 * b 2 + a 0 ^ 2 * b 1 * b 2 ^ 2 + 2 * a 0 ^ 2 * b 1 * b 2 + a 0 * a 1 ^ 2 * b 2 ^ 2 + a 0 * a 1 ^ 2 * b 2 -
      2 * a 0 * a 1 * a 2 * b 0 * b 1 - 2 * a 0 * a 1 * a 2 * b 0 * b 2 - 2 * a 0 * a 1 * a 2 * b 1 * b 2 - 2 * a 0
      * a 1 * b 0 * b 1 * b 2 + a 0 * a 2 ^ 2 * b 1 ^ 2 + a 0 * a 2 ^ 2 * b 1 - 2 * a 0 * a 2 * b 0 * b 1 * b 2 + 2
      * a 0 * a 2 * b 1 ^ 2 + 2 * a 0 * a 2 * b 1 * b 2 + 2 * a 0 * a 2 * b 1 + a 0 * b 1 ^ 2 * b 2 + a 0 * b 1 * b
      2 ^ 2 + 2 * a 0 * b 1 * b 2 + a 1 ^ 2 * a 2 * b 0 ^ 2 + a 1 ^ 2 * a 2 * b 0 + a 1 ^ 2 * b 0 ^ 2 * b 2 + a 1 ^
      2 * b 0 * b 2 ^ 2 + 2 * a 1 ^ 2 * b 0 * b 2 + a 1 * a 2 ^ 2 * b 0 ^ 2 + a 1 * a 2 ^ 2 * b 0 + 2 * a 1 * a 2 *
      b 0 ^ 2 - 2 * a 1 * a 2 * b 0 * b 1 * b 2 + 2 * a 1 * a 2 * b 0 * b 2 + 2 * a 1 * a 2 * b 0 + a 1 * b 0 ^ 2 *
      b 2 + a 1 * b 0 * b 2 ^ 2 + 2 * a 1 * b 0 * b 2 + a 2 ^ 2 * b 0 ^ 2 * b 1 + a 2 ^ 2 * b 0 * b 1 ^ 2 + a 2 * b
      0 ^ 2 * b 1 + a 2 * b 0 * b 1 ^ 2 := by
  simp only [cr_4, y0_4, y3_4, y6_4, y8_4]
  all_goals ring

noncomputable def cr_5 (a b : Fin 4 → ℝ) : ℝ := y0_5 a b

theorem cr_5_eq (a b : Fin 4 → ℝ) : cr_5 a b =
    a 2 ^ 2 * b 3 ^ 2 + a 2 ^ 2 * b 3 - 2 * a 2 * a 3 * b 2 * b 3 + a 2 * b 3 ^ 2 + a 2 * b 3 + a 3 ^ 2 * b 2 ^ 2 +
      a 3 ^ 2 * b 2 + a 3 * b 2 ^ 2 + a 3 * b 2 := by
  simp only [cr_5, y0_5]
  all_goals ring

noncomputable def cr_6 (a b : Fin 4 → ℝ) : ℝ := y0_6 a b

theorem cr_6_eq (a b : Fin 4 → ℝ) : cr_6 a b =
    a 1 ^ 2 * b 3 ^ 2 + a 1 ^ 2 * b 3 - 2 * a 1 * a 3 * b 1 * b 3 + a 1 * b 3 ^ 2 + a 1 * b 3 + a 3 ^ 2 * b 1 ^ 2 +
      a 3 ^ 2 * b 1 + a 3 * b 1 ^ 2 + a 3 * b 1 := by
  simp only [cr_6, y0_6]
  all_goals ring

noncomputable def cr_7 (a b : Fin 4 → ℝ) : ℝ := y0_7 a b

theorem cr_7_eq (a b : Fin 4 → ℝ) : cr_7 a b =
    a 1 ^ 2 * b 2 ^ 2 + a 1 ^ 2 * b 2 - 2 * a 1 * a 2 * b 1 * b 2 + a 1 * b 2 ^ 2 + a 1 * b 2 + a 2 ^ 2 * b 1 ^ 2 +
      a 2 ^ 2 * b 1 + a 2 * b 1 ^ 2 + a 2 * b 1 := by
  simp only [cr_7, y0_7]
  all_goals ring

noncomputable def cr_8 (a b : Fin 4 → ℝ) : ℝ := y0_8 a b

theorem cr_8_eq (a b : Fin 4 → ℝ) : cr_8 a b =
    a 0 ^ 2 * b 3 ^ 2 + a 0 ^ 2 * b 3 - 2 * a 0 * a 3 * b 0 * b 3 + a 0 * b 3 ^ 2 + a 0 * b 3 + a 3 ^ 2 * b 0 ^ 2 +
      a 3 ^ 2 * b 0 + a 3 * b 0 ^ 2 + a 3 * b 0 := by
  simp only [cr_8, y0_8]
  all_goals ring

noncomputable def cr_9 (a b : Fin 4 → ℝ) : ℝ := y0_9 a b

theorem cr_9_eq (a b : Fin 4 → ℝ) : cr_9 a b =
    a 0 ^ 2 * b 2 ^ 2 + a 0 ^ 2 * b 2 - 2 * a 0 * a 2 * b 0 * b 2 + a 0 * b 2 ^ 2 + a 0 * b 2 + a 2 ^ 2 * b 0 ^ 2 +
      a 2 ^ 2 * b 0 + a 2 * b 0 ^ 2 + a 2 * b 0 := by
  simp only [cr_9, y0_9]
  all_goals ring

noncomputable def cr_10 (a b : Fin 4 → ℝ) : ℝ := y0_10 a b

theorem cr_10_eq (a b : Fin 4 → ℝ) : cr_10 a b =
    a 0 ^ 2 * b 1 ^ 2 + a 0 ^ 2 * b 1 - 2 * a 0 * a 1 * b 0 * b 1 + a 0 * b 1 ^ 2 + a 0 * b 1 + a 1 ^ 2 * b 0 ^ 2 +
      a 1 ^ 2 * b 0 + a 1 * b 0 ^ 2 + a 1 * b 0 := by
  simp only [cr_10, y0_10]
  all_goals ring

/-- Coefficient of `E 0 ^ 2`, left side. -/
noncomputable def coeffLeft_0 (a b : Fin 4 → ℝ) : ℝ := ca_0 a b * cc_0 a b

/-- Right side. -/
noncomputable def coeffRight_0 (a b : Fin 4 → ℝ) : ℝ := mv (twoLeavesMonos_0 (1 + tot a) (1 + tot b)) a b

/-- Coefficient of `E 0 * E 1`, left side. -/
noncomputable def coeffLeft_1 (a b : Fin 4 → ℝ) : ℝ := 2 * cc_0 a b * cq_0 a b

/-- Right side. -/
noncomputable def coeffRight_1 (a b : Fin 4 → ℝ) : ℝ := mv (twoLeavesMonos_1 (1 + tot a) (1 + tot b)) a b

/-- Coefficient of `E 0 * E 2`, left side. -/
noncomputable def coeffLeft_2 (a b : Fin 4 → ℝ) : ℝ := 2 * ca_0 a b * cp_0 a b

/-- Right side. -/
noncomputable def coeffRight_2 (a b : Fin 4 → ℝ) : ℝ := mv (twoLeavesMonos_2 (1 + tot a) (1 + tot b)) a b

/-- Coefficient of `E 0 * E 3`, left side. -/
noncomputable def coeffLeft_3 (a b : Fin 4 → ℝ) : ℝ := 2 * ce_0 a b * ch_0 a b + 2 * cp_0 a b * cq_0 a b - 2 * cf_0 a b *
      cg_0 a b

/-- Right side. -/
noncomputable def coeffRight_3 (a b : Fin 4 → ℝ) : ℝ := mv (twoLeavesMonos_3 (1 + tot a) (1 + tot b)) a b

/-- Coefficient of `E 0 * q 0`, left side. -/
noncomputable def coeffLeft_4 (a b : Fin 4 → ℝ) : ℝ := cx_1 a b * ca_0 a b + cy_1 a b * cc_0 a b - cs_1 a b * cn_0 a b

/-- Right side. -/
noncomputable def coeffRight_4 (a b : Fin 4 → ℝ) : ℝ := mv (twoLeavesMonos_4 (1 + tot a) (1 + tot b)) a b + mv (twoLeavesMonos_5 (1 + tot a) (1 +
      tot b)) a b

/-- Coefficient of `E 0 * q 1`, left side. -/
noncomputable def coeffLeft_5 (a b : Fin 4 → ℝ) : ℝ := cx_2 a b * ca_0 a b + cy_2 a b * cc_0 a b - cs_2 a b * cn_0 a b

/-- Right side. -/
noncomputable def coeffRight_5 (a b : Fin 4 → ℝ) : ℝ := mv (twoLeavesMonos_4 (1 + tot a) (1 + tot b)) a b + mv (twoLeavesMonos_6 (1 + tot a) (1 +
      tot b)) a b

/-- Coefficient of `E 0 * q 2`, left side. -/
noncomputable def coeffLeft_6 (a b : Fin 4 → ℝ) : ℝ := cx_3 a b * ca_0 a b + cy_3 a b * cc_0 a b - cs_3 a b * cn_0 a b

/-- Right side. -/
noncomputable def coeffRight_6 (a b : Fin 4 → ℝ) : ℝ := mv (twoLeavesMonos_4 (1 + tot a) (1 + tot b)) a b + mv (twoLeavesMonos_7 (1 + tot a) (1 +
      tot b)) a b

/-- Coefficient of `E 0 * q 3`, left side. -/
noncomputable def coeffLeft_7 (a b : Fin 4 → ℝ) : ℝ := cx_4 a b * ca_0 a b + cy_4 a b * cc_0 a b - cs_4 a b * cn_0 a b

/-- Right side. -/
noncomputable def coeffRight_7 (a b : Fin 4 → ℝ) : ℝ := mv (twoLeavesMonos_4 (1 + tot a) (1 + tot b)) a b + mv (twoLeavesMonos_8 (1 + tot a) (1 +
      tot b)) a b

/-- Coefficient of `E 0`, left side. -/
noncomputable def coeffLeft_8 (a b : Fin 4 → ℝ) : ℝ := ca_0 a b * cx_0 a b + cc_0 a b * cy_0 a b + ce_0 a b * ch_0 a b +
      cp_0 a b * cq_0 a b - cf_0 a b * cg_0 a b - cn_0 a b * cs_0 a b

/-- Right side. -/
noncomputable def coeffRight_8 (a b : Fin 4 → ℝ) : ℝ := - (1 + tot a) * mv (twoLeavesMonos_4 (1 + tot a) (1 + tot b)) a b - (1 + tot b)
      * mv (twoLeavesMonos_4 (1 + tot a) (1 + tot b)) a b + mv (twoLeavesMonos_4 (1 + tot a) (1 + tot b)) a b

/-- Coefficient of `E 1 ^ 2`, left side. -/
noncomputable def coeffLeft_9 (a b : Fin 4 → ℝ) : ℝ := cb_0 a b * cc_0 a b

/-- Right side. -/
noncomputable def coeffRight_9 (a b : Fin 4 → ℝ) : ℝ := mv (twoLeavesMonos_9 (1 + tot a) (1 + tot b)) a b

/-- Coefficient of `E 1 * E 2`, left side. -/
noncomputable def coeffLeft_10 (a b : Fin 4 → ℝ) : ℝ := 2 * cf_0 a b * cg_0 a b + 2 * cp_0 a b * cq_0 a b - 2 * ce_0 a b *
      ch_0 a b

/-- Right side. -/
noncomputable def coeffRight_10 (a b : Fin 4 → ℝ) : ℝ := mv (twoLeavesMonos_10 (1 + tot a) (1 + tot b)) a b

/-- Coefficient of `E 1 * E 3`, left side. -/
noncomputable def coeffLeft_11 (a b : Fin 4 → ℝ) : ℝ := 2 * cb_0 a b * cp_0 a b

/-- Right side. -/
noncomputable def coeffRight_11 (a b : Fin 4 → ℝ) : ℝ := mv (twoLeavesMonos_11 (1 + tot a) (1 + tot b)) a b

/-- Coefficient of `E 1 * q 0`, left side. -/
noncomputable def coeffLeft_12 (a b : Fin 4 → ℝ) : ℝ := cx_1 a b * cb_0 a b + cy_1 a b * cc_0 a b - ct_1 a b * cn_0 a b

/-- Right side. -/
noncomputable def coeffRight_12 (a b : Fin 4 → ℝ) : ℝ := mv (twoLeavesMonos_12 (1 + tot a) (1 + tot b)) a b + mv (twoLeavesMonos_13 (1 + tot a) (1
      + tot b)) a b

/-- Coefficient of `E 1 * q 1`, left side. -/
noncomputable def coeffLeft_13 (a b : Fin 4 → ℝ) : ℝ := cx_2 a b * cb_0 a b + cy_2 a b * cc_0 a b - ct_2 a b * cn_0 a b

/-- Right side. -/
noncomputable def coeffRight_13 (a b : Fin 4 → ℝ) : ℝ := mv (twoLeavesMonos_12 (1 + tot a) (1 + tot b)) a b + mv (twoLeavesMonos_14 (1 + tot a) (1
      + tot b)) a b

/-- Coefficient of `E 1 * q 2`, left side. -/
noncomputable def coeffLeft_14 (a b : Fin 4 → ℝ) : ℝ := cx_3 a b * cb_0 a b + cy_3 a b * cc_0 a b - ct_3 a b * cn_0 a b

/-- Right side. -/
noncomputable def coeffRight_14 (a b : Fin 4 → ℝ) : ℝ := mv (twoLeavesMonos_12 (1 + tot a) (1 + tot b)) a b + mv (twoLeavesMonos_15 (1 + tot a) (1
      + tot b)) a b

/-- Coefficient of `E 1 * q 3`, left side. -/
noncomputable def coeffLeft_15 (a b : Fin 4 → ℝ) : ℝ := cx_4 a b * cb_0 a b + cy_4 a b * cc_0 a b - ct_4 a b * cn_0 a b

/-- Right side. -/
noncomputable def coeffRight_15 (a b : Fin 4 → ℝ) : ℝ := mv (twoLeavesMonos_12 (1 + tot a) (1 + tot b)) a b + mv (twoLeavesMonos_16 (1 + tot a) (1
      + tot b)) a b

/-- Coefficient of `E 1`, left side. -/
noncomputable def coeffLeft_16 (a b : Fin 4 → ℝ) : ℝ := cb_0 a b * cx_0 a b + cc_0 a b * cy_0 a b + cf_0 a b * cg_0 a b +
      cp_0 a b * cq_0 a b - ce_0 a b * ch_0 a b - cn_0 a b * ct_0 a b

/-- Right side. -/
noncomputable def coeffRight_16 (a b : Fin 4 → ℝ) : ℝ := - (1 + tot a) * mv (twoLeavesMonos_12 (1 + tot a) (1 + tot b)) a b - (1 + tot
      b) * mv (twoLeavesMonos_12 (1 + tot a) (1 + tot b)) a b + mv (twoLeavesMonos_12 (1 + tot a) (1 + tot b)) a b

/-- Coefficient of `E 2 ^ 2`, left side. -/
noncomputable def coeffLeft_17 (a b : Fin 4 → ℝ) : ℝ := ca_0 a b * cd_0 a b

/-- Right side. -/
noncomputable def coeffRight_17 (a b : Fin 4 → ℝ) : ℝ := mv (twoLeavesMonos_17 (1 + tot a) (1 + tot b)) a b

/-- Coefficient of `E 2 * E 3`, left side. -/
noncomputable def coeffLeft_18 (a b : Fin 4 → ℝ) : ℝ := 2 * cd_0 a b * cq_0 a b

/-- Right side. -/
noncomputable def coeffRight_18 (a b : Fin 4 → ℝ) : ℝ := mv (twoLeavesMonos_18 (1 + tot a) (1 + tot b)) a b

/-- Coefficient of `E 2 * q 0`, left side. -/
noncomputable def coeffLeft_19 (a b : Fin 4 → ℝ) : ℝ := cx_1 a b * ca_0 a b + cy_1 a b * cd_0 a b - cu_1 a b * cn_0 a b

/-- Right side. -/
noncomputable def coeffRight_19 (a b : Fin 4 → ℝ) : ℝ := mv (twoLeavesMonos_19 (1 + tot a) (1 + tot b)) a b + mv (twoLeavesMonos_20 (1 + tot a) (1
      + tot b)) a b

/-- Coefficient of `E 2 * q 1`, left side. -/
noncomputable def coeffLeft_20 (a b : Fin 4 → ℝ) : ℝ := cx_2 a b * ca_0 a b + cy_2 a b * cd_0 a b - cu_2 a b * cn_0 a b

/-- Right side. -/
noncomputable def coeffRight_20 (a b : Fin 4 → ℝ) : ℝ := mv (twoLeavesMonos_19 (1 + tot a) (1 + tot b)) a b + mv (twoLeavesMonos_21 (1 + tot a) (1
      + tot b)) a b

/-- Coefficient of `E 2 * q 2`, left side. -/
noncomputable def coeffLeft_21 (a b : Fin 4 → ℝ) : ℝ := cx_3 a b * ca_0 a b + cy_3 a b * cd_0 a b - cu_3 a b * cn_0 a b

/-- Right side. -/
noncomputable def coeffRight_21 (a b : Fin 4 → ℝ) : ℝ := mv (twoLeavesMonos_19 (1 + tot a) (1 + tot b)) a b + mv (twoLeavesMonos_22 (1 + tot a) (1
      + tot b)) a b

/-- Coefficient of `E 2 * q 3`, left side. -/
noncomputable def coeffLeft_22 (a b : Fin 4 → ℝ) : ℝ := cx_4 a b * ca_0 a b + cy_4 a b * cd_0 a b - cu_4 a b * cn_0 a b

/-- Right side. -/
noncomputable def coeffRight_22 (a b : Fin 4 → ℝ) : ℝ := mv (twoLeavesMonos_19 (1 + tot a) (1 + tot b)) a b + mv (twoLeavesMonos_23 (1 + tot a) (1
      + tot b)) a b

/-- Coefficient of `E 2`, left side. -/
noncomputable def coeffLeft_23 (a b : Fin 4 → ℝ) : ℝ := ca_0 a b * cx_0 a b + cd_0 a b * cy_0 a b + cf_0 a b * cg_0 a b +
      cp_0 a b * cq_0 a b - ce_0 a b * ch_0 a b - cn_0 a b * cu_0 a b

/-- Right side. -/
noncomputable def coeffRight_23 (a b : Fin 4 → ℝ) : ℝ := - (1 + tot a) * mv (twoLeavesMonos_19 (1 + tot a) (1 + tot b)) a b - (1 + tot
      b) * mv (twoLeavesMonos_19 (1 + tot a) (1 + tot b)) a b + mv (twoLeavesMonos_19 (1 + tot a) (1 + tot b)) a b

/-- Coefficient of `E 3 ^ 2`, left side. -/
noncomputable def coeffLeft_24 (a b : Fin 4 → ℝ) : ℝ := cb_0 a b * cd_0 a b

/-- Right side. -/
noncomputable def coeffRight_24 (a b : Fin 4 → ℝ) : ℝ := mv (twoLeavesMonos_24 (1 + tot a) (1 + tot b)) a b

/-- Coefficient of `E 3 * q 0`, left side. -/
noncomputable def coeffLeft_25 (a b : Fin 4 → ℝ) : ℝ := cx_1 a b * cb_0 a b + cy_1 a b * cd_0 a b - cv_1 a b * cn_0 a b

/-- Right side. -/
noncomputable def coeffRight_25 (a b : Fin 4 → ℝ) : ℝ := mv (twoLeavesMonos_25 (1 + tot a) (1 + tot b)) a b + mv (twoLeavesMonos_26 (1 + tot a) (1
      + tot b)) a b

/-- Coefficient of `E 3 * q 1`, left side. -/
noncomputable def coeffLeft_26 (a b : Fin 4 → ℝ) : ℝ := cx_2 a b * cb_0 a b + cy_2 a b * cd_0 a b - cv_2 a b * cn_0 a b

/-- Right side. -/
noncomputable def coeffRight_26 (a b : Fin 4 → ℝ) : ℝ := mv (twoLeavesMonos_25 (1 + tot a) (1 + tot b)) a b + mv (twoLeavesMonos_27 (1 + tot a) (1
      + tot b)) a b

/-- Coefficient of `E 3 * q 2`, left side. -/
noncomputable def coeffLeft_27 (a b : Fin 4 → ℝ) : ℝ := cx_3 a b * cb_0 a b + cy_3 a b * cd_0 a b - cv_3 a b * cn_0 a b

/-- Right side. -/
noncomputable def coeffRight_27 (a b : Fin 4 → ℝ) : ℝ := mv (twoLeavesMonos_25 (1 + tot a) (1 + tot b)) a b + mv (twoLeavesMonos_28 (1 + tot a) (1
      + tot b)) a b

/-- Coefficient of `E 3 * q 3`, left side. -/
noncomputable def coeffLeft_28 (a b : Fin 4 → ℝ) : ℝ := cx_4 a b * cb_0 a b + cy_4 a b * cd_0 a b - cv_4 a b * cn_0 a b

/-- Right side. -/
noncomputable def coeffRight_28 (a b : Fin 4 → ℝ) : ℝ := mv (twoLeavesMonos_25 (1 + tot a) (1 + tot b)) a b + mv (twoLeavesMonos_29 (1 + tot a) (1
      + tot b)) a b

/-- Coefficient of `E 3`, left side. -/
noncomputable def coeffLeft_29 (a b : Fin 4 → ℝ) : ℝ := cb_0 a b * cx_0 a b + cd_0 a b * cy_0 a b + ce_0 a b * ch_0 a b +
      cp_0 a b * cq_0 a b - cf_0 a b * cg_0 a b - cn_0 a b * cv_0 a b

/-- Right side. -/
noncomputable def coeffRight_29 (a b : Fin 4 → ℝ) : ℝ := - (1 + tot a) * mv (twoLeavesMonos_25 (1 + tot a) (1 + tot b)) a b - (1 + tot
      b) * mv (twoLeavesMonos_25 (1 + tot a) (1 + tot b)) a b + mv (twoLeavesMonos_25 (1 + tot a) (1 + tot b)) a b

/-- Coefficient of `q 0 ^ 2`, left side. -/
noncomputable def coeffLeft_30 (a b : Fin 4 → ℝ) : ℝ := cz_1 a b * cw_1 a b

/-- Right side. -/
noncomputable def coeffRight_30 (a b : Fin 4 → ℝ) : ℝ := mv (twoLeavesMonos_30 (1 + tot a) (1 + tot b)) a b + mv (twoLeavesMonos_31 (1 + tot a) (1
      + tot b)) a b + mv (twoLeavesMonos_35 (1 + tot a) (1 + tot b)) a b

/-- Coefficient of `q 0 * q 1`, left side. -/
noncomputable def coeffLeft_31 (a b : Fin 4 → ℝ) : ℝ := cz_1 a b * cw_2 a b + cz_2 a b * cw_1 a b - cr_5 a b * cn_0 a b

/-- Right side. -/
noncomputable def coeffRight_31 (a b : Fin 4 → ℝ) : ℝ := 2 * mv (twoLeavesMonos_30 (1 + tot a) (1 + tot b)) a b + mv (twoLeavesMonos_31 (1 + tot a)
      (1 + tot b)) a b + mv (twoLeavesMonos_32 (1 + tot a) (1 + tot b)) a b + mv (twoLeavesMonos_36 (1 + tot a) (1 + tot b)) a b

/-- Coefficient of `q 0 * q 2`, left side. -/
noncomputable def coeffLeft_32 (a b : Fin 4 → ℝ) : ℝ := cw_1 a b * cz_3 a b + cw_3 a b * cz_1 a b - cr_6 a b * cn_0 a b

/-- Right side. -/
noncomputable def coeffRight_32 (a b : Fin 4 → ℝ) : ℝ := 2 * mv (twoLeavesMonos_30 (1 + tot a) (1 + tot b)) a b + mv (twoLeavesMonos_31 (1 + tot a)
      (1 + tot b)) a b + mv (twoLeavesMonos_33 (1 + tot a) (1 + tot b)) a b + mv (twoLeavesMonos_37 (1 + tot a) (1 + tot b)) a b

/-- Coefficient of `q 0 * q 3`, left side. -/
noncomputable def coeffLeft_33 (a b : Fin 4 → ℝ) : ℝ := cw_1 a b * cz_4 a b + cw_4 a b * cz_1 a b - cr_7 a b * cn_0 a b

/-- Right side. -/
noncomputable def coeffRight_33 (a b : Fin 4 → ℝ) : ℝ := 2 * mv (twoLeavesMonos_30 (1 + tot a) (1 + tot b)) a b + mv (twoLeavesMonos_31 (1 + tot a)
      (1 + tot b)) a b + mv (twoLeavesMonos_34 (1 + tot a) (1 + tot b)) a b + mv (twoLeavesMonos_38 (1 + tot a) (1 + tot b)) a b

/-- Coefficient of `q 0`, left side. -/
noncomputable def coeffLeft_34 (a b : Fin 4 → ℝ) : ℝ := cw_1 a b * cz_0 a b + cz_1 a b * cw_0 a b - cr_1 a b * cn_0 a b

/-- Right side. -/
noncomputable def coeffRight_34 (a b : Fin 4 → ℝ) : ℝ := - 2 * (1 + tot a) * mv (twoLeavesMonos_30 (1 + tot a) (1 + tot b)) a b - (1 +
      tot a) * mv (twoLeavesMonos_31 (1 + tot a) (1 + tot b)) a b - 2 * (1 + tot b) * mv (twoLeavesMonos_30 (1 + tot a) (1 + tot b)) a b -
      (1 + tot b) * mv (twoLeavesMonos_31 (1 + tot a) (1 + tot b)) a b + 2 * mv (twoLeavesMonos_30 (1 + tot a) (1 + tot b)) a b + mv (twoLeavesMonos_31
      (1 + tot a) (1 + tot b)) a b + mv (twoLeavesMonos_35 (1 + tot a) (1 + tot b)) a b

/-- Coefficient of `q 1 ^ 2`, left side. -/
noncomputable def coeffLeft_35 (a b : Fin 4 → ℝ) : ℝ := cz_2 a b * cw_2 a b

/-- Right side. -/
noncomputable def coeffRight_35 (a b : Fin 4 → ℝ) : ℝ := mv (twoLeavesMonos_30 (1 + tot a) (1 + tot b)) a b + mv (twoLeavesMonos_32 (1 + tot a) (1
      + tot b)) a b + mv (twoLeavesMonos_39 (1 + tot a) (1 + tot b)) a b

/-- Coefficient of `q 1 * q 2`, left side. -/
noncomputable def coeffLeft_36 (a b : Fin 4 → ℝ) : ℝ := cw_2 a b * cz_3 a b + cw_3 a b * cz_2 a b - cr_8 a b * cn_0 a b

/-- Right side. -/
noncomputable def coeffRight_36 (a b : Fin 4 → ℝ) : ℝ := 2 * mv (twoLeavesMonos_30 (1 + tot a) (1 + tot b)) a b + mv (twoLeavesMonos_32 (1 + tot a)
      (1 + tot b)) a b + mv (twoLeavesMonos_33 (1 + tot a) (1 + tot b)) a b + mv (twoLeavesMonos_40 (1 + tot a) (1 + tot b)) a b

/-- Coefficient of `q 1 * q 3`, left side. -/
noncomputable def coeffLeft_37 (a b : Fin 4 → ℝ) : ℝ := cw_2 a b * cz_4 a b + cw_4 a b * cz_2 a b - cr_9 a b * cn_0 a b

/-- Right side. -/
noncomputable def coeffRight_37 (a b : Fin 4 → ℝ) : ℝ := 2 * mv (twoLeavesMonos_30 (1 + tot a) (1 + tot b)) a b + mv (twoLeavesMonos_32 (1 + tot a)
      (1 + tot b)) a b + mv (twoLeavesMonos_34 (1 + tot a) (1 + tot b)) a b + mv (twoLeavesMonos_41 (1 + tot a) (1 + tot b)) a b

/-- Coefficient of `q 1`, left side. -/
noncomputable def coeffLeft_38 (a b : Fin 4 → ℝ) : ℝ := cw_2 a b * cz_0 a b + cz_2 a b * cw_0 a b - cr_2 a b * cn_0 a b

/-- Right side. -/
noncomputable def coeffRight_38 (a b : Fin 4 → ℝ) : ℝ := - 2 * (1 + tot a) * mv (twoLeavesMonos_30 (1 + tot a) (1 + tot b)) a b - (1 +
      tot a) * mv (twoLeavesMonos_32 (1 + tot a) (1 + tot b)) a b - 2 * (1 + tot b) * mv (twoLeavesMonos_30 (1 + tot a) (1 + tot b)) a b -
      (1 + tot b) * mv (twoLeavesMonos_32 (1 + tot a) (1 + tot b)) a b + 2 * mv (twoLeavesMonos_30 (1 + tot a) (1 + tot b)) a b + mv (twoLeavesMonos_32
      (1 + tot a) (1 + tot b)) a b + mv (twoLeavesMonos_39 (1 + tot a) (1 + tot b)) a b

/-- Coefficient of `q 2 ^ 2`, left side. -/
noncomputable def coeffLeft_39 (a b : Fin 4 → ℝ) : ℝ := cw_3 a b * cz_3 a b

/-- Right side. -/
noncomputable def coeffRight_39 (a b : Fin 4 → ℝ) : ℝ := mv (twoLeavesMonos_30 (1 + tot a) (1 + tot b)) a b + mv (twoLeavesMonos_33 (1 + tot a) (1
      + tot b)) a b + mv (twoLeavesMonos_42 (1 + tot a) (1 + tot b)) a b

/-- Coefficient of `q 2 * q 3`, left side. -/
noncomputable def coeffLeft_40 (a b : Fin 4 → ℝ) : ℝ := cw_3 a b * cz_4 a b + cw_4 a b * cz_3 a b - cr_10 a b * cn_0 a b

/-- Right side. -/
noncomputable def coeffRight_40 (a b : Fin 4 → ℝ) : ℝ := 2 * mv (twoLeavesMonos_30 (1 + tot a) (1 + tot b)) a b + mv (twoLeavesMonos_33 (1 + tot a)
      (1 + tot b)) a b + mv (twoLeavesMonos_34 (1 + tot a) (1 + tot b)) a b + mv (twoLeavesMonos_43 (1 + tot a) (1 + tot b)) a b

/-- Coefficient of `q 2`, left side. -/
noncomputable def coeffLeft_41 (a b : Fin 4 → ℝ) : ℝ := cw_3 a b * cz_0 a b + cz_3 a b * cw_0 a b - cr_3 a b * cn_0 a b

/-- Right side. -/
noncomputable def coeffRight_41 (a b : Fin 4 → ℝ) : ℝ := - 2 * (1 + tot a) * mv (twoLeavesMonos_30 (1 + tot a) (1 + tot b)) a b - (1 +
      tot a) * mv (twoLeavesMonos_33 (1 + tot a) (1 + tot b)) a b - 2 * (1 + tot b) * mv (twoLeavesMonos_30 (1 + tot a) (1 + tot b)) a b -
      (1 + tot b) * mv (twoLeavesMonos_33 (1 + tot a) (1 + tot b)) a b + 2 * mv (twoLeavesMonos_30 (1 + tot a) (1 + tot b)) a b + mv (twoLeavesMonos_33
      (1 + tot a) (1 + tot b)) a b + mv (twoLeavesMonos_42 (1 + tot a) (1 + tot b)) a b

/-- Coefficient of `q 3 ^ 2`, left side. -/
noncomputable def coeffLeft_42 (a b : Fin 4 → ℝ) : ℝ := cw_4 a b * cz_4 a b

/-- Right side. -/
noncomputable def coeffRight_42 (a b : Fin 4 → ℝ) : ℝ := mv (twoLeavesMonos_30 (1 + tot a) (1 + tot b)) a b + mv (twoLeavesMonos_34 (1 + tot a) (1
      + tot b)) a b + mv (twoLeavesMonos_44 (1 + tot a) (1 + tot b)) a b

/-- Coefficient of `q 3`, left side. -/
noncomputable def coeffLeft_43 (a b : Fin 4 → ℝ) : ℝ := cw_4 a b * cz_0 a b + cz_4 a b * cw_0 a b - cr_4 a b * cn_0 a b

/-- Right side. -/
noncomputable def coeffRight_43 (a b : Fin 4 → ℝ) : ℝ := - 2 * (1 + tot a) * mv (twoLeavesMonos_30 (1 + tot a) (1 + tot b)) a b - (1 +
      tot a) * mv (twoLeavesMonos_34 (1 + tot a) (1 + tot b)) a b - 2 * (1 + tot b) * mv (twoLeavesMonos_30 (1 + tot a) (1 + tot b)) a b -
      (1 + tot b) * mv (twoLeavesMonos_34 (1 + tot a) (1 + tot b)) a b + 2 * mv (twoLeavesMonos_30 (1 + tot a) (1 + tot b)) a b + mv (twoLeavesMonos_34
      (1 + tot a) (1 + tot b)) a b + mv (twoLeavesMonos_44 (1 + tot a) (1 + tot b)) a b

/-- Coefficient of `1`, left side. -/
noncomputable def coeffLeft_44 (a b : Fin 4 → ℝ) : ℝ := cw_0 a b * cz_0 a b - cn_0 a b * cr_0 a b

/-- Right side. -/
noncomputable def coeffRight_44 (a b : Fin 4 → ℝ) : ℝ := (1 + tot a) ^ 2 * mv (twoLeavesMonos_30 (1 + tot a) (1 + tot b)) a b + 2 * (1
      + tot a) * (1 + tot b) * mv (twoLeavesMonos_30 (1 + tot a) (1 + tot b)) a b - 2 * (1 + tot a) * mv (twoLeavesMonos_30 (1 + tot a) (1
      + tot b)) a b + (1 + tot b) ^ 2 * mv (twoLeavesMonos_30 (1 + tot a) (1 + tot b)) a b - 2 * (1 + tot b) * mv (twoLeavesMonos_30 (1 +
      tot a) (1 + tot b)) a b + mv (twoLeavesMonos_30 (1 + tot a) (1 + tot b)) a b

end Stars
