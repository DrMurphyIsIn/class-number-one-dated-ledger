import ELEM.Defs

/-!
# HIST1.Matrix.Defs: van Dijk's square derivative matrix (proof §5, "Matrix")

The matrix of van Dijk's paper (hexagon 2610.00568v1, p. 2), fixed by the plan as the square `p S × p S` matrix.
Over `OK c = ℤ[ω]` (the vendored `ELEM.Defs`, with `c = cq q`), for `p` points `z : Fin p → OK c` and `S` orders:

* rows are the pairs `(r, s)` with `r < p`, `s < S` (the monomial `x^r y^s`);
* columns are the pairs `(i, j)` with `i < p`, `j < S` (the point `z_i` and the derivative order `j`);
  the column `(i, j)` here is the column `(i + 1, j)` of proof §5, whose points are numbered from `1`;
* the entry is `∂_x^j (x^r y^s)` at `(x, y) = (z_i, z̄_i)`, that is `(r)_j z_i^(r-j) z̄_i^s`, with the falling
  factorial `(r)_j = Nat.descFactorial r j`, which is `0` for `j > r` (so the truncated `r - j` is harmless).

`Δ = det A` and `D = Δ Δ̄ = N(Δ)`, an integer (Mathlib's `QuadraticAlgebra.norm`).
Both index types are `Fin p × Fin S`, so the matrix is square by its type and `Matrix.det` applies directly.
The shape of the entry follows `ELEM.M` (ELEM.Defs) and `ELEM.derivMatrix` (ELEM Nonvanishing/Hermite.lean), credited.
-/

set_option autoImplicit false

open QuadraticAlgebra

namespace HIST1.VD

/-- `S = ⌊p/40⌋` (proof §5, Setting). -/
def Sof (p : ℕ) : ℕ := p / 40

/-- **van Dijk's square derivative matrix** (proof §5): rows `(r, s)`, columns `(i, j)`, entry
`(r)_j z_i^(r-j) z̄_i^s`. -/
def vdMatrix {c : ℕ} (p S : ℕ) (z : Fin p → ELEM.OK c) :
    Matrix (Fin p × Fin S) (Fin p × Fin S) (ELEM.OK c) :=
  fun rs ij => (((rs.1 : ℕ).descFactorial (ij.2 : ℕ) : ℕ) : ELEM.OK c) * z ij.1 ^ ((rs.1 : ℕ) - ij.2) *
    star (z ij.1) ^ (rs.2 : ℕ)

/-- `Δ = det A` (proof §5). -/
def vdDelta {c : ℕ} (p S : ℕ) (z : Fin p → ELEM.OK c) : ELEM.OK c := (vdMatrix p S z).det

/-- `D = Δ Δ̄ = N(Δ) ∈ ℤ` (proof §5). -/
def vdD {c : ℕ} (p S : ℕ) (z : Fin p → ELEM.OK c) : ℤ := QuadraticAlgebra.norm (vdDelta p S z)

end HIST1.VD
