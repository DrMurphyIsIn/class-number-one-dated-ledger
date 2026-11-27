import Mathlib.LinearAlgebra.Matrix.Block

/-!
# HIST1.Matrix.RowOps: two determinant facts for the row operations of proof §7.1

* `det_eq_one_of_fst_unitriangular`: a matrix over `Fin p × Fin S` with unit diagonal, zero off the diagonal unless the
  column's first coordinate is strictly below the row's, has determinant `1` (proof §7.1: adding to row `(r, s)` multiples
  of rows with strictly smaller `r` leaves `Δ` unchanged, S2b);
* `pow_sum_dvd_det`: if every entry of row `i` is divisible by `x ^ e i`, then `x ^ ∑ e ∣ det` (S2b, multilinearity).

Both are ELEM's (ELEM/Divisibility/Det.lean, from its E3a probe), re-proved here under `HIST1.VD` and credited; ELEM's
module is not vendored.
-/

set_option autoImplicit false

open Matrix

namespace HIST1.VD

/-- A matrix over `Fin p × Fin S` with unit diagonal whose off-diagonal entries vanish unless the column's first
coordinate is strictly below the row's has determinant `1`. -/
theorem det_eq_one_of_fst_unitriangular {K : Type*} [CommRing K] {p S : ℕ}
    (U : Matrix (Fin p × Fin S) (Fin p × Fin S) K) (hdiag : ∀ i, U i i = 1)
    (hlow : ∀ i j, i ≠ j → ¬ (j.1 < i.1) → U i j = 0) : U.det = 1 := by
  classical
  let e : Fin p × Fin S ≃ Lex (Fin p × Fin S) := toLex
  rw [← det_reindex_self e U]
  have htri : (reindex e e U).IsLowerTriangular := by
    intro i j hij
    have hij' : i < j := hij
    simp only [reindex_apply, submatrix_apply]
    apply hlow
    · intro h
      exact (ne_of_lt hij') (e.symm.injective h)
    · intro h
      have h1 : (ofLex j).1 < (ofLex i).1 := h
      rcases Prod.Lex.lt_iff.mp hij' with h2 | ⟨h2, -⟩
      · exact absurd (h1.trans h2) (lt_irrefl _)
      · exact absurd (h2 ▸ h1) (lt_irrefl _)
  rw [det_of_isLowerTriangular _ htri]
  refine Finset.prod_eq_one fun i _ => ?_
  simp only [reindex_apply, submatrix_apply]
  exact hdiag _

/-- **Row divisibility.** If every entry of row `i` is divisible by `x ^ e i`, then `x ^ ∑ᵢ e i ∣ det A`. -/
theorem pow_sum_dvd_det {K : Type*} [CommRing K] {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix m m K) (x : K) (e : m → ℕ) (h : ∀ i j, x ^ e i ∣ A i j) :
    x ^ (∑ i, e i) ∣ A.det := by
  rw [det_apply]
  refine Finset.dvd_sum fun σ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul]
  apply Dvd.dvd.mul_left
  rw [← Equiv.sum_comp σ e, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_dvd_prod_of_dvd _ _ fun i _ => h (σ i) i

end HIST1.VD
