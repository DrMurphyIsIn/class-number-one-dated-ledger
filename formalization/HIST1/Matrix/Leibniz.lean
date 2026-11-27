import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.Complex.Basic

/-!
# HIST1.Matrix.Leibniz: the Leibniz bound with row and column weights (proof §6.2)

If every entry of a square complex matrix satisfies `‖A i j‖ ≤ b i * c j` (so `b i * c j ≥ 0`), then
`‖det A‖ ≤ (card n)! * ∏ b * ∏ c`: in the Leibniz expansion (S2a) each term meets every row and every column once, and
there are `(card n)!` terms. Proof §6.2 uses it with `b (r, s) = B^(r+s)` and `c (i, j) = (p/B)^j`, the form of the entry
bound `p^j B^(r+s-j)`.

The argument is that of the vendored `ELEM.Size.norm_det_le_factorial_mul_prod` (ELEM/Size/Leibniz.lean, rows only),
extended here by a column weight, and credited.
-/

set_option autoImplicit false

open Matrix Equiv Finset

namespace HIST1.VD

/-- **Leibniz bound with row and column weights.** -/
theorem norm_det_le_factorial_mul_prod_mul_prod {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (b c : n → ℝ) (h : ∀ i j, ‖A i j‖ ≤ b i * c j) :
    ‖A.det‖ ≤ ((Fintype.card n).factorial : ℝ) * (∏ i, b i) * ∏ j, c j := by
  calc ‖A.det‖ = ‖∑ σ : Perm n, Perm.sign σ • ∏ i, A (σ i) i‖ := by rw [det_apply]
    _ ≤ ∑ σ : Perm n, ‖Perm.sign σ • ∏ i, A (σ i) i‖ := norm_sum_le _ _
    _ = ∑ σ : Perm n, ∏ i, ‖A (σ i) i‖ := by
        refine sum_congr rfl fun σ _ => ?_
        rcases Int.units_eq_one_or (Perm.sign σ) with h | h <;> simp [h, norm_prod]
    _ ≤ ∑ σ : Perm n, ∏ i, (b (σ i) * c i) := by
        gcongr with σ _ i _
        exact h (σ i) i
    _ = ∑ _σ : Perm n, (∏ i, b i) * ∏ j, c j := by
        refine sum_congr rfl fun σ _ => ?_
        rw [Finset.prod_mul_distrib, Equiv.prod_comp σ b]
    _ = ((Fintype.card n).factorial : ℝ) * (∏ i, b i) * ∏ j, c j := by
        simp [Fintype.card_perm, mul_assoc]

end HIST1.VD
