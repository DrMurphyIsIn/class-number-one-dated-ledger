import HIST1.Main
import HIST1.Forms.LagrangeEquiv

/-!
# HIST1.Forms.Lagrange: the class-number-one theorem under Lagrange's equivalence (BRIEF O11)

Outside the Comparator surface. The corollary of `HIST1.forms_classNumber_eq_one_iff` in which a triple may be carried
to the principal triple by a substitution of determinant `+1` or `-1` (Lagrange's equivalence; ledger S1). It follows
from the main theorem and the improper automorph `(x, y) ↦ (x + (q % 2) y, -y)` of the principal triple
(`HIST1.Forms.oneClass_iff_lagrangeOneClass`; proof v3.2, proof.md eeb7fdaf, §1 Remark).
-/

set_option autoImplicit false

namespace HIST1

/-- **Class number one for negative fundamental discriminants (forms, Lagrange's equivalence).** -/
theorem forms_classNumber_eq_one_iff_lagrange (q : ℕ) (hq : Int.IsFundamentalDiscr (-(q : ℤ))) :
    (∀ a b c : ℤ, b ^ 2 - 4 * a * c = -(q : ℤ) → 0 < a → Int.gcd a (Int.gcd b c) = 1 →
      ∃ α β γ δ : ℤ, (α * δ - β * γ = 1 ∨ α * δ - β * γ = -1) ∧
        a * α ^ 2 + b * α * γ + c * γ ^ 2 = 1 ∧
        2 * a * α * β + b * (α * δ + β * γ) + 2 * c * γ * δ = (q : ℤ) % 2 ∧
        a * β ^ 2 + b * β * δ + c * δ ^ 2 = ((q : ℤ) % 2 + q) / 4) ↔
    q ∈ ({3, 4, 7, 8, 11, 19, 43, 67, 163} : Finset ℕ) :=
  (Forms.oneClass_iff_lagrangeOneClass q).symm.trans (forms_classNumber_eq_one_iff q hq)

end HIST1
