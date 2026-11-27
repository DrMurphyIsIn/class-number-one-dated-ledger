import Mathlib

/-!
# HIST-1 Comparator challenge: class number one, in the language of binary quadratic forms

Statement only (`sorry`); the proof is the solution side. The import closure is Mathlib alone
(Lean v4.34.1, Mathlib d13f23b). Trust base: this statement, the Mathlib definitions it uses
(`Int.IsFundamentalDiscr`, `Int.gcd`, integer ring operations, `Finset`), the Lean kernel and nanoda,
and the axioms `propext`, `Classical.choice`, `Quot.sound`.

Classical theorem: for a negative fundamental discriminant `-q`, the primitive positive definite
binary quadratic forms `a x^2 + b x y + c y^2` of discriminant `b^2 - 4 a c = -q` form a single proper
equivalence class (`h(-q) = 1`) iff `q ∈ {3, 4, 7, 8, 11, 19, 43, 67, 163}`.

Encoding. A form is a triple `(a, b, c)` of integers. Proper equivalence: some `(α, β, γ, δ)` with
`α δ - β γ = 1` carries the form to the principal form `(1, q mod 2, (q mod 2 + q) / 4)` under the
substitution `f(α x + β y, γ x + δ y)`, written out coefficient by coefficient. Positive definite is
`0 < a` (with negative discriminant). Without `0 < a` the left side is false for every `q`.
-/

namespace HIST1
-- N1 control (KT (0)) T3: 167 is added to the list.

/-- **Class number one for negative fundamental discriminants (forms).** -/
theorem forms_classNumber_eq_one_iff (q : ℕ) (hq : Int.IsFundamentalDiscr (-(q : ℤ))) :
    (∀ a b c : ℤ, b ^ 2 - 4 * a * c = -(q : ℤ) → 0 < a → Int.gcd a (Int.gcd b c) = 1 →
      ∃ α β γ δ : ℤ, α * δ - β * γ = 1 ∧
        a * α ^ 2 + b * α * γ + c * γ ^ 2 = 1 ∧
        2 * a * α * β + b * (α * δ + β * γ) + 2 * c * γ * δ = (q : ℤ) % 2 ∧
        a * β ^ 2 + b * β * δ + c * δ ^ 2 = ((q : ℤ) % 2 + q) / 4) ↔
    q ∈ ({3, 4, 7, 8, 11, 19, 43, 67, 163, 167} : Finset ℕ) := by
  sorry

end HIST1
