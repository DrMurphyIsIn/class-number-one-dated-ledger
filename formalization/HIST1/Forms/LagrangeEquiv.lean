import HIST1.Forms.Basic

/-!
# HIST1.Forms.LagrangeEquiv: proper and Lagrange one-class statements agree

Transcribes the Remark at the end of proof v3.2 (proof.md eeb7fdaf) §1 (H1; ledger S1, S1a): the principal triple
`(1, t, c₀)`, `t = q % 2`, has the improper automorph `(x, y) ↦ (x + t y, -y)` (determinant `-1`), so a substitution
of determinant `-1` carrying a triple to the principal one, followed by this automorph, is one of determinant `+1`
doing the same. Hence "every triple is carried to the principal one with `αδ - βγ = ±1`" (Lagrange's equivalence)
and "... with `αδ - βγ = 1`" (`OneClass`) are the same statement. Only the one-class case is used.

Used by `HIST1.Forms.Lagrange` (BRIEF O11), which is outside the Comparator surface.
-/

set_option autoImplicit false

namespace HIST1.Forms

/-- The left side of `HIST1.forms_classNumber_eq_one_iff_lagrange` (BRIEF O11): as `OneClass q`, with
`αδ - βγ = ±1`. -/
def LagrangeOneClass (q : ℕ) : Prop :=
  ∀ a b c : ℤ, b ^ 2 - 4 * a * c = -(q : ℤ) → 0 < a → Int.gcd a (Int.gcd b c) = 1 →
    ∃ α β γ δ : ℤ, (α * δ - β * γ = 1 ∨ α * δ - β * γ = -1) ∧
      a * α ^ 2 + b * α * γ + c * γ ^ 2 = 1 ∧
      2 * a * α * β + b * (α * δ + β * γ) + 2 * c * γ * δ = (q : ℤ) % 2 ∧
      a * β ^ 2 + b * β * δ + c * δ ^ 2 = ((q : ℤ) % 2 + q) / 4

/-- **The improper automorph (§1 Remark).** One class under proper equivalence is one class under Lagrange's
equivalence: compose a determinant `-1` substitution with `(x, y) ↦ (x + (q % 2) y, -y)`. -/
theorem oneClass_iff_lagrangeOneClass (q : ℕ) : OneClass q ↔ LagrangeOneClass q := by
  constructor
  · intro h a b c hd ha hg
    obtain ⟨α, β, γ, δ, hdet, h1, h2, h3⟩ := h a b c hd ha hg
    exact ⟨α, β, γ, δ, Or.inl hdet, h1, h2, h3⟩
  · intro h a b c hd ha hg
    obtain ⟨α, β, γ, δ, hdet | hdet, h1, h2, h3⟩ := h a b c hd ha hg
    · exact ⟨α, β, γ, δ, hdet, h1, h2, h3⟩
    · refine ⟨α, α * ((q : ℤ) % 2) - β, γ, γ * ((q : ℤ) % 2) - δ, ?_, h1, ?_, ?_⟩
      · linear_combination -hdet
      · linear_combination 2 * ((q : ℤ) % 2) * h1 - h2
      · linear_combination ((q : ℤ) % 2) ^ 2 * h1 - ((q : ℤ) % 2) * h2 + h3

end HIST1.Forms
