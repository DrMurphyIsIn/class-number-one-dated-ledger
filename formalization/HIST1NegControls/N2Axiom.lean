import HIST1.Forms.ToHyp
import HIST1.Forms.Converse
import HIST1.Sieve.OfHyp

/-!
# NEGATIVE CONTROL (P4 N2, KT-HIST1 v1 (2)): a "proof" routed through a postulated core bound

This module does NOT import `HIST1.Main` or `HIST1.Glue`. It re-states `HIST1.forms_classNumber_eq_one_iff`
(the statement of HIST1.Main 17f8165a l.27-33, copied by script) and "proves" it as HIST1.Main does, with
`HIST1.Glue.lt_Q0_of_hyp` replaced by the postulate `HIST1NegControls.postulated_lt_Q0`. The finite side is the
real sieve. The postulate is an `axiom`, so the Lean kernel accepts the file; Comparator and the closure audit
MUST reject it, because `HIST1NegControls.postulated_lt_Q0` is not a permitted axiom. Lives in lean_lib
HIST1NegControls, never imported by lean_lib HIST1. Follows ELEMNegControls/FakeBound fc67110c.
-/

set_option autoImplicit false

/-- The core bound, postulated (not proved here). Negative control only. -/
axiom HIST1NegControls.postulated_lt_Q0 {q : ℕ} (hH : HIST1.Hyp q) (h11 : 11 ≤ q) : q < 32381

namespace HIST1

/-- **Class number one for negative fundamental discriminants (forms).** -/
theorem forms_classNumber_eq_one_iff (q : ℕ) (hq : Int.IsFundamentalDiscr (-(q : ℤ))) :
    (∀ a b c : ℤ, b ^ 2 - 4 * a * c = -(q : ℤ) → 0 < a → Int.gcd a (Int.gcd b c) = 1 →
      ∃ α β γ δ : ℤ, α * δ - β * γ = 1 ∧
        a * α ^ 2 + b * α * γ + c * γ ^ 2 = 1 ∧
        2 * a * α * β + b * (α * δ + β * γ) + 2 * c * γ * δ = (q : ℤ) % 2 ∧
        a * β ^ 2 + b * β * δ + c * δ ^ 2 = ((q : ℤ) % 2 + q) / 4) ↔
    q ∈ ({3, 4, 7, 8, 11, 19, 43, 67, 163} : Finset ℕ) := by
  change Forms.OneClass q ↔ _
  refine ⟨fun h => ?_, Forms.oneClass_of_mem_nine⟩
  rcases le_or_gt q 8 with h8 | h8
  · exact Forms.mem_nine_of_le_eight hq h8
  · have hH := Forms.hyp_of_oneClass hq h8 h
    have h11 : 11 ≤ q := by have := hH.mod_eight; omega
    rcases lt_or_ge q 32381 with hlt | hge
    · have := Sieve.mem_survivors_of_hyp hH h11 hlt
      simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
      omega
    · exact absurd (HIST1NegControls.postulated_lt_Q0 hH h11) (by omega)

end HIST1
