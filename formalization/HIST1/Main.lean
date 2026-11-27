import HIST1.Glue
import HIST1.Forms.ToHyp
import HIST1.Forms.Converse
import HIST1.Sieve.OfHyp

/-!
# HIST1.Main: class number one for negative fundamental discriminants, in the language of forms (proof v3.2, §10)

The solution side of the Comparator challenge `HIST1Challenges.FormsClassNumberOne` (statement copied byte for byte;
the challenge module is never imported). Proof v3.2 §10: let `-q` be fundamental with one proper class. If `q ≤ 8`,
`q ∈ {3, 4, 7, 8}` (`HIST1.Forms.mem_nine_of_le_eight`). If `q > 8`, H1 gives `HIST1.Hyp q`
(`HIST1.Forms.hyp_of_oneClass`; the two p = 2 lemmas act inside it for every `q > 8`, KT (5a)). Then one `lt_or_ge` at
`Q0 = 32381` splits the same `q`: below, the sieve (`HIST1.Sieve.mem_survivors_of_hyp`, H9) puts `q` among
`11, 19, 43, 67, 163`; at or above, the core (`HIST1.Glue.lt_Q0_of_hyp`, H2-H8) is contradicted. The converse is the
Lagrange reduction for the nine (`HIST1.Forms.oneClass_of_mem_nine`, §9.3).

The argument is van Dijk's (hexagon:2610.00568v1), with H4 and the finite range Q0 of proof v3.2 in place of his
central-binomial step; parts of the lattice-count and divisibility arguments are re-proved from ELEM and CN-1 (credited
in the modules concerned).
-/

set_option autoImplicit false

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
    · exact absurd (Glue.lt_Q0_of_hyp hH h11) (by omega)

end HIST1
