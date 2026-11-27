import Lake

open System Lake DSL

/-!
Class number one for negative fundamental discriminants, in the language of binary quadratic forms.

Mathlib is required directly at the pin (Lean v4.34.1, Mathlib d13f23b).
-/

package HIST1 where
  version := v!"0.1.0"
  leanOptions := #[⟨`autoImplicit, false⟩]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "d13f23b723b8a846827a245b89c10fc7d3f11612"

/-- The challenge side: the statement of HIST1.forms_classNumber_eq_one_iff with sorry. -/
lean_lib HIST1Challenges where
  globs := #[`HIST1Challenges.FormsClassNumberOne]

/-- Modules of an earlier development, kept in the tree; the proof does not import them. -/
lean_lib CN1 where
  globs := #[`CN1.Foundations.+, `CN1.Finite.+]

/-- Modules of an earlier development; the proof imports ELEM.Defs only. -/
lean_lib ELEMVendored where
  roots := #[`ELEM.Defs, `ELEM.Frobenius, `ELEM.Size.Leibniz]

/-- The proof, and one module (HIST1.H4H3) that the proof does not import. -/
@[default_target]
lean_lib HIST1 where
  globs := #[`HIST1.+]

/-- Non-vacuity checks; outside lean_lib HIST1 and never imported by it. -/
lean_lib HIST1NonVacuity where
  globs := #[`HIST1NonVacuity.+]

/-- Negative controls, meant to be rejected: three changed statements and a proof routed through a postulated
bound. Outside lean_lib HIST1; never imported by it. -/
lean_lib HIST1NegControls where
  globs := #[`HIST1NegControls.+]
