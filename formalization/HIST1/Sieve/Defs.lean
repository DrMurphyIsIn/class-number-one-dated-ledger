import ELEM.Defs
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-!
# HIST1.Sieve.Defs: the residue test of the finite range (proof v2 §9.1-9.2)

The finite part of HIST-1 (proof v2 §9, H9). For `q ≡ 3 (mod 4)` and an odd prime `l`, §9.1 shows that `l` is
non-inert iff `-q` is a square mod `l`, `0` included. The sieve of §9.2 tests, for each candidate `q ≡ 3 (mod 8)`,
`11 ≤ q < Q0`, and each listed odd prime `l` with `4 l < q`, whether `-q mod l` is `0` or a nonzero square mod `l`,
and rejects `q` if so.

This module states that test over `ℕ` (`Rejects l q`: `l ∣ c² + q` for some `c < l`; `c = 0` is the case `l ∣ q`),
the decidable sieve verdict `SieveOK` that the generated chunks check by `decide +kernel`, and proves §9.1 by hand:
`Rejects l q ↔ ¬ ELEM.IsInert (ELEM.cq q) l` (`rejects_iff_not_isInert`), with `IsInert` the vendored `ELEM.Defs`
definition used by `HIST1.Hyp`.

The residue sieve is van Dijk's finite step (2610.00568v1) with the sieve primes credited there to Kyle Pratt;
the statement and the proofs here are ours, written after ELEM's `ELEM.Sieve.Defs` (credited) with the test in the
residue form of proof v2 §9.1.
-/

set_option autoImplicit false

namespace HIST1.Sieve

/-- The test of proof v2 §9.2 at `l`: `-q mod l` is `0` or a nonzero square mod `l`, written over `ℕ` as
`l ∣ c² + q` for some `c < l`. -/
def Rejects (l q : ℕ) : Prop := ∃ c, c < l ∧ (c * c + q) % l = 0

instance (l q : ℕ) : Decidable (Rejects l q) :=
  inferInstanceAs (Decidable (∃ c, c < l ∧ (c * c + q) % l = 0))

/-- Some prime `l` of the list `P` with `4 l < q` rejects `q`. -/
def SieveHit (P : List ℕ) (q : ℕ) : Prop := ∃ l ∈ P, 4 * l < q ∧ Rejects l q

instance (P : List ℕ) (q : ℕ) : Decidable (SieveHit P q) :=
  inferInstanceAs (Decidable (∃ l ∈ P, 4 * l < q ∧ Rejects l q))

/-- The sieve's verdict on `q`: `q` is listed in `S` (a survivor), or some prime of `P` rejects it. -/
def SieveOK (S P : List ℕ) (q : ℕ) : Prop := q ∈ S ∨ SieveHit P q

instance (S P : List ℕ) (q : ℕ) : Decidable (SieveOK S P q) :=
  inferInstanceAs (Decidable (q ∈ S ∨ SieveHit P q))

/-- **Proof v2 §9.1.** For `q ≡ 3 (mod 4)` and an odd prime `l`, `l` is not inert for `c = (q + 1)/4` (the
polynomial `X² - X + c` has a root mod `l`) iff `-q` is a square mod `l`, `0` included. With `x = 2 r - 1`,
`x² + q = 4 (r² - r + c)`, and `2` is a unit mod `l`. -/
theorem rejects_iff_not_isInert {l q : ℕ} (hl : l.Prime) (hl2 : l ≠ 2) (hq : q % 4 = 3) :
    Rejects l q ↔ ¬ ELEM.IsInert (ELEM.cq q) l := by
  have : Fact l.Prime := ⟨hl⟩
  have hc : ((ELEM.cq q : ℕ) : ZMod l) * 4 = (q : ZMod l) + 1 := by
    have h : ELEM.cq q * 4 = q + 1 := by unfold ELEM.cq; omega
    exact_mod_cast congrArg (Nat.cast : ℕ → ZMod l) h
  have h2 : (2 : ZMod l) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod l) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h'
    exact hl2 ((Nat.prime_dvd_prime_iff_eq hl Nat.prime_two).1 h')
  have h4 : (4 : ZMod l) ≠ 0 := by
    have : (4 : ZMod l) = 2 * 2 := by norm_num
    rw [this]
    exact mul_ne_zero h2 h2
  unfold ELEM.IsInert
  simp only [not_forall, not_not]
  constructor
  · rintro ⟨c, -, hc0⟩
    have hx : (c : ZMod l) * c + q = 0 := by
      have h : ((c * c + q : ℕ) : ZMod l) = 0 :=
        (ZMod.natCast_eq_zero_iff _ _).2 (Nat.dvd_of_mod_eq_zero hc0)
      push_cast at h
      exact h
    refine ⟨((c : ZMod l) + 1) * (2 : ZMod l)⁻¹, ?_⟩
    have hr : 2 * (((c : ZMod l) + 1) * (2 : ZMod l)⁻¹) = (c : ZMod l) + 1 := by
      field_simp
    apply mul_left_cancel₀ h4
    linear_combination
      (2 * (((c : ZMod l) + 1) * (2 : ZMod l)⁻¹) + (c : ZMod l) - 1) * hr + hx + hc
  · rintro ⟨r, hr⟩
    refine ⟨(2 * r - 1).val, ZMod.val_lt _, ?_⟩
    apply Nat.mod_eq_zero_of_dvd
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rw [ZMod.natCast_zmod_val]
    linear_combination 4 * hr - hc

end HIST1.Sieve
