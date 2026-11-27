import HIST1.Sieve.Range
import HIST1.Sieve.Iff
import Mathlib.Tactic.NormNum.Prime

/-!
# HIST1.Sieve.Main: H9, the finite range below `Q0 = 32381` (proof v2 §9.1-9.2)

For `q ≡ 3 (mod 8)` with `11 ≤ q < 32381`, if every odd prime `l` with `4 l < q` is inert for `c = (q + 1)/4`
(`ELEM.IsInert (ELEM.cq q) l`, the sense of `HIST1.Hyp`), then `q` is one of `11, 19, 43, 67, 163`.

Proof: the generated chunks (`HIST1.Sieve.Range.sieveOK_of_range`) give, for each such `q`, membership in the
survivor list or a prime `l` of `witnessPrimes` with `4 l < q` that rejects `q`; every listed prime is odd and prime,
and by proof v2 §9.1 (`rejects_iff_nonInert`) a rejecting `l` is not inert, against the hypothesis.

Credits: the finite step is van Dijk's (2610.00568v1); the module layout follows ELEM's `ELEM.Sieve`.
-/

set_option autoImplicit false

namespace HIST1.Sieve

/-- Every prime of the sieve's list is an odd prime. -/
theorem prime_of_mem_witnessPrimes {l : ℕ} (hl : l ∈ witnessPrimes) : l.Prime ∧ l ≠ 2 := by
  simp only [witnessPrimes, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

/-- **H9 (proof v2 §9.2), the finite range.** For `q ≡ 3 (mod 8)`, `11 ≤ q < 32381`, if every odd prime `l` with
`4 l < q` is inert for `ELEM.cq q`, then `q ∈ {11, 19, 43, 67, 163}`. -/
theorem mem_survivors_of_inert (q : ℕ) (h8 : q % 8 = 3) (h11 : 11 ≤ q) (hQ : q < 32381)
    (hinert : ∀ l : ℕ, l.Prime → l ≠ 2 → 4 * l < q → ELEM.IsInert (ELEM.cq q) l) :
    q ∈ ({11, 19, 43, 67, 163} : Finset ℕ) := by
  rcases sieveOK_of_range q h11 hQ h8 with hs | ⟨l, hlP, hlq, hrej⟩
  · simp only [survivors, List.mem_cons, List.not_mem_nil, or_false] at hs
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact hs
  · obtain ⟨hp, hl2⟩ := prime_of_mem_witnessPrimes hlP
    exact absurd (hinert l hp hl2 hlq) ((rejects_iff_nonInert hp hl2 (by omega)).1 hrej)

end HIST1.Sieve
