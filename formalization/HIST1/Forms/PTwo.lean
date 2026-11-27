import HIST1.Forms.Basic
import Mathlib.NumberTheory.FundamentalDiscriminant

/-!
# HIST1.Forms.PTwo: the two p = 2 lemmas (KT-HIST1 v1 (5a))

Transcribes proof v3.2 (proof.md eeb7fdaf) §1 (H1) Step 3, in the form KT (5a) asks for: the cases `q ≡ 0 (mod 4)`
and `q ≡ 7 (mod 8)` are closed for every `q > 8` by exhibiting a primitive form `(2, b, c)` of discriminant `-q`;
under `OneClass q` the prime `2` would be a value of the principal form, so `q ≤ 8`. Nothing here depends on `Q0`,
so the glue applies both lemmas before its single `lt_or_ge` split, and they hold on both sides of it.

* `q = 4 m`, `m ≡ 1 (mod 4)`: the form `(2, 2, (m + 1) / 2)`, with `(m + 1) / 2` odd;
* `q = 4 m`, `m ≡ 2 (mod 4)`: the form `(2, 0, m / 2)`, with `m / 2` odd;
* `q ≡ 7 (mod 8)`: the form `(2, 1, (q + 1) / 8)`.

That `m = q / 4 ≡ 1, 2 (mod 4)` is the second clause of Mathlib's `Int.IsFundamentalDiscr` (definition at the pin).
-/

set_option autoImplicit false

namespace HIST1.Forms

/-- For `-q` fundamental, `q ≡ 0, 3 (mod 4)`. -/
theorem mod_four_of_isFundamentalDiscr {q : ℕ} (hq : Int.IsFundamentalDiscr (-(q : ℤ))) :
    q % 4 = 0 ∨ q % 4 = 3 := by
  have := hq.emod_four_eq_zero_or_one
  omega

/-- **p = 2 lemma for `4 ∣ q`** (H1 Step 3, first half). For `-q` fundamental with `4 ∣ q` and `q > 8`, the forms
of discriminant `-q` are not all properly equivalent to the principal form. -/
theorem not_oneClass_of_four_dvd {q : ℕ} (hq : Int.IsFundamentalDiscr (-(q : ℤ))) (h8 : 8 < q)
    (h4 : q % 4 = 0) : ¬ OneClass q := by
  intro h
  have hm : q / 4 % 4 = 1 ∨ q / 4 % 4 = 2 := by
    have := hq.2.1 (-((q / 4 : ℕ) : ℤ)) (by omega)
    omega
  have hq' : q % 4 = 0 ∨ q % 4 = 3 := Or.inl h4
  rcases hm with hm | hm
  · -- the form (2, 2, (m + 1) / 2)
    have hle := le_four_mul_of_oneClass hq' h Nat.prime_two (b := 2) (c := (((q / 4 : ℕ) : ℤ) + 1) / 2)
      (by push_cast; omega)
      (gcd_eq_one_of_prime Nat.prime_two (by push_cast; omega))
    push_cast at hle
    omega
  · -- the form (2, 0, m / 2)
    have hle := le_four_mul_of_oneClass hq' h Nat.prime_two (b := 0) (c := ((q / 4 : ℕ) : ℤ) / 2)
      (by push_cast; omega)
      (gcd_eq_one_of_prime Nat.prime_two (by push_cast; omega))
    push_cast at hle
    omega

/-- **p = 2 lemma for `q ≡ 7 (mod 8)`** (H1 Step 3, second half). For `q ≡ 7 (mod 8)` and `q > 8`, the forms of
discriminant `-q` are not all properly equivalent to the principal form. -/
theorem not_oneClass_of_mod_eight_eq_seven {q : ℕ} (h8 : 8 < q) (h7 : q % 8 = 7) : ¬ OneClass q := by
  intro h
  -- the form (2, 1, (q + 1) / 8)
  have hle := le_four_mul_of_oneClass (Or.inr (by omega)) h Nat.prime_two (b := 1) (c := ((q : ℤ) + 1) / 8)
    (by push_cast; omega)
    (gcd_eq_one_of_prime Nat.prime_two (by rintro ⟨h1, -⟩; norm_num at h1))
  push_cast at hle
  omega

/-- For `-q` fundamental, `q > 8` and `OneClass q`: `q ≡ 3 (mod 8)` (H1 Step 3). -/
theorem mod_eight_eq_three_of_oneClass {q : ℕ} (hq : Int.IsFundamentalDiscr (-(q : ℤ))) (h8 : 8 < q)
    (h : OneClass q) : q % 8 = 3 := by
  rcases mod_four_of_isFundamentalDiscr hq with h4 | h4
  · exact absurd h (not_oneClass_of_four_dvd hq h8 h4)
  · have h7 : q % 8 ≠ 7 := fun h7 => not_oneClass_of_mod_eight_eq_seven h8 h7 h
    omega

end HIST1.Forms
