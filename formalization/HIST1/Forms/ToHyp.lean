import HIST1.Hyp
import HIST1.Forms.PTwo

/-!
# HIST1.Forms.ToHyp: one proper class gives `HIST1.Hyp q` (H1)

Transcribes proof v3.2 (proof.md eeb7fdaf) §1 (H1), Steps 1-4 and the Conclusion, and the first two sentences of §10
(Glue). Step 2 is van Dijk's (hexagon:2610.00568v1, p. 1, (1)); the rest is our own expression of the classical
argument. Inertness is `ELEM.IsInert (ELEM.cq q) p` of the vendored `ELEM.Defs` (no root of `X² - X + c` mod `p`).

Step 1 here starts from a root `x` of `X² - X + c` mod `p` (that is, `¬ ELEM.IsInert c p`) instead of a root `b` of
`b² ≡ -q (mod 4 p)`; the two are the same through `b = 2 x - 1`, since `(2 x - 1)² + q = 4 (x² - x + c)` when
`4 c = q + 1`. The attached form is `(p, 2 x - 1, (x² - x + c) / p)`.

Interface for the glue (both sides of the split at `Q0`):
* `mem_nine_of_le_eight`: fundamental `-q` with `q ≤ 8` has `q` among the nine;
* `hyp_of_oneClass`: fundamental `-q` with `8 < q` and `OneClass q` gives `HIST1.Hyp q`, for every such `q`.
The two p = 2 lemmas of `HIST1.Forms.PTwo` are used inside `hyp_of_oneClass` (field `mod_eight`), for every `q > 8`.
-/

set_option autoImplicit false

namespace HIST1.Forms

/-- A non-inert prime gives an integer root of `X² - X + c` modulo `p`. -/
theorem exists_dvd_of_not_isInert {c p : ℕ} [NeZero p] (h : ¬ ELEM.IsInert c p) :
    ∃ x : ℤ, (p : ℤ) ∣ x ^ 2 - x + c := by
  unfold ELEM.IsInert at h
  simp only [not_forall, not_not] at h
  obtain ⟨r, hr⟩ := h
  refine ⟨(r.val : ℤ), ?_⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp only [Int.cast_add, Int.cast_sub, Int.cast_pow, Int.cast_natCast, ZMod.natCast_zmod_val]
  rw [hr]
  ring

/-- **H1 Steps 1 and 2.** Let `q ≡ 3 (mod 4)` with no odd prime square dividing `q`, and `OneClass q`. If `p` is a
prime and `x² - x + c ≡ 0 (mod p)` with `4 c = q + 1`, then `p` is a value `u² + u v + c v²` of the principal form. -/
theorem exists_value_of_dvd {q c : ℕ} (hq3 : q % 4 = 3) (hc : 4 * (c : ℤ) = q + 1)
    (hsq : ∀ p : ℕ, p.Prime → Odd p → ¬ (p : ℤ) ^ 2 ∣ -(q : ℤ)) (h : OneClass q) {p : ℕ} (hp : p.Prime)
    {x : ℤ} (hx : (p : ℤ) ∣ x ^ 2 - x + c) : ∃ u v : ℤ, u ^ 2 + u * v + (c : ℤ) * v ^ 2 = p := by
  obtain ⟨k, hk⟩ := hx
  have hd : (2 * x - 1) ^ 2 - 4 * p * k = -(q : ℤ) := by linear_combination 4 * hk - hc
  -- Step 1: the form (p, 2 x - 1, k) is primitive
  have hg : Int.gcd p (Int.gcd (2 * x - 1) k) = 1 := by
    refine gcd_eq_one_of_prime hp ?_
    rintro ⟨h1, h2⟩
    rcases hp.eq_two_or_odd' with rfl | hodd
    · push_cast at h1
      omega
    · apply hsq p hp hodd
      have hpk : (p : ℤ) ^ 2 ∣ p * k := by
        rw [sq]
        exact mul_dvd_mul_left _ h2
      have hq : -(q : ℤ) = (2 * x - 1) ^ 2 - 4 * (p * k) := by linear_combination -hd
      rw [hq]
      exact (pow_dvd_pow_of_dvd h1 2).sub (dvd_mul_of_dvd_right hpk 4)
  -- Step 2: one class
  obtain ⟨u, v, huv⟩ := exists_principal_value_of_oneClass h hp hd hg
  have h2 : (q : ℤ) % 2 = 1 := by omega
  have h4 : ((q : ℤ) % 2 + q) / 4 = c := by omega
  rw [h4, h2] at huv
  exact ⟨u, v, by linear_combination -huv⟩

/-- A prime value of the principal form at `q ≡ 3 (mod 4)` is at least `q / 4` (H1 Setting). -/
theorem le_four_mul_of_value {q c : ℕ} (hq3 : q % 4 = 3) (hc : 4 * (c : ℤ) = q + 1) {p : ℕ} (hp : p.Prime)
    {u v : ℤ} (huv : u ^ 2 + u * v + (c : ℤ) * v ^ 2 = p) : (q : ℤ) ≤ 4 * p := by
  refine le_four_mul_of_prime_eq (Or.inr hq3) hp (u := u) (v := v) ?_
  have h2 : (q : ℤ) % 2 = 1 := by omega
  have h4 : ((q : ℤ) % 2 + q) / 4 = c := by omega
  rw [h4, h2]
  linear_combination -huv

/-- **H1 Step 4.** Under the hypotheses of `exists_value_of_dvd` and `8 < q`, `q` is prime. -/
theorem prime_of_oneClass {q c : ℕ} (hq3 : q % 4 = 3) (hc : 4 * (c : ℤ) = q + 1) (h8 : 8 < q)
    (hsq : ∀ p : ℕ, p.Prime → Odd p → ¬ (p : ℤ) ^ 2 ∣ -(q : ℤ)) (h : OneClass q) : q.Prime := by
  by_contra hnp
  have hl : q.minFac.Prime := Nat.minFac_prime (by omega)
  have hlq : q.minFac ∣ q := Nat.minFac_dvd q
  have hl2 : q.minFac ^ 2 ≤ q := Nat.minFac_sq_le_self (by omega) hnp
  set l := q.minFac with hl_def
  -- l is odd, since q is odd
  obtain ⟨s, hs⟩ : Odd l := by
    rcases hl.eq_two_or_odd' with h2 | h2
    · rw [h2] at hlq
      omega
    · exact h2
  -- x = s + 1 = (l + 1) / 2 is a root of X² - X + c mod l: 4 (x² - x + c) = l² + q = l (l + q / l)
  obtain ⟨t, ht⟩ := hlq
  have hs' : (l : ℤ) = 2 * s + 1 := by exact_mod_cast hs
  have ht' : (q : ℤ) = l * t := by exact_mod_cast ht
  have h4 : (l : ℤ) ∣ 4 * (((s : ℤ) + 1) ^ 2 - ((s : ℤ) + 1) + c) :=
    ⟨l + t, by linear_combination hc + ht' - ((l : ℤ) + 2 * s + 1) * hs'⟩
  have hx : (l : ℤ) ∣ ((s : ℤ) + 1) ^ 2 - ((s : ℤ) + 1) + c := by
    rcases (Nat.prime_iff_prime_int.mp hl).dvd_or_dvd h4 with h4' | h4'
    · have h4n : l ∣ 4 := by exact_mod_cast h4'
      have hle := Nat.le_of_dvd (by norm_num) h4n
      have hl1 := hl.one_lt
      have hl3 : l = 3 := by omega
      rw [hl3] at h4n
      norm_num at h4n
    · exact h4'
  obtain ⟨u, v, huv⟩ := exists_value_of_dvd hq3 hc hsq h hl hx
  have hle := le_four_mul_of_value hq3 hc hl huv
  have hl2' : (l : ℤ) ^ 2 ≤ q := by exact_mod_cast hl2
  have hl4 : (l : ℤ) ≤ 4 := by nlinarith
  have hl1 := hl.one_lt
  have hl3 : l = 3 := by omega
  rw [hl3] at ht
  omega

/-- **The small cases** (H1 Conclusion, last sentence). A fundamental `-q` with `q ≤ 8` has `q ∈ {3, 4, 7, 8}`. -/
theorem mem_nine_of_le_eight {q : ℕ} (hq : Int.IsFundamentalDiscr (-(q : ℤ))) (h8 : q ≤ 8) :
    q ∈ ({3, 4, 7, 8, 11, 19, 43, 67, 163} : Finset ℕ) := by
  have h4 := mod_four_of_isFundamentalDiscr hq
  have h0 : q ≠ 0 := by
    have := hq.ne_zero
    omega
  have : q = 3 ∨ q = 4 ∨ q = 7 ∨ q = 8 := by omega
  rcases this with rfl | rfl | rfl | rfl <;> simp

/-- **H1 Conclusion.** For fundamental `-q` with `q > 8` and one proper class, `HIST1.Hyp q` holds. Used by the glue on
both sides of the split at `Q0`. -/
theorem hyp_of_oneClass {q : ℕ} (hq : Int.IsFundamentalDiscr (-(q : ℤ))) (h8 : 8 < q) (h : OneClass q) :
    HIST1.Hyp q := by
  have hq8 := mod_eight_eq_three_of_oneClass hq h8 h
  have hq3 : q % 4 = 3 := by omega
  have hc : 4 * (ELEM.cq q : ℤ) = q + 1 := by
    unfold ELEM.cq
    omega
  have hsq : ∀ p : ℕ, p.Prime → Odd p → ¬ (p : ℤ) ^ 2 ∣ -(q : ℤ) := hq.2.2
  refine ⟨prime_of_oneClass hq3 hc h8 hsq h, hq8, ?_, ?_⟩
  · intro p hp hpq
    by_contra hni
    have : NeZero p := ⟨hp.ne_zero⟩
    obtain ⟨x, hx⟩ := exists_dvd_of_not_isInert hni
    obtain ⟨u, v, huv⟩ := exists_value_of_dvd hq3 hc hsq h hp hx
    have := le_four_mul_of_value hq3 hc hp huv
    omega
  · intro p hp hni
    have : NeZero p := ⟨hp.ne_zero⟩
    obtain ⟨x, hx⟩ := exists_dvd_of_not_isInert hni
    exact exists_value_of_dvd hq3 hc hsq h hp hx

end HIST1.Forms
