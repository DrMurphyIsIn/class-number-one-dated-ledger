import HIST1.Sieve.Defs

/-!
# HIST1.Sieve.Iff: the residue test at an odd prime, in ring terms (proof v3.2, 9.1)

For `q ≡ 3 (mod 4)` and an odd prime `l`, `l` is non-inert for `c = (q + 1)/4` (the polynomial `X² - X + c` has a
root mod `l`) iff `-q` is a square mod `l`, `0` included (proof v3.2, 9.1). This module proves it in the ring
`ZMod l`, with no division in `ZMod l`: `t = (l + 1)/2` satisfies `2 t = 1` mod `l` because `l` is odd, so
`x² + q = 4 (r² - r + c)` at `x = 2 r - 1` turns a root `r` into a square root `x` of `-q`, and a square root `x` of
`-q` into the root `r = (x + 1) t`, multiplying by `t²` (`4 t² = 1`) in place of cancelling `4`.

`rejects_iff_nonInert` has the statement of `HIST1.Sieve.rejects_iff_not_isInert` (`HIST1.Sieve.Defs`), verbatim, and
`HIST1.Sieve.Main` uses it in that theorem's place; `HIST1.Sieve.Defs` is unchanged. The residue sieve is van Dijk's
finite step (2610.00568v1). The backward direction (a root `r` gives the square root `x = 2 r - 1`) is the field-free
part of the proof in `HIST1.Sieve.Defs`, which was written after ELEM's `ELEM.Sieve.Defs` (credited).
-/

set_option autoImplicit false

namespace HIST1.Sieve

/-- **Proof v3.2, 9.1, in ring terms.** For `q ≡ 3 (mod 4)` and an odd prime `l`, `l` is not inert for
`c = (q + 1)/4` iff `-q` is a square mod `l`, `0` included. With `x = 2 r - 1`, `x² + q = 4 (r² - r + c)`; the
inverse of `2` mod `l` is `(l + 1)/2`. -/
theorem rejects_iff_nonInert {l q : ℕ} (hl : l.Prime) (hl2 : l ≠ 2) (hq : q % 4 = 3) :
    Rejects l q ↔ ¬ ELEM.IsInert (ELEM.cq q) l := by
  have : NeZero l := ⟨hl.ne_zero⟩
  have hc : ((ELEM.cq q : ℕ) : ZMod l) * 4 = (q : ZMod l) + 1 := by
    have h : ELEM.cq q * 4 = q + 1 := by unfold ELEM.cq; omega
    exact_mod_cast congrArg (Nat.cast : ℕ → ZMod l) h
  -- `t = (l + 1)/2` is a half of `1` mod `l`, since `l` is odd
  have ht : (2 : ZMod l) * (((l + 1) / 2 : ℕ) : ZMod l) = 1 := by
    have hodd : l % 2 = 1 := Nat.odd_iff.1 (hl.eq_two_or_odd'.resolve_left hl2)
    have h : 2 * ((l + 1) / 2) = l + 1 := by omega
    have h' : ((2 * ((l + 1) / 2) : ℕ) : ZMod l) = ((l + 1 : ℕ) : ZMod l) := congrArg Nat.cast h
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one, ZMod.natCast_self, zero_add] at h'
    exact_mod_cast h'
  unfold ELEM.IsInert
  simp only [not_forall, not_not]
  constructor
  · rintro ⟨c, -, hc0⟩
    have hx : (c : ZMod l) * c + q = 0 := by
      have h : ((c * c + q : ℕ) : ZMod l) = 0 :=
        (ZMod.natCast_eq_zero_iff _ _).2 (Nat.dvd_of_mod_eq_zero hc0)
      push_cast at h
      exact h
    set t : ZMod l := (((l + 1) / 2 : ℕ) : ZMod l) with ht_def
    refine ⟨((c : ZMod l) + 1) * t, ?_⟩
    linear_combination t ^ 2 * hx + t ^ 2 * hc +
      (t ^ 2 * (((c : ZMod l) + 1) ^ 2 * (2 * t + 1) - 2 * ((c : ZMod l) + 1)) -
        (2 * t + 1) * (((c : ZMod l) + 1) ^ 2 * t ^ 2 + ((ELEM.cq q : ℕ) : ZMod l) - ((c : ZMod l) + 1) * t)) * ht
  · rintro ⟨r, hr⟩
    refine ⟨(2 * r - 1).val, ZMod.val_lt _, ?_⟩
    apply Nat.mod_eq_zero_of_dvd
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rw [ZMod.natCast_zmod_val]
    linear_combination 4 * hr - hc

end HIST1.Sieve
