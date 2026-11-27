import HIST1.Matrix.Nonvanishing
import HIST1.Matrix.Upper
import HIST1.Matrix.Divisibility
import HIST1.Route.Frobenius

/-!
# HIST1.Matrix.Main: H5 and H6 at the points of proof §6.1 (the interface for H7 and H8)

With `S = ⌊p/40⌋` and the points `z_i` of proof §6.1, for `q ≡ 3 (mod 4)`, `q ≥ 11`, `p ≥ 40` and `p > 4 √q`
(proof §5.4 (c1)-(c4)):

* H5 (`D_pos_of_frob`): if `p` is a prime inert in `OK (cq q)`, then `D = N(Δ) > 0`;
* H6 (`log_D_div_le`, HIST1.Matrix.Upper): (U);
* H7.1 (`pow_two_mul_E_dvd_D`, from HIST1.Matrix.Divisibility): `l^(2 E_l) ∣ D` for every `l ≥ 1` with Frobenius at `l`
  (in particular every inert prime `l`), with a `natAbs` form for the H7 track.

H5 and H7.1 take H2 (at `p`, resp. at `l`) (Frobenius is conjugation mod `p`) as its hypothesis `hfrob`; it is the statement of
`HIST1.Route.frobenius_dvd` (ELEM's `ELEM.frobenius_dvd`, proved by proof §2's route), which discharges it at inert primes.
-/

set_option autoImplicit false

namespace HIST1.VD

/-- **H5 at the points of proof §6.1**: `Δ ≢ 0 (mod p OK)`. -/
theorem not_dvd_Delta_of_frob {q p : ℕ} (hq : q % 4 = 3) (h11 : 11 ≤ q) (h40 : 40 ≤ p)
    (hp : 4 * Real.sqrt q < p) (hpr : p.Prime) (hi : ELEM.IsInert (ELEM.cq q) p)
    (hfrob : ∀ w : ELEM.OK (ELEM.cq q), (p : ELEM.OK (ELEM.cq q)) ∣ w ^ p - star w) :
    ¬ (p : ELEM.OK (ELEM.cq q)) ∣ Delta q p :=
  not_dvd_vdDelta hpr hi (by unfold Sof; omega) hfrob (points q p) (points_dvd_sub hq h11 hp)

/-- **H5 (proof §5)**: `D = N(Δ)` is a positive integer. -/
theorem D_pos_of_frob {q p : ℕ} (hq : q % 4 = 3) (h11 : 11 ≤ q) (h40 : 40 ≤ p)
    (hp : 4 * Real.sqrt q < p) (hpr : p.Prime) (hi : ELEM.IsInert (ELEM.cq q) p)
    (hfrob : ∀ w : ELEM.OK (ELEM.cq q), (p : ELEM.OK (ELEM.cq q)) ∣ w ^ p - star w) :
    0 < D q p := by
  have h := not_dvd_Delta_of_frob hq h11 h40 hp hpr hi hfrob
  have h0 : Delta q p ≠ 0 := by
    rintro h0; exact h (h0 ▸ dvd_zero _)
  exact norm_pos (one_le_cq hq) h0

/-- **H7.1 at the points of proof §6.1**: `l^(2 E_l) ∣ D` in `ℤ`. -/
theorem pow_two_mul_E_dvd_D {q p l : ℕ} (hl : 0 < l)
    (hfrob : ∀ w : ELEM.OK (ELEM.cq q), (l : ELEM.OK (ELEM.cq q)) ∣ w ^ l - star w) :
    (l : ℤ) ^ (2 * E p (Sof p) l) ∣ D q p :=
  pow_two_mul_E_dvd_vdD hl hfrob (points q p)

/-- **H7.1, natural-number form** (the H7 track's shape): `l^(2 E_l) ∣ |D|`. -/
theorem pow_two_mul_E_dvd_natAbs_D {q p l : ℕ} (hl : 0 < l)
    (hfrob : ∀ w : ELEM.OK (ELEM.cq q), (l : ELEM.OK (ELEM.cq q)) ∣ w ^ l - star w) :
    l ^ (2 * E p (Sof p) l) ∣ (D q p).natAbs := by
  have h := Int.natAbs_dvd_natAbs.mpr (pow_two_mul_E_dvd_D (q := q) (p := p) hl hfrob)
  simpa [Int.natAbs_pow] using h

/-- **H5, natural-number form**: `|D| > 0`. -/
theorem natAbs_D_pos_of_frob {q p : ℕ} (hq : q % 4 = 3) (h11 : 11 ≤ q) (h40 : 40 ≤ p)
    (hp : 4 * Real.sqrt q < p) (hpr : p.Prime) (hi : ELEM.IsInert (ELEM.cq q) p)
    (hfrob : ∀ w : ELEM.OK (ELEM.cq q), (p : ELEM.OK (ELEM.cq q)) ∣ w ^ p - star w) :
    0 < (D q p).natAbs :=
  Int.natAbs_pos.mpr (D_pos_of_frob hq h11 h40 hp hpr hi hfrob).ne'

/-- **H5 (proof §5)**: for `q ≡ 3 (mod 4)`, `q ≥ 11`, and a prime `p ≥ 40` inert in `OK (cq q)` with `p > 4 √q`,
`D = N(Δ)` is a positive integer. -/
theorem D_pos {q p : ℕ} (hq : q % 4 = 3) (h11 : 11 ≤ q) (h40 : 40 ≤ p)
    (hp : 4 * Real.sqrt q < p) (hpr : p.Prime) (hi : ELEM.IsInert (ELEM.cq q) p) :
    0 < D q p :=
  D_pos_of_frob hq h11 h40 hp hpr hi (HIST1.Route.frobenius_dvd hpr hi)

/-- **H5, natural-number form**: `|D| > 0`. -/
theorem natAbs_D_pos {q p : ℕ} (hq : q % 4 = 3) (h11 : 11 ≤ q) (h40 : 40 ≤ p)
    (hp : 4 * Real.sqrt q < p) (hpr : p.Prime) (hi : ELEM.IsInert (ELEM.cq q) p) :
    0 < (D q p).natAbs :=
  natAbs_D_pos_of_frob hq h11 h40 hp hpr hi (HIST1.Route.frobenius_dvd hpr hi)

/-- **H7.1 (proof §7.1)** at every inert prime `l`: `l^(2 E_l) ∣ |D|`. -/
theorem pow_two_mul_E_dvd_natAbs_D_of_inert {q p l : ℕ} (hl : l.Prime) (hi : ELEM.IsInert (ELEM.cq q) l) :
    l ^ (2 * E p (Sof p) l) ∣ (D q p).natAbs :=
  pow_two_mul_E_dvd_natAbs_D hl.pos (HIST1.Route.frobenius_dvd hl hi)

end HIST1.VD
