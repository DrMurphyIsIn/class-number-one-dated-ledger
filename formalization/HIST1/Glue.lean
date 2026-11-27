import HIST1.H8.Core
import HIST1.H7.Main
import HIST1.Matrix.Main

/-!
# HIST1.Glue: the core analytic theorem with its H6 and H7 interfaces discharged (proof v3.2, §10 with §8.1)

`HIST1.H8.lt_Q0` proves `HIST1.Hyp q → q < 32381` for any function `X : ℕ → ℝ` that lies below the right side of (U) and
above the right side of (Lo') at the inert primes `p` it is asked about. Here `X p = log D(q, p) / (S p²)`, with
`D(q, p) = HIST1.VD.D q p` the norm of van Dijk's square derivative determinant at the points of proof §6.1 and
`S = ⌊p/40⌋`:
* (U) is `HIST1.VD.log_D_div_le` (H6, MATRIX track);
* (Lo') is `HIST1.H7.lower_bound` (H7 track), fed with `D > 0` (`HIST1.VD.D_pos`, H5) and the divisibility
  `l^(2 E_l) ∣ |D|` for inert `l` (`HIST1.VD.pow_two_mul_E_dvd_natAbs_D_of_inert`, H7.1).
The square matrix and the factorial row weights are van Dijk's (hexagon:2610.00568v1, pp. 2-3).
`HIST1.H8.Ubound`, `HIST1.H8.LoBound`, `HIST1.H8.Cbarx`, `HIST1.H8.eSx` and `HIST1.VD.Sof` unfold to the H6 and H7 sides
by definition.
-/

set_option autoImplicit false

namespace HIST1.Glue

/-- **Core analytic theorem** (proof v3.2, §0 and §8): `HIST1.Hyp q` and `q ≥ 11` give `q < Q0 = 32381`. -/
theorem lt_Q0_of_hyp {q : ℕ} (hq : HIST1.Hyp q) (h11 : 11 ≤ q) : q < 32381 := by
  have hq4 : q % 4 = 3 := by have := hq.mod_eight; omega
  refine HIST1.H8.lt_Q0 q hq
    (fun p => Real.log (HIST1.VD.D q p) / ((HIST1.VD.Sof p : ℝ) * (p : ℝ) ^ 2)) ?_ ?_
  · intro p _ _ h40 hp
    exact HIST1.VD.log_D_div_le hq4 h11 h40 hp
  · intro y p hpr hpi hy4 hy40 hyp h4sq
    have h40 : 40 ≤ p := by exact_mod_cast (show (40 : ℝ) ≤ p by linarith)
    exact HIST1.H7.lower_bound q p hq h11 y hy4 hy40 hyp (HIST1.VD.D q p)
      (HIST1.VD.D_pos hq4 h11 h40 h4sq hpr hpi)
      (fun l hl _ hi => HIST1.VD.pow_two_mul_E_dvd_natAbs_D_of_inert hl hi)

end HIST1.Glue
