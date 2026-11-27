import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# HIST1.Route.FTC: the one FTC step (S7b)

`HIST1.Route.ftc_sub_eq_integral`: for `x ≤ y`, if `F` has derivative `F' t` at every `t ∈ [x, y]` and `F'` is
continuous on `[x, y]`, then `F y - F x = ∫_x^y F'` (the antiderivative calculus of S7b). It is Mathlib's
`intervalIntegral.integral_eq_sub_of_hasDerivAt`, with integrability from continuity
(`ContinuousOn.intervalIntegrable`).

It concludes the identity only. Each monotonicity or chord bound of S7c and S7e is drawn at its site from this
identity together with `intervalIntegral.integral_nonneg` (or `intervalIntegral.integral_mono_on`), or by algebra.
-/

set_option autoImplicit false

namespace HIST1.Route

/-- FTC (S7b): `F y - F x = ∫_x^y F'` for `x ≤ y`, under `HasDerivAt F (F' t) t` on `[x, y]` and continuity of `F'` on
`[x, y]`. -/
theorem ftc_sub_eq_integral {F F' : ℝ → ℝ} {x y : ℝ} (hxy : x ≤ y)
    (hF : ∀ t ∈ Set.Icc x y, HasDerivAt F (F' t) t) (hF' : ContinuousOn F' (Set.Icc x y)) :
    F y - F x = ∫ t in x..y, F' t := by
  rw [← Set.uIcc_of_le hxy] at hF hF'
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hF hF'.intervalIntegrable).symm

end HIST1.Route
