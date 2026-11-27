import HIST1.Wheel
import HIST1.H7.RowWeight
import Mathlib.Analysis.Complex.ExponentialBounds
import HIST1.Route.FTC

/-!
# HIST1.H7.CBound: the bound (H7.4) for C_p(alpha) (proof v3.2, 7.4)

Transcribes section 7.4 of the HIST-1 proof (proof v3.2, md5 eeb7fdaf): van Dijk's Lemma 1, second part (van Dijk,
hexagon:2610.00568v1, Lemma 1), re-derived in the proof; the Lean follows the proof's derivation.

* `HIST1.H7.f a t = log t (1/(t-1) - w_a(t))`, equal to `g t - log t / a + t log t / (3 a²)` on `(1, a]`
  (`HIST1.H7.f_eq_fL`) and to `g t / t + (a/3) log t / t²` on `[a, ∞)` (`HIST1.H7.f_eq_fR`).
* Convexity of `f` on `[2, ∞)`, in the form the midpoint device needs (`HIST1.H7.f_midpoint`): `f` is `C¹` with
  derivative `F1` (`HIST1.H7.hasDerivAt_f`), and `F1` is monotone on `[2, ∞)` (`HIST1.H7.F1_mono`), from the second
  derivatives of the two pieces (`g'' = h / (t - 1)³` with `h(t) = 2 log t - (t-1)(3t-1)/t² ≥ 0`, proof 4.1) and
  `(log t / t²)'' = (6 log t - 5)/t⁴ ≥ 0` for `t ≥ 4`.
* Each monotonicity step is read off the FTC identity `HIST1.Route.ftc_sub_eq_integral` (S7b) and the sign of the
  integrand (S7e); a derivative glued at `a` (`F1`, `D`) is integrated piecewise on either side of `a`.
* The midpoint device (S7e) in antiderivative form, as in `HIST1.Wheel`: `Psi` is an antiderivative of a majorant of
  `f` (the term `log t / (t (t - 1))` of `f` majorized by `log t / (t - 1)²`, which is how the proof bounds `J(b)`),
  `6 f(c) ≤ Psi (c + 3) - Psi (c - 3)` (`HIST1.H7.six_mul_f_le_Psi`), and `Psi ≤ Psiinf = (log² a - log a)/2 + 5/4`.
* `HIST1.H7.Cp a p = ∑_{primes l < p} log l (1/(l-1) - w_a(l))` and **(H7.4)** `HIST1.H7.Cp_le`:
  `C_p(a) ≤ (log² a - log a + 11)/6` for `a ≥ 4`.

Numerics (KT (4)): `log 2` from `Real.log_two_gt_d9`, `Real.log_two_lt_d9`; `log 3 < 1.1` from the exponential series
(`Real.sum_le_exp_of_nonneg`, six terms at `x = 1.1`); `log 4 ≥ 1` from `log x ≥ 1 - 1/x`.
-/

set_option autoImplicit false

open Finset

namespace HIST1

namespace H7

/-! ## A gluing lemma for derivatives -/

/-- A function equal to `GL` on `(lo, a]` and to `GR` on `[a, ∞)`, whose pieces have equal derivatives at `a`, has
the glued derivative on `(lo, ∞)`. -/
theorem hasDerivAt_glue {F GLf GRf dGL dGR : ℝ → ℝ} {lo a : ℝ} (hlo : lo < a)
    (hL : ∀ x ∈ Set.Ioc lo a, F x = GLf x) (hR : ∀ x ∈ Set.Ici a, F x = GRf x)
    (dL : ∀ x, lo < x → HasDerivAt GLf (dGL x) x) (dR : ∀ x, lo < x → HasDerivAt GRf (dGR x) x)
    (hglue : dGL a = dGR a) {t : ℝ} (ht : lo < t) :
    HasDerivAt F (if t ≤ a then dGL t else dGR t) t := by
  split_ifs with h
  · rcases h.lt_or_eq with h | rfl
    · refine (dL t ht).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds ht h] with x hx using hL x ⟨hx.1, hx.2.le⟩
    · have hwL : HasDerivWithinAt F (dGL t) (Set.Ioc lo t) t :=
        (dL t ht).hasDerivWithinAt.congr (fun y hy => hL y hy) (hL t ⟨ht, le_rfl⟩)
      have hwR : HasDerivWithinAt F (dGL t) (Set.Ici t) t := by
        rw [hglue]
        exact (dR t ht).hasDerivWithinAt.congr (fun y hy => hR y hy) (hR t (Set.mem_Ici.2 le_rfl))
      refine (hwL.union hwR).hasDerivAt (Filter.mem_of_superset (Ioi_mem_nhds ht) ?_)
      intro y hy
      rcases le_total y t with h' | h'
      · exact Or.inl ⟨hy, h'⟩
      · exact Or.inr h'
  · push Not at h
    refine (dR t (by linarith)).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds h] with x hx using hR x (Set.mem_Ici.2 (le_of_lt hx))

/-! ## Derivatives of g -/

/-- `g' = (1 - 1/t - log t)/(t - 1)²`. -/
noncomputable def g1 (t : ℝ) : ℝ := (1 - t⁻¹ - Real.log t) / (t - 1) ^ 2

/-- `h(t) = 2 log t - (t - 1)(3t - 1)/t² = 2 log t - 3 + 4/t - 1/t²` (proof 4.1). -/
noncomputable def hh (t : ℝ) : ℝ := 2 * Real.log t - 3 + 4 * t⁻¹ - (t ^ 2)⁻¹

/-- `g'' = h(t) / (t - 1)³` (proof 4.1). -/
noncomputable def g2 (t : ℝ) : ℝ := hh t / (t - 1) ^ 3

theorem hasDerivAt_g {t : ℝ} (ht : 1 < t) : HasDerivAt g (g1 t) t := by
  have ht0 : t ≠ 0 := by positivity
  have ht1 : t - 1 ≠ 0 := by linarith
  have hid1 : HasDerivAt (fun x : ℝ => x - 1) 1 t := (hasDerivAt_id' t).sub_const 1
  refine ((Real.hasDerivAt_log ht0).div hid1 ht1).congr_deriv ?_
  unfold g1
  field_simp

theorem hasDerivAt_g1 {t : ℝ} (ht : 1 < t) : HasDerivAt g1 (g2 t) t := by
  have ht0 : t ≠ 0 := by positivity
  have ht1 : t - 1 ≠ 0 := by linarith
  have hid1 : HasDerivAt (fun x : ℝ => (x - 1) ^ 2) (2 * (t - 1)) t := by
    have := ((hasDerivAt_id' t).sub_const 1).pow 2
    refine this.congr_deriv ?_
    norm_num
  have hu : HasDerivAt (fun x : ℝ => 1 - x⁻¹ - Real.log x) (-(-(t ^ 2)⁻¹) - t⁻¹) t :=
    ((hasDerivAt_inv ht0).const_sub 1).sub (Real.hasDerivAt_log ht0)
  refine (hu.div hid1 (pow_ne_zero 2 ht1)).congr_deriv ?_
  unfold g2 hh
  field_simp
  ring

theorem hasDerivAt_hh {t : ℝ} (ht : 0 < t) : HasDerivAt hh (2 * (t - 1) ^ 2 / t ^ 3) t := by
  have ht0 : t ≠ 0 := ht.ne'
  have hsq : HasDerivAt (fun x : ℝ => x ^ 2) (2 * t) t := by
    have := (hasDerivAt_id' t).pow 2
    refine this.congr_deriv ?_
    norm_num
  have h := ((((Real.hasDerivAt_log ht0).const_mul 2).sub_const 3).add
    ((hasDerivAt_inv ht0).const_mul 4)).sub (hsq.inv (pow_ne_zero 2 ht0))
  refine h.congr_deriv ?_
  field_simp
  ring

/-- `h(t) - h(1) = ∫_1^t 2 (x - 1)²/x³ ≥ 0` (proof 4.1). -/
theorem hh_nonneg {t : ℝ} (ht : 1 ≤ t) : 0 ≤ hh t := by
  have hd : ∀ x ∈ Set.Icc 1 t, HasDerivAt hh (2 * (x - 1) ^ 2 / x ^ 3) x :=
    fun x hx => hasDerivAt_hh (by linarith [hx.1])
  have hc : ContinuousOn (fun x : ℝ => 2 * (x - 1) ^ 2 / x ^ 3) (Set.Icc 1 t) :=
    ContinuousOn.div₀ (by fun_prop) (by fun_prop) fun x hx =>
      pow_ne_zero 3 (by linarith [hx.1] : (0 : ℝ) < x).ne'
  have hI := HIST1.Route.ftc_sub_eq_integral ht hd hc
  have hn : 0 ≤ ∫ x in (1 : ℝ)..t, 2 * (x - 1) ^ 2 / x ^ 3 :=
    intervalIntegral.integral_nonneg ht fun x hx => by
      have : (0 : ℝ) < x := by linarith [hx.1]
      positivity
  have h1 : hh 1 = 0 := by norm_num [hh]
  linarith

theorem g2_nonneg {t : ℝ} (ht : 1 < t) : 0 ≤ g2 t :=
  div_nonneg (hh_nonneg ht.le) (pow_nonneg (by linarith) 3)

theorem g1_nonpos {t : ℝ} (ht : 1 < t) : g1 t ≤ 0 := by
  have := Real.one_sub_inv_le_log_of_pos (by linarith : (0 : ℝ) < t)
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)

theorem continuousAt_g2 {t : ℝ} (ht : 1 < t) : ContinuousAt g2 t := by
  show ContinuousAt (fun x => hh x / (x - 1) ^ 3) t
  exact (hasDerivAt_hh (by linarith)).continuousAt.div₀ (by fun_prop)
    (pow_ne_zero 3 (by linarith : (0 : ℝ) < t - 1).ne')

/-! ## The function f and its two pieces -/

/-- `f(t) = log t (1/(t-1) - w_a(t))` (proof 7.4). -/
noncomputable def f (a t : ℝ) : ℝ := Real.log t * (1 / (t - 1) - w a t)

/-- `f` on `(1, a]`: `g(t) - log t / a + t log t / (3 a²)`. -/
noncomputable def fL (a t : ℝ) : ℝ := g t - Real.log t / a + t * Real.log t / (3 * a ^ 2)

/-- `f` on `[a, ∞)`: `g(t)/t + (a/3) log t / t²`. -/
noncomputable def fR (a t : ℝ) : ℝ := g t / t + a / 3 * (Real.log t / t ^ 2)

noncomputable def fL1 (a t : ℝ) : ℝ := g1 t - 1 / (a * t) + (Real.log t + 1) / (3 * a ^ 2)

noncomputable def fL2 (a t : ℝ) : ℝ := g2 t + 1 / (a * t ^ 2) + 1 / (3 * a ^ 2 * t)

noncomputable def fR1 (a t : ℝ) : ℝ := g1 t / t - g t / t ^ 2 + a / 3 * ((1 - 2 * Real.log t) / t ^ 3)

noncomputable def fR2 (a t : ℝ) : ℝ :=
  g2 t / t - 2 * g1 t / t ^ 2 + 2 * g t / t ^ 3 + a / 3 * ((6 * Real.log t - 5) / t ^ 4)

/-- The derivative of `f`. -/
noncomputable def F1 (a t : ℝ) : ℝ := if t ≤ a then fL1 a t else fR1 a t

theorem f_eq_fL {a t : ℝ} (ha : 0 < a) (ht : 1 < t) (hta : t ≤ a) : f a t = fL a t := by
  have ht1 : t - 1 ≠ 0 := by linarith
  rw [f, w_of_le hta, fL, g]
  field_simp
  ring

theorem f_eq_fR {a t : ℝ} (ht : 1 < t) (hta : a ≤ t) : f a t = fR a t := by
  have ht1 : t - 1 ≠ 0 := by linarith
  have ht0 : t ≠ 0 := by positivity
  rw [f, w_of_ge hta, fR, g]
  field_simp
  ring

theorem hasDerivAt_sq {t : ℝ} : HasDerivAt (fun x : ℝ => x ^ 2) (2 * t) t := by
  have := (hasDerivAt_id' t).pow 2
  refine this.congr_deriv ?_
  norm_num

theorem hasDerivAt_cube {t : ℝ} : HasDerivAt (fun x : ℝ => x ^ 3) (3 * t ^ 2) t := by
  have := (hasDerivAt_id' t).pow 3
  refine this.congr_deriv ?_
  norm_num

theorem hasDerivAt_fL {a t : ℝ} (ha : 0 < a) (ht : 1 < t) : HasDerivAt (fL a) (fL1 a t) t := by
  have ht0 : t ≠ 0 := by positivity
  have hlog := Real.hasDerivAt_log ht0
  have h := ((hasDerivAt_g ht).sub (hlog.div_const a)).add
    (((hasDerivAt_id' t).mul hlog).div_const (3 * a ^ 2))
  refine h.congr_deriv ?_
  unfold fL1
  field_simp

theorem hasDerivAt_fL1 {a t : ℝ} (ha : 0 < a) (ht : 1 < t) : HasDerivAt (fL1 a) (fL2 a t) t := by
  have ht0 : t ≠ 0 := by positivity
  have hlog := Real.hasDerivAt_log ht0
  have h := ((hasDerivAt_g1 ht).sub ((hasDerivAt_inv ht0).const_mul a⁻¹)).add
    ((hlog.add_const 1).div_const (3 * a ^ 2))
  have e : fL1 a = fun x => g1 x - a⁻¹ * x⁻¹ + (Real.log x + 1) / (3 * a ^ 2) := by
    funext x; unfold fL1; rw [one_div, mul_inv]
  rw [e]
  refine h.congr_deriv ?_
  unfold fL2
  field_simp
  ring

theorem hasDerivAt_fR {a t : ℝ} (ht : 1 < t) : HasDerivAt (fR a) (fR1 a t) t := by
  have ht0 : t ≠ 0 := by positivity
  have hlog := Real.hasDerivAt_log ht0
  have h := ((hasDerivAt_g ht).div (hasDerivAt_id' t) ht0).add
    ((hlog.div hasDerivAt_sq (pow_ne_zero 2 ht0)).const_mul (a / 3))
  refine h.congr_deriv ?_
  unfold fR1
  field_simp

theorem hasDerivAt_fR1 {a t : ℝ} (ht : 1 < t) : HasDerivAt (fR1 a) (fR2 a t) t := by
  have ht0 : t ≠ 0 := by positivity
  have hlog := Real.hasDerivAt_log ht0
  have h := (((hasDerivAt_g1 ht).div (hasDerivAt_id' t) ht0).sub
    ((hasDerivAt_g ht).div hasDerivAt_sq (pow_ne_zero 2 ht0))).add
    ((((hlog.const_mul 2).const_sub 1).div hasDerivAt_cube (pow_ne_zero 3 ht0)).const_mul (a / 3))
  refine h.congr_deriv ?_
  unfold fR2
  field_simp
  ring

theorem fL1_eq_fR1 {a : ℝ} (ha : 1 < a) : fL1 a a = fR1 a a := by
  have ha0 : a ≠ 0 := by positivity
  have ha1 : a - 1 ≠ 0 := by linarith
  unfold fL1 fR1 g1 g
  field_simp
  ring

theorem log_four_ge_one : 1 ≤ Real.log 4 := by
  have := Real.one_sub_inv_le_log_of_pos (x := 2) (by norm_num)
  rw [log_four]
  linarith

theorem hasDerivAt_f {a t : ℝ} (ha : 1 < a) (ht : 1 < t) : HasDerivAt (f a) (F1 a t) t :=
  hasDerivAt_glue (lo := 1) ha (fun x hx => f_eq_fL (by linarith) hx.1 hx.2)
    (fun x hx => f_eq_fR (lt_of_lt_of_le ha hx) hx)
    (fun x hx => hasDerivAt_fL (by linarith) hx) (fun x hx => hasDerivAt_fR hx) (fL1_eq_fR1 ha) ht

theorem F1_mono {a : ℝ} (ha : 4 ≤ a) : MonotoneOn (F1 a) (Set.Ici 2) := by
  have ha0 : 0 < a := by linarith
  -- fL1 t - fL1 s = ∫_s^t fL2 ≥ 0 on (1, ∞)
  have hL : MonotoneOn (fL1 a) (Set.Ioi 1) := by
    intro s hs t _ hst
    have hs1 : (1 : ℝ) < s := hs
    have hd : ∀ x ∈ Set.Icc s t, HasDerivAt (fL1 a) (fL2 a x) x :=
      fun x hx => hasDerivAt_fL1 ha0 (by linarith [hx.1])
    have hc : ContinuousOn (fL2 a) (Set.Icc s t) := by
      intro x hx
      have hx1 : 1 < x := by linarith [hx.1]
      have hx0 : x ≠ 0 := (by linarith : (0 : ℝ) < x).ne'
      apply ContinuousAt.continuousWithinAt
      show ContinuousAt (fun x => g2 x + 1 / (a * x ^ 2) + 1 / (3 * a ^ 2 * x)) x
      have c2 : ContinuousAt (fun x : ℝ => 1 / (a * x ^ 2)) x :=
        continuousAt_const.div₀ (by fun_prop) (mul_ne_zero ha0.ne' (pow_ne_zero 2 hx0))
      have c3 : ContinuousAt (fun x : ℝ => 1 / (3 * a ^ 2 * x)) x :=
        continuousAt_const.div₀ (by fun_prop) (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 ha0.ne')) hx0)
      exact ((continuousAt_g2 hx1).add c2).add c3
    have hI := HIST1.Route.ftc_sub_eq_integral hst hd hc
    have hn : 0 ≤ ∫ x in s..t, fL2 a x := intervalIntegral.integral_nonneg hst fun x hx => by
      have hx1 : (1 : ℝ) < x := by linarith [hx.1]
      have := g2_nonneg hx1
      have : (0 : ℝ) < x := by linarith
      unfold fL2
      positivity
    linarith
  -- fR1 t - fR1 s = ∫_s^t fR2 ≥ 0 on [a, ∞)
  have hR : MonotoneOn (fR1 a) (Set.Ici a) := by
    intro s hs t _ hst
    have hsa : a ≤ s := hs
    have hd : ∀ x ∈ Set.Icc s t, HasDerivAt (fR1 a) (fR2 a x) x :=
      fun x hx => hasDerivAt_fR1 (by linarith [hx.1])
    have hc : ContinuousOn (fR2 a) (Set.Icc s t) := by
      intro x hx
      have hx1 : 1 < x := by linarith [hx.1]
      have hx0 : x ≠ 0 := (by linarith : (0 : ℝ) < x).ne'
      apply ContinuousAt.continuousWithinAt
      show ContinuousAt (fun x => g2 x / x - 2 * g1 x / x ^ 2 + 2 * g x / x ^ 3 +
        a / 3 * ((6 * Real.log x - 5) / x ^ 4)) x
      have c1 : ContinuousAt (fun x => g2 x / x) x := (continuousAt_g2 hx1).div₀ continuousAt_id hx0
      have c2 : ContinuousAt (fun x => 2 * g1 x / x ^ 2) x :=
        (continuousAt_const.mul (hasDerivAt_g1 hx1).continuousAt).div₀ (continuousAt_id.pow 2) (pow_ne_zero 2 hx0)
      have c3 : ContinuousAt (fun x => 2 * g x / x ^ 3) x :=
        (continuousAt_const.mul (hasDerivAt_g hx1).continuousAt).div₀ (continuousAt_id.pow 3) (pow_ne_zero 3 hx0)
      have c4 : ContinuousAt (fun x => a / 3 * ((6 * Real.log x - 5) / x ^ 4)) x :=
        continuousAt_const.mul (((continuousAt_const.mul (Real.continuousAt_log hx0)).sub continuousAt_const).div₀
          (continuousAt_id.pow 4) (pow_ne_zero 4 hx0))
      exact ((c1.sub c2).add c3).add c4
    have hI := HIST1.Route.ftc_sub_eq_integral hst hd hc
    have hn : 0 ≤ ∫ x in s..t, fR2 a x := intervalIntegral.integral_nonneg hst fun x hx => by
      have hx1 : a ≤ x := by linarith [hx.1]
      have hx0 : (0 : ℝ) < x := by linarith
      have hxo : (1 : ℝ) < x := by linarith
      have hlx : 1 ≤ Real.log x := le_trans log_four_ge_one (Real.log_le_log (by norm_num) (by linarith))
      have h1 := g2_nonneg hxo
      have h2 := g1_nonpos hxo
      have h3 := g_nonneg hxo.le
      have e1 : 0 ≤ g2 x / x := div_nonneg h1 hx0.le
      have e2 : 0 ≤ -(2 * g1 x) / x ^ 2 := div_nonneg (by linarith) (by positivity)
      have e3 : 0 ≤ 2 * g x / x ^ 3 := div_nonneg (by linarith) (by positivity)
      have e4 : 0 ≤ a / 3 * ((6 * Real.log x - 5) / x ^ 4) :=
        mul_nonneg (by linarith) (div_nonneg (by linarith) (by positivity))
      have e5 : -(2 * g1 x) / x ^ 2 = -(2 * g1 x / x ^ 2) := neg_div _ _
      unfold fR2
      linarith
    linarith
  intro s hs t ht hst
  simp only [Set.mem_Ici] at hs ht
  unfold F1
  split_ifs with h1 h2 h2
  · exact hL (by simp; linarith) (by simp; linarith) hst
  · push Not at h2
    have := hL (by simp; linarith) (show (1 : ℝ) < a by linarith) h1
    rw [fL1_eq_fR1 (by linarith)] at this
    exact le_trans this (hR (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 h2.le) h2.le)
  · linarith
  · push Not at h1 h2
    exact hR (Set.mem_Ici.2 h1.le) (Set.mem_Ici.2 h2.le) hst

/-- Convexity of `f` on `[2, ∞)` in midpoint form: `2 f(c) ≤ f(c - u) + f(c + u)` for `u ≥ 0`, `c - u ≥ 2`. -/
theorem f_midpoint {a : ℝ} (ha : 4 ≤ a) {c u : ℝ} (hu : 0 ≤ u) (h : 2 ≤ c - u) :
    2 * f a c ≤ f a (c - u) + f a (c + u) := by
  have ha1 : 1 < a := by linarith
  have ha0 : 0 < a := by linarith
  set χ : ℝ → ℝ := fun v => f a (c + v) + f a (c - v) with hχ
  have hd : ∀ v ∈ Set.Icc 0 u, HasDerivAt χ (F1 a (c + v) * 1 + F1 a (c - v) * (-1)) v := by
    intro v hv
    have h1 : 1 < c + v := by linarith [hv.1, hv.2]
    have h2 : 1 < c - v := by linarith [hv.1, hv.2]
    exact ((hasDerivAt_f ha1 h1).comp v ((hasDerivAt_id v).const_add c)).add
      ((hasDerivAt_f ha1 h2).comp v ((hasDerivAt_id v).const_sub c))
  have step : ∀ v1 v2 : ℝ, 0 ≤ v1 → v1 ≤ v2 → v2 ≤ u →
      ContinuousOn (fun v => F1 a (c + v) * 1 + F1 a (c - v) * (-1)) (Set.Icc v1 v2) → χ v1 ≤ χ v2 := by
    intro v1 v2 h1 h12 h2 hc
    have hI := HIST1.Route.ftc_sub_eq_integral h12 (fun v hv => hd v ⟨by linarith [hv.1], by linarith [hv.2]⟩) hc
    have hn : 0 ≤ ∫ v in v1..v2, (F1 a (c + v) * 1 + F1 a (c - v) * (-1)) :=
      intervalIntegral.integral_nonneg h12 fun v hv => by
        have := F1_mono ha (show c - v ∈ Set.Ici (2 : ℝ) by simp; linarith [hv.2])
          (show c + v ∈ Set.Ici (2 : ℝ) by simp; linarith [hv.1]) (by linarith [hv.1])
        linarith
    linarith
  have hFL : ∀ t, t ≤ a → F1 a t = fL1 a t := fun t ht => ite_eq_left ht
  have hFR : ∀ t, a ≤ t → F1 a t = fR1 a t := by
    intro t ht
    rcases ht.lt_or_eq with ht | ht
    · exact ite_eq_right (not_le.2 ht)
    · rw [← ht]
      exact (ite_eq_left le_rfl).trans (fL1_eq_fR1 ha1)
  have cL : ∀ t, 1 < t → ContinuousAt (fL1 a) t := fun t ht => (hasDerivAt_fL1 ha0 ht).continuousAt
  have cR : ∀ t, 1 < t → ContinuousAt (fR1 a) t := fun t ht => (hasDerivAt_fR1 ht).continuousAt
  have piece : ∀ (P Q : ℝ → ℝ) (v1 v2 : ℝ), 0 ≤ v1 → v2 ≤ u →
      (∀ t, 1 < t → ContinuousAt P t) → (∀ t, 1 < t → ContinuousAt Q t) →
      (∀ v ∈ Set.Icc v1 v2, F1 a (c + v) = P (c + v) ∧ F1 a (c - v) = Q (c - v)) →
      ContinuousOn (fun v => F1 a (c + v) * 1 + F1 a (c - v) * (-1)) (Set.Icc v1 v2) := by
    intro P Q v1 v2 h1 h2 hP hQ hEq
    refine ContinuousOn.congr (f := fun v => P (c + v) * 1 + Q (c - v) * (-1)) ?_ ?_
    · intro v hv
      have hp : ContinuousAt (fun v => P (c + v)) v :=
        (hP (c + v) (by linarith [hv.1])).comp_of_eq (by fun_prop) rfl
      have hq : ContinuousAt (fun v => Q (c - v)) v :=
        (hQ (c - v) (by linarith [hv.2])).comp_of_eq (by fun_prop) rfl
      exact ((hp.mul continuousAt_const).add (hq.mul continuousAt_const)).continuousWithinAt
    · intro v hv
      simp only [(hEq v hv).1, (hEq v hv).2]
  have e0 : χ 0 = f a c + f a c := by simp [hχ]
  have eu : χ u = f a (c + u) + f a (c - u) := rfl
  rcases le_or_gt c a with hca | hca
  · rcases le_or_gt u (a - c) with hua | hua
    · have := step 0 u le_rfl hu le_rfl (piece (fL1 a) (fL1 a) 0 u le_rfl le_rfl cL cL fun v hv =>
        ⟨hFL _ (by linarith [hv.2]), hFL _ (by linarith [hv.1])⟩)
      linarith
    · have h1 := step 0 (a - c) le_rfl (by linarith) hua.le (piece (fL1 a) (fL1 a) 0 (a - c) le_rfl hua.le
        cL cL fun v hv => ⟨hFL _ (by linarith [hv.2]), hFL _ (by linarith [hv.1])⟩)
      have h2 := step (a - c) u (by linarith) hua.le le_rfl (piece (fR1 a) (fL1 a) (a - c) u (by linarith)
        le_rfl cR cL fun v hv => ⟨hFR _ (by linarith [hv.1]), hFL _ (by linarith [hv.1])⟩)
      linarith
  · rcases le_or_gt u (c - a) with hua | hua
    · have := step 0 u le_rfl hu le_rfl (piece (fR1 a) (fR1 a) 0 u le_rfl le_rfl cR cR fun v hv =>
        ⟨hFR _ (by linarith [hv.1]), hFR _ (by linarith [hv.2])⟩)
      linarith
    · have h1 := step 0 (c - a) le_rfl (by linarith) hua.le (piece (fR1 a) (fR1 a) 0 (c - a) le_rfl hua.le
        cR cR fun v hv => ⟨hFR _ (by linarith [hv.1]), hFR _ (by linarith [hv.2])⟩)
      have h2 := step (c - a) u (by linarith) hua.le le_rfl (piece (fR1 a) (fL1 a) (c - a) u (by linarith)
        le_rfl cR cL fun v hv => ⟨hFR _ (by linarith [hv.1]), hFL _ (by linarith [hv.1])⟩)
      linarith

theorem f_nonneg {a t : ℝ} (ha : 0 < a) (ht : 1 ≤ t) : 0 ≤ f a t := by
  rcases ht.lt_or_eq with ht | rfl
  · have ht0 : (0 : ℝ) < t := by linarith
    have h1 := mul_w_le_one ha ht0
    have h2 : w a t ≤ 1 / t := by rw [le_div_iff₀ ht0]; linarith
    have h3 : 1 / t < 1 / (t - 1) := one_div_lt_one_div_of_lt (by linarith) (by linarith)
    exact mul_nonneg (Real.log_nonneg ht.le) (by linarith)
  · simp [f]

/-! ## The antiderivative majorant Psi -/

/-- On `(1, a]`: `Phi t - (t log t - t)/a + (t² log t / 2 - t²/4)/(3 a²)`. -/
noncomputable def PsiL (a t : ℝ) : ℝ :=
  Phi t - (t * Real.log t - t) / a + (t ^ 2 * Real.log t / 2 - t ^ 2 / 4) / (3 * a ^ 2)

/-- On `[a, ∞)`: `-(log t)/(t-1) + log(t-1) - log t - (a/3)(log t + 1)/t`. -/
noncomputable def PsiR (a t : ℝ) : ℝ :=
  -(Real.log t / (t - 1)) + Real.log (t - 1) - Real.log t - a / 3 * ((Real.log t + 1) / t)

noncomputable def dL (a t : ℝ) : ℝ :=
  Real.log t / t + Real.log t / (t - 1) ^ 2 - Real.log t / a + t * Real.log t / (3 * a ^ 2)

noncomputable def dR (a t : ℝ) : ℝ := Real.log t / (t - 1) ^ 2 + a / 3 * (Real.log t / t ^ 2)

/-- `Psiinf = PsiL a a - PsiR a a`, the value of `Psi` at infinity. -/
noncomputable def Psiinf (a : ℝ) : ℝ := PsiL a a - PsiR a a

noncomputable def Psi (a t : ℝ) : ℝ := if t ≤ a then PsiL a t else PsiR a t + Psiinf a

noncomputable def D (a t : ℝ) : ℝ := if t ≤ a then dL a t else dR a t

theorem hasDerivAt_PsiL {a t : ℝ} (ha : 0 < a) (ht : 1 < t) : HasDerivAt (PsiL a) (dL a t) t := by
  have ht0 : t ≠ 0 := by positivity
  have hlog := Real.hasDerivAt_log ht0
  have h1 := (((hasDerivAt_id' t).mul hlog).sub (hasDerivAt_id' t)).div_const a
  have h2 := (((hasDerivAt_sq (t := t)).mul hlog).div_const 2).sub ((hasDerivAt_sq (t := t)).div_const 4)
  have h := ((hasDerivAt_Phi ht).sub h1).add (h2.div_const (3 * a ^ 2))
  refine h.congr_deriv ?_
  unfold dL
  field_simp
  ring

theorem hasDerivAt_PsiR {a t : ℝ} (ht : 1 < t) : HasDerivAt (PsiR a) (dR a t) t := by
  have ht0 : t ≠ 0 := by positivity
  have ht1 : t - 1 ≠ 0 := by linarith
  have hlog := Real.hasDerivAt_log ht0
  have hid1 : HasDerivAt (fun x : ℝ => x - 1) 1 t := (hasDerivAt_id' t).sub_const 1
  have h := ((((hlog.div hid1 ht1).neg).add (hid1.log ht1)).sub hlog).sub
    (((hlog.add_const 1).div (hasDerivAt_id' t) ht0).const_mul (a / 3))
  refine h.congr_deriv ?_
  unfold dR
  field_simp
  ring

theorem dL_eq_dR {a : ℝ} (ha : 1 < a) : dL a a = dR a a := by
  have ha0 : a ≠ 0 := by positivity
  unfold dL dR
  field_simp
  ring

theorem hasDerivAt_Psi {a t : ℝ} (ha : 1 < a) (ht : 1 < t) : HasDerivAt (Psi a) (D a t) t :=
  hasDerivAt_glue (lo := 1) (GRf := fun x => PsiR a x + Psiinf a) ha
    (fun x hx => by simp [Psi, hx.2])
    (fun x hx => by
      simp only [Psi]
      split_ifs with h
      · have : x = a := le_antisymm h hx
        subst this
        unfold Psiinf
        ring
      · rfl)
    (fun x hx => hasDerivAt_PsiL (by linarith) hx) (fun x hx => (hasDerivAt_PsiR hx).add_const _)
    (dL_eq_dR ha) ht

/-- `f ≤ D` on `(1, ∞)`: the difference is `log t / (t (t - 1)²) ≥ 0`. -/
theorem f_le_D {a t : ℝ} (ha : 1 < a) (ht : 1 < t) : f a t ≤ D a t := by
  have ht0 : (0 : ℝ) < t := by linarith
  have ht1 : (0 : ℝ) < t - 1 := by linarith
  have hpos : 0 ≤ Real.log t / (t * (t - 1) ^ 2) := div_nonneg (Real.log_nonneg ht.le) (by positivity)
  unfold D
  split_ifs with h
  · rw [f_eq_fL (by linarith) ht h]
    have key : dL a t - fL a t = Real.log t / (t * (t - 1) ^ 2) := by
      unfold dL fL g
      field_simp
      ring
    linarith
  · push Not at h
    rw [f_eq_fR ht h.le]
    have key : dR a t - fR a t = Real.log t / (t * (t - 1) ^ 2) := by
      unfold dR fR g
      field_simp
      ring
    linarith

theorem continuousAt_dL {a t : ℝ} (ht : 1 < t) : ContinuousAt (dL a) t := by
  have h0 : t ≠ 0 := (by linarith : (0 : ℝ) < t).ne'
  have hP := continuousAt_Phi_deriv (k := id) continuousAt_id (show (1 : ℝ) < id t from ht)
  have hl := Real.continuousAt_log h0
  show ContinuousAt (fun t => Real.log t / t + Real.log t / (t - 1) ^ 2 - Real.log t / a +
    t * Real.log t / (3 * a ^ 2)) t
  exact (hP.sub (hl.div_const a)).add ((continuousAt_id.mul hl).div_const (3 * a ^ 2))

theorem continuousAt_dR {a t : ℝ} (ht : 1 < t) : ContinuousAt (dR a) t := by
  have h0 : t ≠ 0 := (by linarith : (0 : ℝ) < t).ne'
  have h1 : (t - 1) ^ 2 ≠ 0 := pow_ne_zero 2 (by linarith : (0 : ℝ) < t - 1).ne'
  have hl := Real.continuousAt_log h0
  show ContinuousAt (fun t => Real.log t / (t - 1) ^ 2 + a / 3 * (Real.log t / t ^ 2)) t
  exact (hl.div₀ (by fun_prop) h1).add (continuousAt_const.mul (hl.div₀ (by fun_prop) (pow_ne_zero 2 h0)))

theorem Psi_mono {a : ℝ} (ha : 1 < a) : MonotoneOn (Psi a) (Set.Ioi 1) := by
  have step : ∀ s t : ℝ, 1 < s → s ≤ t → ContinuousOn (D a) (Set.Icc s t) → Psi a s ≤ Psi a t := by
    intro s t hs hst hc
    have hI := HIST1.Route.ftc_sub_eq_integral hst (fun x hx => hasDerivAt_Psi ha (by linarith [hx.1])) hc
    have hn : 0 ≤ ∫ x in s..t, D a x := intervalIntegral.integral_nonneg hst fun x hx => by
      have hx1 : (1 : ℝ) < x := by linarith [hx.1]
      exact le_trans (f_nonneg (by linarith) hx1.le) (f_le_D ha hx1)
    linarith
  have cL : ∀ s t : ℝ, 1 < s → t ≤ a → ContinuousOn (D a) (Set.Icc s t) := by
    intro s t hs hta
    refine ContinuousOn.congr (f := dL a) (fun x hx => (continuousAt_dL (by linarith [hx.1])).continuousWithinAt) ?_
    intro x hx
    exact ite_eq_left (by linarith [hx.2])
  have cR : ∀ s t : ℝ, 1 < s → a ≤ s → ContinuousOn (D a) (Set.Icc s t) := by
    intro s t hs has
    refine ContinuousOn.congr (f := dR a) (fun x hx => (continuousAt_dR (by linarith [hx.1])).continuousWithinAt) ?_
    intro x hx
    rcases (show a ≤ x by linarith [hx.1]).lt_or_eq with h | h
    · exact ite_eq_right (not_le.2 h)
    · rw [← h]
      exact (ite_eq_left le_rfl).trans (dL_eq_dR ha)
  intro s hs t _ hst
  have hs1 : (1 : ℝ) < s := hs
  rcases le_or_gt t a with hta | hta
  · exact step s t hs1 hst (cL s t hs1 hta)
  · rcases le_or_gt s a with hsa | hsa
    · exact le_trans (step s a hs1 hsa (cL s a hs1 le_rfl)) (step a t ha hta.le (cR a t ha le_rfl))
    · exact step s t hs1 hst (cR s t hs1 hsa.le)

theorem PsiR_nonpos {a t : ℝ} (ha : 0 < a) (ht : 1 < t) : PsiR a t ≤ 0 := by
  have ht0 : (0 : ℝ) < t := by linarith
  have h1 : 0 ≤ Real.log t / (t - 1) := div_nonneg (Real.log_nonneg ht.le) (by linarith)
  have h2 : Real.log (t - 1) ≤ Real.log t := Real.log_le_log (by linarith) (by linarith)
  have h3 : 0 ≤ a / 3 * ((Real.log t + 1) / t) :=
    mul_nonneg (by positivity) (div_nonneg (by linarith [Real.log_nonneg ht.le]) ht0.le)
  unfold PsiR
  linarith

theorem Psi_le {a t : ℝ} (ha : 1 < a) (ht : 1 < t) : Psi a t ≤ Psiinf a := by
  have hPa := PsiR_nonpos (a := a) (t := a) (by linarith) ha
  rcases le_or_gt t a with h | h
  · have := Psi_mono ha ht ha h
    have e : Psi a a = PsiL a a := by simp [Psi]
    rw [e] at this
    unfold Psiinf
    linarith
  · have e : Psi a t = PsiR a t + Psiinf a := by simp [Psi, not_le.2 h]
    rw [e]
    linarith [PsiR_nonpos (by linarith : (0 : ℝ) < a) ht]

/-- The midpoint device (S7e) for `f`, in antiderivative form: `6 f(c) ≤ Psi (c + 3) - Psi (c - 3)` for `c ≥ 5`. -/
theorem six_mul_f_le_Psi {a c : ℝ} (ha : 4 ≤ a) (hc : 5 ≤ c) : 6 * f a c ≤ Psi a (c + 3) - Psi a (c - 3) := by
  have ha1 : 1 < a := by linarith
  set ψ : ℝ → ℝ := fun u => Psi a (c + u) - Psi a (c - u) - u * (2 * f a c) with hψ
  have hderiv : ∀ u ∈ Set.Icc (0 : ℝ) 3,
      HasDerivAt ψ (D a (c + u) * 1 - D a (c - u) * (-1) - 2 * f a c) u := by
    intro u hu
    have h1 : 1 < c + u := by linarith [hu.1]
    have h2 : 1 < c - u := by linarith [hu.2]
    have hp := (hasDerivAt_Psi ha1 h1).comp u ((hasDerivAt_id u).const_add c)
    have hm := (hasDerivAt_Psi ha1 h2).comp u ((hasDerivAt_id u).const_sub c)
    exact (hp.sub hm).sub (hasDerivAt_mul_const (2 * f a c))
  have step : ∀ u1 u2 : ℝ, 0 ≤ u1 → u1 ≤ u2 → u2 ≤ 3 →
      ContinuousOn (fun u => D a (c + u) * 1 - D a (c - u) * (-1) - 2 * f a c) (Set.Icc u1 u2) →
      ψ u1 ≤ ψ u2 := by
    intro u1 u2 h1 h12 h2 hcont
    have hI := HIST1.Route.ftc_sub_eq_integral h12 (fun u hu => hderiv u ⟨by linarith [hu.1], by linarith [hu.2]⟩) hcont
    have hn : 0 ≤ ∫ u in u1..u2, (D a (c + u) * 1 - D a (c - u) * (-1) - 2 * f a c) :=
      intervalIntegral.integral_nonneg h12 fun u hu => by
        have h1' : 1 < c + u := by linarith [hu.1]
        have h2' : 1 < c - u := by linarith [hu.2]
        have a1 := f_le_D ha1 h1'
        have a2 := f_le_D ha1 h2'
        have a3 := f_midpoint ha (by linarith [hu.1] : (0 : ℝ) ≤ u) (by linarith [hu.2] : 2 ≤ c - u)
        linarith
    linarith
  have hDL : ∀ t, t ≤ a → D a t = dL a t := fun t ht => ite_eq_left ht
  have hDR : ∀ t, a ≤ t → D a t = dR a t := by
    intro t ht
    rcases ht.lt_or_eq with ht | ht
    · exact ite_eq_right (not_le.2 ht)
    · rw [← ht]
      exact (ite_eq_left le_rfl).trans (dL_eq_dR ha1)
  have cL : ∀ t, 1 < t → ContinuousAt (dL a) t := fun t ht => continuousAt_dL ht
  have cR : ∀ t, 1 < t → ContinuousAt (dR a) t := fun t ht => continuousAt_dR ht
  have piece : ∀ (P Q : ℝ → ℝ) (u1 u2 : ℝ), 0 ≤ u1 → u2 ≤ 3 →
      (∀ t, 1 < t → ContinuousAt P t) → (∀ t, 1 < t → ContinuousAt Q t) →
      (∀ u ∈ Set.Icc u1 u2, D a (c + u) = P (c + u) ∧ D a (c - u) = Q (c - u)) →
      ContinuousOn (fun u => D a (c + u) * 1 - D a (c - u) * (-1) - 2 * f a c) (Set.Icc u1 u2) := by
    intro P Q u1 u2 h1 h2 hP hQ hEq
    refine ContinuousOn.congr (f := fun u => P (c + u) * 1 - Q (c - u) * (-1) - 2 * f a c) ?_ ?_
    · intro u hu
      have hp : ContinuousAt (fun u => P (c + u)) u :=
        (hP (c + u) (by linarith [hu.1])).comp_of_eq (by fun_prop) rfl
      have hq : ContinuousAt (fun u => Q (c - u)) u :=
        (hQ (c - u) (by linarith [hu.2])).comp_of_eq (by fun_prop) rfl
      exact (((hp.mul continuousAt_const).sub (hq.mul continuousAt_const)).sub
        continuousAt_const).continuousWithinAt
    · intro u hu
      simp only [(hEq u hu).1, (hEq u hu).2]
  have e3 : ψ 3 = Psi a (c + 3) - Psi a (c - 3) - 3 * (2 * f a c) := rfl
  have e0 : ψ 0 = 0 := by simp [hψ]
  rcases le_or_gt c a with hca | hca
  · rcases le_or_gt 3 (a - c) with hua | hua
    · have := step 0 3 le_rfl (by norm_num) le_rfl (piece (dL a) (dL a) 0 3 le_rfl le_rfl cL cL
        fun u hu => ⟨hDL _ (by linarith [hu.2]), hDL _ (by linarith [hu.1])⟩)
      linarith
    · have h1 := step 0 (a - c) le_rfl (by linarith) hua.le (piece (dL a) (dL a) 0 (a - c) le_rfl hua.le
        cL cL fun u hu => ⟨hDL _ (by linarith [hu.2]), hDL _ (by linarith [hu.1])⟩)
      have h2 := step (a - c) 3 (by linarith) hua.le le_rfl (piece (dR a) (dL a) (a - c) 3 (by linarith)
        le_rfl cR cL fun u hu => ⟨hDR _ (by linarith [hu.1]), hDL _ (by linarith [hu.1])⟩)
      linarith
  · rcases le_or_gt 3 (c - a) with hua | hua
    · have := step 0 3 le_rfl (by norm_num) le_rfl (piece (dR a) (dR a) 0 3 le_rfl le_rfl cR cR
        fun u hu => ⟨hDR _ (by linarith [hu.1]), hDR _ (by linarith [hu.2])⟩)
      linarith
    · have h1 := step 0 (c - a) le_rfl (by linarith) hua.le (piece (dR a) (dR a) 0 (c - a) le_rfl hua.le
        cR cR fun u hu => ⟨hDR _ (by linarith [hu.1]), hDR _ (by linarith [hu.2])⟩)
      have h2 := step (c - a) 3 (by linarith) hua.le le_rfl (piece (dR a) (dL a) (c - a) 3 (by linarith)
        le_rfl cR cL fun u hu => ⟨hDR _ (by linarith [hu.1]), hDL _ (by linarith [hu.1])⟩)
      linarith

theorem sum_f_five_le {a : ℝ} (ha : 4 ≤ a) (J : ℕ) :
    ∑ j ∈ range J, f a (6 * (j : ℝ) + 5) ≤ (Psiinf a - Psi a 2) / 6 := by
  have key : ∀ J : ℕ, ∑ j ∈ range J, f a (6 * (j : ℝ) + 5) ≤ (Psi a (6 * (J : ℝ) + 2) - Psi a 2) / 6 := by
    intro J
    induction J with
    | zero => simp
    | succ J ih =>
      rw [sum_range_succ]
      have hJ : (0 : ℝ) ≤ J := Nat.cast_nonneg J
      have h := six_mul_f_le_Psi (c := 6 * (J : ℝ) + 5) ha (by linarith)
      rw [show 6 * (J : ℝ) + 5 + 3 = 6 * ((J : ℝ) + 1) + 2 by ring,
        show 6 * (J : ℝ) + 5 - 3 = 6 * (J : ℝ) + 2 by ring] at h
      push_cast
      linarith
  have hJ : (0 : ℝ) ≤ J := Nat.cast_nonneg J
  have := Psi_le (a := a) (t := 6 * (J : ℝ) + 2) (by linarith) (by linarith)
  linarith [key J]

theorem sum_f_seven_le {a : ℝ} (ha : 4 ≤ a) (J : ℕ) :
    ∑ j ∈ range J, f a (6 * (j : ℝ) + 7) ≤ (Psiinf a - Psi a 4) / 6 := by
  have key : ∀ J : ℕ, ∑ j ∈ range J, f a (6 * (j : ℝ) + 7) ≤ (Psi a (6 * (J : ℝ) + 4) - Psi a 4) / 6 := by
    intro J
    induction J with
    | zero => simp
    | succ J ih =>
      rw [sum_range_succ]
      have hJ : (0 : ℝ) ≤ J := Nat.cast_nonneg J
      have h := six_mul_f_le_Psi (c := 6 * (J : ℝ) + 7) ha (by linarith)
      rw [show 6 * (J : ℝ) + 7 + 3 = 6 * ((J : ℝ) + 1) + 4 by ring,
        show 6 * (J : ℝ) + 7 - 3 = 6 * (J : ℝ) + 4 by ring] at h
      push_cast
      linarith
  have hJ : (0 : ℝ) ≤ J := Nat.cast_nonneg J
  have := Psi_le (a := a) (t := 6 * (J : ℝ) + 4) (by linarith) (by linarith)
  linarith [key J]

/-! ## The wheel for a nonnegative function (as `HIST1.sum_primesLE_g_le_W`) -/

theorem sum_primesLE_le_wheel (F : ℝ → ℝ) (hF : ∀ t : ℝ, 1 ≤ t → 0 ≤ F t) (N : ℕ) :
    ∑ p ∈ Nat.primesLE N, F p ≤ F 2 + F 3 + ∑ j ∈ range ((N + 1) / 6), F (6 * (j : ℝ) + 5)
      + ∑ j ∈ range ((N - 1) / 6), F (6 * (j : ℝ) + 7) := by
  set T5 : Finset ℕ := (range ((N + 1) / 6)).image (fun j => 6 * j + 5) with hT5
  set T7 : Finset ℕ := (range ((N - 1) / 6)).image (fun j => 6 * j + 7) with hT7
  have hsub : Nat.primesLE N ⊆ ({2, 3} ∪ T5) ∪ T7 := by
    intro p hp
    rw [Nat.primesLE, Nat.mem_primesBelow] at hp
    obtain ⟨hpN, hpp⟩ := hp
    have h2 := hpp.two_le
    simp only [mem_union, mem_insert, mem_singleton, hT5, hT7, mem_image, mem_range]
    by_cases hsmall : p ≤ 4
    · have : p ≠ 4 := by
        rintro rfl
        rcases hpp.eq_one_or_self_of_dvd 2 (by norm_num) with h | h <;> omega
      omega
    · rcases prime_mod_six hpp (by omega) with h | h
      · right
        exact ⟨p / 6 - 1, by omega, by omega⟩
      · left; right
        exact ⟨p / 6, by omega, by omega⟩
  have hnn : ∀ i ∈ ({2, 3} ∪ T5) ∪ T7, i ∉ Nat.primesLE N → 0 ≤ F (i : ℝ) := by
    intro i hi _
    simp only [mem_union, mem_insert, mem_singleton, hT5, hT7, mem_image, mem_range] at hi
    apply hF
    have : 1 ≤ i := by
      rcases hi with (h | h) | ⟨j, _, h⟩ | ⟨j, _, h⟩ <;> omega
    exact_mod_cast this
  have hd1 : Disjoint ({2, 3} : Finset ℕ) T5 := by
    rw [disjoint_left]
    intro x hx hy
    simp only [mem_insert, mem_singleton, hT5, mem_image] at hx hy
    obtain ⟨j, _, rfl⟩ := hy
    omega
  have hd2 : Disjoint ({2, 3} ∪ T5) T7 := by
    rw [disjoint_left]
    intro x hx hy
    simp only [mem_union, mem_insert, mem_singleton, hT5, hT7, mem_image] at hx hy
    obtain ⟨j, _, rfl⟩ := hy
    rcases hx with (h | h) | ⟨k, _, hk⟩ <;> omega
  calc ∑ p ∈ Nat.primesLE N, F p
      ≤ ∑ p ∈ ({2, 3} ∪ T5) ∪ T7, F p := sum_le_sum_of_subset_of_nonneg hsub hnn
    _ = F 2 + F 3 + ∑ j ∈ range ((N + 1) / 6), F (6 * (j : ℝ) + 5)
          + ∑ j ∈ range ((N - 1) / 6), F (6 * (j : ℝ) + 7) := by
        rw [sum_union hd2, sum_union hd1, sum_pair (by norm_num), hT5, hT7,
          sum_image (by intro x _ y _ h; simpa using h),
          sum_image (by intro x _ y _ h; simpa using h)]
        push_cast
        ring

/-! ## (H7.4) -/

/-- `C_p(a) = ∑_{primes l < p} log l (1/(l-1) - w_a(l))` (proof 7.3). -/
noncomputable def Cp (a : ℝ) (p : ℕ) : ℝ :=
  ∑ l ∈ Nat.primesBelow p, Real.log l * (1 / ((l : ℝ) - 1) - w a l)

theorem Cp_le_wheel {a : ℝ} (ha : 4 ≤ a) (p : ℕ) :
    Cp a p ≤ f a 2 + f a 3 + (2 * Psiinf a - Psi a 2 - Psi a 4) / 6 := by
  have ha0 : 0 < a := by linarith
  have hsub : Nat.primesBelow p ⊆ Nat.primesLE p := by
    intro l hl
    rw [Nat.mem_primesBelow] at hl
    rw [Nat.primesLE, Nat.mem_primesBelow]
    exact ⟨by omega, hl.2⟩
  have hC : Cp a p = ∑ l ∈ Nat.primesBelow p, f a l := rfl
  have h1 : Cp a p ≤ ∑ l ∈ Nat.primesLE p, f a l := by
    rw [hC]
    refine sum_le_sum_of_subset_of_nonneg hsub fun l _ _ => ?_
    rcases Nat.eq_zero_or_pos l with h | h
    · subst h; simp [f]
    · exact f_nonneg ha0 (by exact_mod_cast h)
  have h2 := sum_primesLE_le_wheel (f a) (fun t ht => f_nonneg ha0 ht) p
  have h5 := sum_f_five_le ha ((p + 1) / 6)
  have h7 := sum_f_seven_le ha ((p - 1) / 6)
  linarith

theorem Psiinf_eq {a : ℝ} (ha : 1 < a) : Psiinf a = (Real.log a ^ 2 - Real.log a) / 2 + 5 / 4 := by
  have ha0 : a ≠ 0 := by positivity
  have ha1 : a - 1 ≠ 0 := by linarith
  unfold Psiinf PsiL PsiR Phi
  field_simp
  ring

/-- `log 3 < 1.1`, from the exponential series: six terms at `x = 1.1` sum to more than `3` (proof l.18 (ii)). -/
theorem log_three_lt : Real.log 3 < 1.1 := by
  have h := Real.sum_le_exp_of_nonneg (x := 1.1) (by norm_num) 6
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  linarith

/-- **(H7.4)** (proof 7.4; van Dijk's Lemma 1, second part): `C_p(a) ≤ (log² a - log a + 11)/6` for `a ≥ 4`. -/
theorem Cp_le {a : ℝ} (ha : 4 ≤ a) (p : ℕ) :
    Cp a p ≤ (Real.log a ^ 2 - Real.log a + 11) / 6 := by
  have ha0 : 0 < a := by linarith
  have ha1 : 1 < a := by linarith
  have hw := Cp_le_wheel ha p
  have hf2 : f a 2 = Real.log 2 - Real.log 2 / a + 2 * Real.log 2 / (3 * a ^ 2) := by
    rw [f, w_of_le (by linarith)]; field_simp; ring
  have hf3 : f a 3 = Real.log 3 / 2 - Real.log 3 / a + Real.log 3 / a ^ 2 := by
    rw [f, w_of_le (by linarith)]; field_simp; ring
  have hP2 : Psi a 2 = Real.log 2 ^ 2 / 2 - 2 * Real.log 2 - (2 * Real.log 2 - 2) / a
      + (2 * Real.log 2 - 1) / (3 * a ^ 2) := by
    rw [show Psi a 2 = PsiL a 2 by simp [Psi, show (2 : ℝ) ≤ a by linarith], PsiL, Phi_two]; ring
  have hP4 : Psi a 4 = 2 * Real.log 2 ^ 2 - 8 / 3 * Real.log 2 + Real.log 3 - (8 * Real.log 2 - 4) / a
      + (16 * Real.log 2 - 4) / (3 * a ^ 2) := by
    rw [show Psi a 4 = PsiL a 4 by simp [Psi, ha], PsiL, Phi_four, log_four]; ring
  rw [hf2, hf3, hP2, hP4, Psiinf_eq ha1] at hw
  set c1 := 2 / 3 * Real.log 2 - Real.log 3 - 1 with hc1
  set c2 := Real.log 3 - 1 / 3 * Real.log 2 + 5 / 18 with hc2
  set K0 := 16 / 9 * Real.log 2 + 1 / 3 * Real.log 3 + 5 / 12 * (1 - Real.log 2 ^ 2) with hK0
  have key : Real.log 2 - Real.log 2 / a + 2 * Real.log 2 / (3 * a ^ 2) +
      (Real.log 3 / 2 - Real.log 3 / a + Real.log 3 / a ^ 2) +
      (2 * ((Real.log a ^ 2 - Real.log a) / 2 + 5 / 4) -
        (Real.log 2 ^ 2 / 2 - 2 * Real.log 2 - (2 * Real.log 2 - 2) / a + (2 * Real.log 2 - 1) / (3 * a ^ 2)) -
        (2 * Real.log 2 ^ 2 - 8 / 3 * Real.log 2 + Real.log 3 - (8 * Real.log 2 - 4) / a +
          (16 * Real.log 2 - 4) / (3 * a ^ 2))) / 6 =
      (Real.log a ^ 2 - Real.log a) / 6 + K0 + (c1 * a + c2) / a ^ 2 := by
    rw [hK0, hc1, hc2]
    field_simp
    ring
  have l2a := Real.log_two_gt_d9
  have l2b := Real.log_two_lt_d9
  have l3a := log_three_lt
  have l3b : Real.log 2 < Real.log 3 := Real.log_lt_log (by norm_num) (by norm_num)
  have hK : K0 < 11 / 6 := by
    rw [hK0]
    nlinarith
  have hc : c1 * a + c2 ≤ 0 := by
    rw [hc1, hc2]
    nlinarith
  have : (c1 * a + c2) / a ^ 2 ≤ 0 := div_nonpos_of_nonpos_of_nonneg hc (by positivity)
  linarith

end H7

end HIST1
