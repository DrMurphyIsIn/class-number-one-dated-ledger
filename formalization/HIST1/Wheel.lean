import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.NumberTheory.PrimeCounting
import HIST1.Route.FTC

/-!
# HIST1.Wheel: the function g and the mod-6 wheel (proof v3.2, 4.1)

Transcribes section 4.1 of the HIST-1 proof (proof v3.2, md5 eeb7fdaf).

* `HIST1.g t = log t / (t - 1)`, with the integral identity `g t = ∫₀¹ dv / (1 + v (t - 1))` (`HIST1.g_eq_integral`),
  from which `g` is midpoint convex on `(1, ∞)` (`HIST1.g_midpoint`): the integrand is convex in `t` for each `v`.
* The midpoint device (S7e) is applied in its antiderivative form: with `HIST1.Phi`, an antiderivative of
  `log t / t + log t / (t - 1)²`, which dominates `g` (`HIST1.g_le_Phi_deriv`), one has
  `6 g(c) ≤ Phi (c + 3) - Phi (c - 3)` (`HIST1.six_mul_g_le_Phi`). The proof's two steps
  `∫_{c-3}^{c+3} g ≥ 6 g(c)` and `∫_a^Y g ≤ (log² Y - log² a)/2 + J(a)` with `J(a) ≤ ∫_a^∞ log t / (t - 1)²` are here
  one step: `Phi` is `log² t / 2` plus the antiderivative `-(log t)/(t-1) + log((t-1)/t)` of `log t / (t - 1)²` that
  the proof uses for its bound on `J`.
* Monotonicity, in `HIST1.Phi_mono` and in the step of `HIST1.six_mul_g_le_Phi`, is read off the FTC identity
  `HIST1.Route.ftc_sub_eq_integral` (S7b) and the sign of the integrand (S7e).
* The wheel `HIST1.W y = g 2 + g 3 + ∑_{6j+5 ≤ y} g(6j+5) + ∑_{6j+7 ≤ y} g(6j+7)`, the bound
  `∑_{p ≤ y prime} g p ≤ W y` (`HIST1.sum_primesLE_g_le_W`), the bound (H4.1)-(H4.2) in the form
  `W y ≤ log² (y + 3) / 6 + c6bar` (`HIST1.W_le`) and `∑_{p ≤ y} g p ≤ (log y + 3 / y)² / 6 + c6bar`
  (`HIST1.sum_primesLE_g_le`), with `c6bar = (16/9) log 2 + (1/3) log 3 - (5/12) log² 2` (`HIST1.c6bar`).

The constant is the proof's `c6bar`; the named constant `c6` (through `J(2)`, `J(4)`) is not formalized, and every
statement is the `c6bar` form, which the proof states also holds (4.3, Status).
-/

set_option autoImplicit false

open intervalIntegral

namespace HIST1

/-- `g(t) = log t / (t - 1)` (proof 4.1). -/
noncomputable def g (t : ℝ) : ℝ := Real.log t / (t - 1)

/-- `c6bar = (16/9) log 2 + (1/3) log 3 - (5/12) log² 2` (proof 4.1). -/
noncomputable def c6bar : ℝ := 16 / 9 * Real.log 2 + 1 / 3 * Real.log 3 - 5 / 12 * Real.log 2 ^ 2

theorem g_nonneg {t : ℝ} (ht : 1 ≤ t) : 0 ≤ g t :=
  div_nonneg (Real.log_nonneg ht) (by linarith)

theorem g_two : g 2 = Real.log 2 := by
  norm_num [g]

theorem g_three : g 3 = Real.log 3 / 2 := by
  norm_num [g]

/-! ## The integral identity and midpoint convexity of g -/

theorem intervalIntegrable_kernel {t : ℝ} (ht : 1 < t) :
    IntervalIntegrable (fun v : ℝ => (1 + v * (t - 1))⁻¹) MeasureTheory.volume 0 1 := by
  apply ContinuousOn.intervalIntegrable
  apply ContinuousOn.inv₀ (by fun_prop)
  intro v hv
  rw [Set.uIcc_of_le zero_le_one] at hv
  have : 0 ≤ v * (t - 1) := mul_nonneg hv.1 (by linarith)
  exact (by linarith : (0 : ℝ) < 1 + v * (t - 1)).ne'

/-- The integral identity of proof 4.1: `∫₀¹ dv / (1 + v (t - 1)) = g t` for `t > 1`. -/
theorem g_eq_integral {t : ℝ} (ht : 1 < t) : g t = ∫ v in (0 : ℝ)..1, (1 + v * (t - 1))⁻¹ := by
  have ht1 : t - 1 ≠ 0 := by linarith
  have h : (fun v : ℝ => (1 + v * (t - 1))⁻¹) = fun v => ((t - 1) * v + 1)⁻¹ := by
    funext v; ring_nf
  have hc := intervalIntegral.integral_comp_mul_add (a := 0) (b := 1) (fun x : ℝ => x⁻¹) ht1 1
  rw [h, hc]
  simp only [mul_zero, zero_add, mul_one, sub_add_cancel, smul_eq_mul]
  rw [integral_inv_of_pos one_pos (by linarith), div_one, g, div_eq_inv_mul]

/-- `2/a ≤ 1/(a - d) + 1/(a + d)` for `a - d, a + d > 0`: the pointwise convexity of the integrand. -/
theorem two_mul_inv_le {a d : ℝ} (h1 : 0 < a - d) (h2 : 0 < a + d) :
    2 * a⁻¹ ≤ (a - d)⁻¹ + (a + d)⁻¹ := by
  have ha : 0 < a := by linarith
  have key : (a - d)⁻¹ + (a + d)⁻¹ - 2 * a⁻¹ = 2 * d ^ 2 / (a * (a - d) * (a + d)) := by
    field_simp
    ring
  have : 0 ≤ 2 * d ^ 2 / (a * (a - d) * (a + d)) := by positivity
  linarith

/-- Midpoint convexity of `g` on `(1, ∞)` (proof 4.1, "integrating over v preserves" convexity). -/
theorem g_midpoint {c u : ℝ} (hu : 0 ≤ u) (h : 1 < c - u) : 2 * g c ≤ g (c - u) + g (c + u) := by
  have hc : 1 < c := by linarith
  have hcu : 1 < c + u := by linarith
  rw [g_eq_integral hc, g_eq_integral h, g_eq_integral hcu,
    ← intervalIntegral.integral_add (intervalIntegrable_kernel h) (intervalIntegrable_kernel hcu),
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on zero_le_one ((intervalIntegrable_kernel hc).const_mul 2)
    ((intervalIntegrable_kernel h).add (intervalIntegrable_kernel hcu)) fun v hv => ?_
  have hv0 : 0 ≤ v := hv.1
  have h1 : 0 < (1 + v * (c - 1)) - v * u := by nlinarith
  have h2 : 0 < (1 + v * (c - 1)) + v * u := by nlinarith
  have key := two_mul_inv_le h1 h2
  have e1 : (1 + v * (c - 1)) - v * u = 1 + v * (c - u - 1) := by ring
  have e2 : (1 + v * (c - 1)) + v * u = 1 + v * (c + u - 1) := by ring
  rw [e1, e2] at key
  exact key

/-! ## The antiderivative Phi and the midpoint device -/

/-- `Phi t = log² t / 2 - log t / (t - 1) + log (t - 1) - log t`; `Phi' = log t / t + log t / (t - 1)²`. -/
noncomputable def Phi (t : ℝ) : ℝ :=
  Real.log t ^ 2 / 2 - Real.log t / (t - 1) + Real.log (t - 1) - Real.log t

theorem hasDerivAt_Phi {t : ℝ} (ht : 1 < t) :
    HasDerivAt Phi (Real.log t / t + Real.log t / (t - 1) ^ 2) t := by
  have ht0 : t ≠ 0 := by positivity
  have ht1 : t - 1 ≠ 0 := by linarith
  have hlog := Real.hasDerivAt_log ht0
  have hid1 : HasDerivAt (fun x : ℝ => x - 1) 1 t := (hasDerivAt_id t).sub_const 1
  have hlog1 := hid1.log ht1
  have hsq := hlog.pow 2
  have hdiv := hlog.div hid1 ht1
  have hall := (((hsq.div_const 2).sub hdiv).add hlog1).sub hlog
  convert hall using 1
  · funext x
    simp only [Phi, Pi.sub_apply, Pi.add_apply, Pi.div_apply, Pi.pow_apply]
  · field_simp
    ring

/-- `g ≤ Phi'` on `(1, ∞)`: the difference is `log t / (t (t - 1)²) ≥ 0`. -/
theorem g_le_Phi_deriv {t : ℝ} (ht : 1 < t) : g t ≤ Real.log t / t + Real.log t / (t - 1) ^ 2 := by
  have ht0 : 0 < t := by linarith
  have ht1 : 0 < t - 1 := by linarith
  have key : Real.log t / t + Real.log t / (t - 1) ^ 2 - g t = Real.log t / (t * (t - 1) ^ 2) := by
    unfold g
    field_simp
    ring
  have : 0 ≤ Real.log t / (t * (t - 1) ^ 2) := div_nonneg (Real.log_nonneg ht.le) (by positivity)
  linarith

/-- `Phi'` is continuous at `u` along any `k` continuous at `u` with `k u > 1` (plumbing for the FTC steps). -/
theorem continuousAt_Phi_deriv {k : ℝ → ℝ} {u : ℝ} (hk : ContinuousAt k u) (h1 : 1 < k u) :
    ContinuousAt (fun v => Real.log (k v) / k v + Real.log (k v) / (k v - 1) ^ 2) u := by
  have h0 : k u ≠ 0 := (by linarith : (0 : ℝ) < k u).ne'
  have h2 : (k u - 1) ^ 2 ≠ 0 := pow_ne_zero 2 (by linarith : (0 : ℝ) < k u - 1).ne'
  exact ((hk.log h0).div₀ hk h0).add ((hk.log h0).div₀ ((hk.sub continuousAt_const).pow 2) h2)

/-- `Phi b - Phi a = ∫_a^b Phi' ≥ 0`, since `Phi' ≥ g ≥ 0` on `(1, ∞)`. -/
theorem Phi_mono {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) : Phi a ≤ Phi b := by
  have hd : ∀ x ∈ Set.Icc a b, HasDerivAt Phi (Real.log x / x + Real.log x / (x - 1) ^ 2) x :=
    fun x hx => hasDerivAt_Phi (by linarith [hx.1])
  have hc : ContinuousOn (fun x : ℝ => Real.log x / x + Real.log x / (x - 1) ^ 2) (Set.Icc a b) :=
    fun x hx => (continuousAt_Phi_deriv (k := id) continuousAt_id
      (show (1 : ℝ) < x by linarith [hx.1])).continuousWithinAt
  have hI := HIST1.Route.ftc_sub_eq_integral hab hd hc
  have hn : 0 ≤ ∫ x in a..b, (Real.log x / x + Real.log x / (x - 1) ^ 2) :=
    intervalIntegral.integral_nonneg hab fun x hx => by
      have hx1 : (1 : ℝ) < x := by linarith [hx.1]
      have := g_le_Phi_deriv hx1
      have := g_nonneg hx1.le
      linarith
  linarith

theorem Phi_le {Y : ℝ} (hY : 1 < Y) : Phi Y ≤ Real.log Y ^ 2 / 2 := by
  have h1 : 0 ≤ Real.log Y / (Y - 1) := div_nonneg (Real.log_nonneg hY.le) (by linarith)
  have h2 : Real.log (Y - 1) ≤ Real.log Y := Real.log_le_log (by linarith) (by linarith)
  unfold Phi
  linarith

theorem log_four : Real.log 4 = 2 * Real.log 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
  norm_num

theorem Phi_two : Phi 2 = Real.log 2 ^ 2 / 2 - 2 * Real.log 2 := by
  norm_num [Phi]
  ring

theorem Phi_four : Phi 4 = 2 * Real.log 2 ^ 2 - 8 / 3 * Real.log 2 + Real.log 3 := by
  unfold Phi
  rw [show (4 : ℝ) - 1 = 3 by norm_num, log_four]
  ring

/-- The midpoint device (S7e) in antiderivative form: `6 g(c) ≤ Phi (c + 3) - Phi (c - 3)` for `c > 4`. -/
theorem six_mul_g_le_Phi {c : ℝ} (hc : 4 < c) : 6 * g c ≤ Phi (c + 3) - Phi (c - 3) := by
  set ψ : ℝ → ℝ := fun u => Phi (c + u) - Phi (c - u) - u * (2 * g c) with hψ
  have hderiv : ∀ u ∈ Set.Icc (0 : ℝ) 3,
      HasDerivAt ψ ((Real.log (c + u) / (c + u) + Real.log (c + u) / (c + u - 1) ^ 2) * 1 -
        (Real.log (c - u) / (c - u) + Real.log (c - u) / (c - u - 1) ^ 2) * (-1) - 2 * g c) u := by
    intro u hu
    have h1 : 1 < c + u := by linarith [hu.1]
    have h2 : 1 < c - u := by linarith [hu.2]
    have hp := (hasDerivAt_Phi h1).comp u ((hasDerivAt_id u).const_add c)
    have hm := (hasDerivAt_Phi h2).comp u ((hasDerivAt_id u).const_sub c)
    exact (hp.sub hm).sub (hasDerivAt_mul_const (2 * g c))
  have hcont : ContinuousOn (fun u : ℝ => (Real.log (c + u) / (c + u) + Real.log (c + u) / (c + u - 1) ^ 2) * 1 -
      (Real.log (c - u) / (c - u) + Real.log (c - u) / (c - u - 1) ^ 2) * (-1) - 2 * g c) (Set.Icc 0 3) := by
    intro u hu
    have h1 : 1 < c + u := by linarith [hu.1]
    have h2 : 1 < c - u := by linarith [hu.2]
    have hp := continuousAt_Phi_deriv (k := fun v => c + v) (by fun_prop) h1
    have hm := continuousAt_Phi_deriv (k := fun v => c - v) (by fun_prop) h2
    exact (((hp.mul continuousAt_const).sub (hm.mul continuousAt_const)).sub continuousAt_const).continuousWithinAt
  -- ψ 3 - ψ 0 = ∫_0^3 ψ' ≥ 0: Phi' ≥ g at c ± u, and g(c + u) + g(c - u) ≥ 2 g(c) (S7e)
  have hI := HIST1.Route.ftc_sub_eq_integral (by norm_num : (0 : ℝ) ≤ 3) hderiv hcont
  have hn : 0 ≤ ∫ u in (0 : ℝ)..3, ((Real.log (c + u) / (c + u) + Real.log (c + u) / (c + u - 1) ^ 2) * 1 -
      (Real.log (c - u) / (c - u) + Real.log (c - u) / (c - u - 1) ^ 2) * (-1) - 2 * g c) :=
    intervalIntegral.integral_nonneg (by norm_num) fun u hu => by
      have h1 : 1 < c + u := by linarith [hu.1]
      have h2 : 1 < c - u := by linarith [hu.2]
      have a1 := g_le_Phi_deriv h1
      have a2 := g_le_Phi_deriv h2
      have a3 := g_midpoint hu.1 h2
      linarith
  have e3 : ψ 3 = Phi (c + 3) - Phi (c - 3) - 3 * (2 * g c) := rfl
  have e0 : ψ 0 = 0 := by simp [hψ]
  linarith

/-! ## Telescoping over the two classes -/

theorem sum_g_five_le (J : ℕ) :
    ∑ j ∈ Finset.range J, g (6 * (j : ℝ) + 5) ≤ (Phi (6 * (J : ℝ) + 2) - Phi 2) / 6 := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [Finset.sum_range_succ]
    have hJ : (0 : ℝ) ≤ J := Nat.cast_nonneg J
    have h := six_mul_g_le_Phi (c := 6 * (J : ℝ) + 5) (by linarith)
    rw [show 6 * (J : ℝ) + 5 + 3 = 6 * ((J : ℝ) + 1) + 2 by ring,
      show 6 * (J : ℝ) + 5 - 3 = 6 * (J : ℝ) + 2 by ring] at h
    push_cast
    linarith

theorem sum_g_seven_le (J : ℕ) :
    ∑ j ∈ Finset.range J, g (6 * (j : ℝ) + 7) ≤ (Phi (6 * (J : ℝ) + 4) - Phi 4) / 6 := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [Finset.sum_range_succ]
    have hJ : (0 : ℝ) ≤ J := Nat.cast_nonneg J
    have h := six_mul_g_le_Phi (c := 6 * (J : ℝ) + 7) (by linarith)
    rw [show 6 * (J : ℝ) + 7 + 3 = 6 * ((J : ℝ) + 1) + 4 by ring,
      show 6 * (J : ℝ) + 7 - 3 = 6 * (J : ℝ) + 4 by ring] at h
    push_cast
    linarith

/-! ## The wheel -/

/-- The wheel (proof 4.1): `W y = g 2 + g 3 + ∑_{j ≥ 0, 6j+5 ≤ y} g(6j+5) + ∑_{j ≥ 0, 6j+7 ≤ y} g(6j+7)`. The `j` range
over `range (⌊y⌋₊ + 1)`, which contains every `j` with `6 j + 5 ≤ y`. -/
noncomputable def W (y : ℝ) : ℝ :=
  g 2 + g 3 + ∑ j ∈ (Finset.range (⌊y⌋₊ + 1)).filter (fun j : ℕ => 6 * (j : ℝ) + 5 ≤ y), g (6 * (j : ℝ) + 5)
    + ∑ j ∈ (Finset.range (⌊y⌋₊ + 1)).filter (fun j : ℕ => 6 * (j : ℝ) + 7 ≤ y), g (6 * (j : ℝ) + 7)

theorem filter_five_eq {y : ℝ} (hy : 0 ≤ y) :
    (Finset.range (⌊y⌋₊ + 1)).filter (fun j : ℕ => 6 * (j : ℝ) + 5 ≤ y) = Finset.range ((⌊y⌋₊ + 1) / 6) := by
  ext j
  simp only [Finset.mem_filter, Finset.mem_range]
  have : (6 * (j : ℝ) + 5 ≤ y) ↔ 6 * j + 5 ≤ ⌊y⌋₊ := by
    rw [Nat.le_floor_iff hy]
    push_cast
    exact Iff.rfl
  rw [this]
  omega

theorem filter_seven_eq {y : ℝ} (hy : 0 ≤ y) :
    (Finset.range (⌊y⌋₊ + 1)).filter (fun j : ℕ => 6 * (j : ℝ) + 7 ≤ y) = Finset.range ((⌊y⌋₊ - 1) / 6) := by
  ext j
  simp only [Finset.mem_filter, Finset.mem_range]
  have : (6 * (j : ℝ) + 7 ≤ y) ↔ 6 * j + 7 ≤ ⌊y⌋₊ := by
    rw [Nat.le_floor_iff hy]
    push_cast
    exact Iff.rfl
  rw [this]
  omega

theorem W_eq {y : ℝ} (hy : 0 ≤ y) :
    W y = g 2 + g 3 + ∑ j ∈ Finset.range ((⌊y⌋₊ + 1) / 6), g (6 * (j : ℝ) + 5)
      + ∑ j ∈ Finset.range ((⌊y⌋₊ - 1) / 6), g (6 * (j : ℝ) + 7) := by
  rw [W, filter_five_eq hy, filter_seven_eq hy]

/-- A prime `p ≥ 5` is `1` or `5` mod `6`. -/
theorem prime_mod_six {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) : p % 6 = 1 ∨ p % 6 = 5 := by
  have h2 : p % 2 ≠ 0 := by
    intro h
    rcases hp.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero h) with h' | h' <;> omega
  have h3 : p % 3 ≠ 0 := by
    intro h
    rcases hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h) with h' | h' <;> omega
  omega

/-- Every prime `≤ y` occurs in the wheel, and the other wheel terms are `≥ 0` (proof 4.1). -/
theorem sum_primesLE_g_le_W {y : ℝ} (hy : 3 ≤ y) : ∑ p ∈ Nat.primesLE ⌊y⌋₊, g p ≤ W y := by
  have hy0 : 0 ≤ y := by linarith
  rw [W_eq hy0]
  set N := ⌊y⌋₊ with hN
  set T5 : Finset ℕ := (Finset.range ((N + 1) / 6)).image (fun j => 6 * j + 5) with hT5
  set T7 : Finset ℕ := (Finset.range ((N - 1) / 6)).image (fun j => 6 * j + 7) with hT7
  have hsub : Nat.primesLE N ⊆ ({2, 3} ∪ T5) ∪ T7 := by
    intro p hp
    rw [Nat.primesLE, Nat.mem_primesBelow] at hp
    obtain ⟨hpN, hpp⟩ := hp
    have h2 := hpp.two_le
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, hT5, hT7, Finset.mem_image,
      Finset.mem_range]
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
  have hnn : ∀ i ∈ ({2, 3} ∪ T5) ∪ T7, i ∉ Nat.primesLE N → 0 ≤ g (i : ℝ) := by
    intro i hi _
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, hT5, hT7, Finset.mem_image,
      Finset.mem_range] at hi
    apply g_nonneg
    have : 1 ≤ i := by
      rcases hi with (h | h) | ⟨j, _, h⟩ | ⟨j, _, h⟩ <;> omega
    exact_mod_cast this
  have hd1 : Disjoint ({2, 3} : Finset ℕ) T5 := by
    rw [Finset.disjoint_left]
    intro a ha hb
    simp only [Finset.mem_insert, Finset.mem_singleton, hT5, Finset.mem_image] at ha hb
    obtain ⟨j, _, rfl⟩ := hb
    omega
  have hd2 : Disjoint ({2, 3} ∪ T5) T7 := by
    rw [Finset.disjoint_left]
    intro a ha hb
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, hT5, hT7, Finset.mem_image] at ha hb
    obtain ⟨j, _, rfl⟩ := hb
    rcases ha with (h | h) | ⟨k, _, hk⟩ <;> omega
  calc ∑ p ∈ Nat.primesLE N, g p
      ≤ ∑ p ∈ ({2, 3} ∪ T5) ∪ T7, g p := Finset.sum_le_sum_of_subset_of_nonneg hsub hnn
    _ = g 2 + g 3 + ∑ j ∈ Finset.range ((N + 1) / 6), g (6 * (j : ℝ) + 5)
          + ∑ j ∈ Finset.range ((N - 1) / 6), g (6 * (j : ℝ) + 7) := by
        rw [Finset.sum_union hd2, Finset.sum_union hd1, Finset.sum_pair (by norm_num), hT5, hT7,
          Finset.sum_image (by intro a _ b _ h; simpa using h),
          Finset.sum_image (by intro a _ b _ h; simpa using h)]
        push_cast
        ring

/-- (H4.1) with the bounds for `J(2)`, `J(4)` inserted: `W y ≤ log² (y + 3) / 6 + c6bar` for `y ≥ 3`. -/
theorem W_le {y : ℝ} (hy : 3 ≤ y) : W y ≤ Real.log (y + 3) ^ 2 / 6 + c6bar := by
  have hy0 : 0 ≤ y := by linarith
  rw [W_eq hy0]
  set N := ⌊y⌋₊ with hN
  have hN3 : 3 ≤ N := Nat.le_floor (by exact_mod_cast hy)
  have hNy : (N : ℝ) ≤ y := Nat.floor_le hy0
  have h5 := sum_g_five_le ((N + 1) / 6)
  have h7 := sum_g_seven_le ((N - 1) / 6)
  have hA : (((N + 1) / 6 : ℕ) : ℝ) * 6 + 2 ≤ N + 3 := by
    have : (N + 1) / 6 * 6 + 2 ≤ N + 3 := by omega
    exact_mod_cast this
  have hB : (((N - 1) / 6 : ℕ) : ℝ) * 6 + 4 ≤ N + 3 := by
    have : (N - 1) / 6 * 6 + 4 ≤ N + 3 := by omega
    exact_mod_cast this
  have hA0 : (0 : ℝ) ≤ (((N + 1) / 6 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hB0 : (0 : ℝ) ≤ (((N - 1) / 6 : ℕ) : ℝ) := Nat.cast_nonneg _
  have m5 : Phi (6 * (((N + 1) / 6 : ℕ) : ℝ) + 2) ≤ Phi (y + 3) :=
    Phi_mono (by linarith) (by linarith)
  have m7 : Phi (6 * (((N - 1) / 6 : ℕ) : ℝ) + 4) ≤ Phi (y + 3) :=
    Phi_mono (by linarith) (by linarith)
  have hle := Phi_le (Y := y + 3) (by linarith)
  have hc : g 2 + g 3 + (-Phi 2 - Phi 4) / 6 = c6bar := by
    rw [g_two, g_three, Phi_two, Phi_four, c6bar]
    ring
  linarith

/-- (H4.2): for `y ≥ 3`, `∑_{p ≤ y prime} g p ≤ W y ≤ (log y + 3 / y)² / 6 + c6bar`. -/
theorem sum_primesLE_g_le {y : ℝ} (hy : 3 ≤ y) :
    ∑ p ∈ Nat.primesLE ⌊y⌋₊, g p ≤ (Real.log y + 3 / y) ^ 2 / 6 + c6bar := by
  have hy0 : 0 < y := by linarith
  have hlog : Real.log (y + 3) ≤ Real.log y + 3 / y := by
    have e : y + 3 = y * (1 + 3 / y) := by field_simp
    rw [e, Real.log_mul hy0.ne' (by positivity)]
    have := Real.log_le_sub_one_of_pos (x := 1 + 3 / y) (by positivity)
    linarith
  have hlog0 : 0 ≤ Real.log (y + 3) := Real.log_nonneg (by linarith)
  have hsq : Real.log (y + 3) ^ 2 ≤ (Real.log y + 3 / y) ^ 2 := pow_le_pow_left₀ hlog0 hlog 2
  have := sum_primesLE_g_le_W hy
  have := W_le hy
  linarith

end HIST1
