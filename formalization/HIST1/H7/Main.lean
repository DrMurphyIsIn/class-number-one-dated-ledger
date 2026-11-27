import HIST1.H3
import HIST1.H7.CBound

/-!
# HIST1.H7.Main: the factorial-weight lower bound for log D (proof v3.2, 7.1, 7.3, 7.5)

Transcribes sections 7.1 (from the divisibility of `D` to (H7.1)), 7.3 and 7.5 of the HIST-1 proof (proof v3.2,
md5 eeb7fdaf), with the constants of H7a: `Cbar(y)`, `e_S(y)` and `Sigma(p)` in place of van Dijk's 3.5, 0.01 and 5.2
(van Dijk, hexagon:2610.00568v1, pp. 2-3).

* `HIST1.H7.sum_le_log`: (H7.1) from `l^(e_l) ∣ D` for distinct primes `l`.
* `HIST1.H7.Lam_ge`: `Lam_p = ∑_{r<p} log r! ≥ (p²/2)(L - 3/2) - p L` (7.3).
* `HIST1.H7.H7_3`: (H7.3), `log D ≥ 2(S - 1) Lam_p - S p² (C_p(alpha) + Sigma(p))`.
* `HIST1.H7.lower_bound_Lo`: (Lo), `log D/(S p²) ≥ L - 3/2 - L/S - 2L/p - C_p(alpha) - Sigma(p)`.
* `HIST1.H7.lower_bound`: (Lo'), `log D/(S p²) ≥ L - 3/2 - Cbar(y) - Sigma(p) - e_S(y)` for `40 < y < p`.

Interface for the glue: the matrix side of 7.1 (owned by the MATRIX track) is a hypothesis: `0 < D` and
`l^(2 E_l) ∣ |D|` for every inert prime `l < p`, with `E_l = HIST1.H7.E p S l` (`S = p / 40`) and `D = N(Delta)`,
the integer of section 5 (MATRIX: `HIST1.VD.natAbs_D_pos`, `HIST1.VD.pow_two_mul_E_dvd_natAbs_D_of_inert`, with
`HIST1.VD.E` and `HIST1.VD.Sof` definitionally `HIST1.H7.E` and `p / 40`). (H3.2) at `Y = p` is `HIST1.H3.nonInertSumLE_le_Sigma`; it sums over the non-inert primes
`l ≤ p`, and section 7 uses those `l < p`, a subset (the two agree, `p` being inert).
-/

set_option autoImplicit false

open Finset

namespace HIST1

namespace H7

/-- `e_S(y) = 40 Ly/(y - 40) + 2 Ly/y` (proof 7.3, H7a). -/
noncomputable def eS (y : ℝ) : ℝ := 40 * Real.log y / (y - 40) + 2 * Real.log y / y

/-- `alpha_max(y) = 40/(1 - 40/y)` (proof 7.4, H7a). -/
noncomputable def alphaMax (y : ℝ) : ℝ := 40 / (1 - 40 / y)

/-- `Cbar(y) = (log² alpha_max(y) - log alpha_max(y) + 11)/6` (proof 7.4, H7a). -/
noncomputable def Cbar (y : ℝ) : ℝ := (Real.log (alphaMax y) ^ 2 - Real.log (alphaMax y) + 11) / 6

/-- `Lam_p = ∑_{r<p} log r!` (proof, Notation). -/
noncomputable def Lam (p : ℕ) : ℝ := ∑ r ∈ range p, Real.log (Nat.factorial r : ℝ)

/-! ## (H7.1): from divisibility to the logarithm -/

theorem prod_pow_dvd (s : Finset ℕ) (hs : ∀ l ∈ s, l.Prime) (e : ℕ → ℕ) (D : ℕ)
    (h : ∀ l ∈ s, l ^ e l ∣ D) : ∏ l ∈ s, l ^ e l ∣ D := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha]
    have hcop : Nat.Coprime (a ^ e a) (∏ l ∈ s, l ^ e l) := by
      apply Nat.Coprime.prod_right
      intro i hi
      apply Nat.Coprime.pow
      exact (Nat.coprime_primes (hs a (mem_insert_self a s)) (hs i (mem_insert_of_mem hi))).2
        (fun h => ha (h ▸ hi))
    exact hcop.mul_dvd_of_dvd_of_dvd (h a (mem_insert_self a s))
      (ih (fun l hl => hs l (mem_insert_of_mem hl)) (fun l hl => h l (mem_insert_of_mem hl)))

/-- (H7.1) (proof 7.1): if `l^(e_l) ∣ D` for distinct primes `l ∈ s` and `D > 0`, then `∑ e_l log l ≤ log D`. -/
theorem sum_le_log (s : Finset ℕ) (hs : ∀ l ∈ s, l.Prime) (e : ℕ → ℕ) (D : ℕ) (hD : 0 < D)
    (h : ∀ l ∈ s, l ^ e l ∣ D) : ∑ l ∈ s, (e l : ℝ) * Real.log l ≤ Real.log D := by
  have hdvd := prod_pow_dvd s hs e D h
  have hle : ((∏ l ∈ s, l ^ e l : ℕ) : ℝ) ≤ D := by exact_mod_cast Nat.le_of_dvd hD hdvd
  have hpos : ∀ l ∈ s, ((l : ℝ) ^ e l) ≠ 0 := fun l hl =>
    pow_ne_zero _ (by exact_mod_cast (hs l hl).ne_zero)
  have hprod_pos : (0 : ℝ) < ((∏ l ∈ s, l ^ e l : ℕ) : ℝ) := by
    have : 0 < ∏ l ∈ s, l ^ e l := prod_pos fun l hl => pow_pos (hs l hl).pos _
    exact_mod_cast this
  have := Real.log_le_log hprod_pos hle
  rw [Nat.cast_prod] at this
  simp only [Nat.cast_pow] at this
  rw [Real.log_prod (s := s) (f := fun l => (l : ℝ) ^ e l) hpos] at this
  simpa [Real.log_pow] using this

/-! ## The lower bound for Lam_p (proof 7.3) -/

/-- `t log t - t` is nondecreasing on `[1, ∞)`. -/
theorem phi_mono : MonotoneOn (fun t : ℝ => t * Real.log t - t) (Set.Ici 1) := by
  intro s hs t ht hst
  have hs1 : (1 : ℝ) ≤ s := hs
  have hs0 : (0 : ℝ) < s := by linarith
  have ht0 : (0 : ℝ) < t := by linarith
  have h1 := Real.log_le_sub_one_of_pos (div_pos hs0 ht0)
  rw [Real.log_div hs0.ne' ht0.ne'] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 ht0.le
  rw [mul_sub, mul_sub, mul_one, mul_div_cancel₀ s ht0.ne'] at h2
  have h4 : 0 ≤ (t - s) * Real.log s := mul_nonneg (by linarith) (Real.log_nonneg hs1)
  show s * Real.log s - s ≤ t * Real.log t - t
  linarith

/-- The antiderivative `t² log t / 2 - 3 t² / 4` of `t log t - t`. -/
noncomputable def Psi0 (t : ℝ) : ℝ := t ^ 2 * Real.log t / 2 - 3 * t ^ 2 / 4

/-- `Psi0(r) - Psi0(r - 1) ≤ r log r - r` for `r ≥ 2` (sum versus integral for an increasing function, S7c). -/
theorem Psi0_step {r : ℝ} (hr : 2 ≤ r) : Psi0 r - Psi0 (r - 1) ≤ r * Real.log r - r := by
  set c := r * Real.log r - r with hc
  have hd : ∀ x ∈ Set.Icc (r - 1) r, HasDerivAt (fun x => x * c - Psi0 x) (c - (x * Real.log x - x)) x := by
    intro x hx
    have hx0 : x ≠ 0 := (by linarith [hx.1] : (0 : ℝ) < x).ne'
    have h := ((hasDerivAt_id' x).mul_const c).sub
      ((((hasDerivAt_sq (t := x)).mul (Real.hasDerivAt_log hx0)).div_const 2).sub
        ((hasDerivAt_sq (t := x)).const_mul 3 |>.div_const 4))
    refine h.congr_deriv ?_
    field_simp
    ring
  have hcont : ContinuousOn (fun x : ℝ => c - (x * Real.log x - x)) (Set.Icc (r - 1) r) := by
    intro x hx
    have hx0 : x ≠ 0 := (by linarith [hx.1] : (0 : ℝ) < x).ne'
    exact (continuousAt_const.sub ((continuousAt_id.mul (Real.continuousAt_log hx0)).sub
      continuousAt_id)).continuousWithinAt
  have hI := HIST1.Route.ftc_sub_eq_integral (by linarith : r - 1 ≤ r) hd hcont
  have hn : 0 ≤ ∫ x in (r - 1)..r, (c - (x * Real.log x - x)) :=
    intervalIntegral.integral_nonneg (by linarith) fun x hx => by
      have := phi_mono (show x ∈ Set.Ici (1 : ℝ) by simp; linarith [hx.1])
        (show r ∈ Set.Ici (1 : ℝ) by simp; linarith) hx.2
      change x * Real.log x - x ≤ r * Real.log r - r at this
      linarith
  linarith

theorem Lam_ge_Psi0 (n : ℕ) (hn : 2 ≤ n) : Psi0 ((n : ℝ) - 1) - Psi0 1 - 1 ≤ Lam n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num [Lam, Psi0, Finset.sum_range_succ]
  | succ n hn ih =>
    rw [Lam, sum_range_succ, ← Lam]
    have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have h1 := Psi0_step hnR
    have h2 := mul_log_sub_le_log_factorial n
    simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
    linarith

/-- `Lam_p ≥ (p²/2)(L - 3/2) - p L` for `p ≥ 2` (proof 7.3; van Dijk p. 3, re-derived). -/
theorem Lam_ge (p : ℕ) (hp : 2 ≤ p) :
    (p : ℝ) ^ 2 / 2 * (Real.log p - 3 / 2) - p * Real.log p ≤ Lam p := by
  have h := Lam_ge_Psi0 p hp
  have hP : (2 : ℝ) ≤ p := by exact_mod_cast hp
  set P : ℝ := (p : ℝ) with hPdef
  set L := Real.log P with hL
  have hQ : (0 : ℝ) < P - 1 := by linarith
  -- log (p - 1) ≥ L - 1/(p - 1)
  have hlogQ : L - 1 / (P - 1) ≤ Real.log (P - 1) := by
    have h1 := Real.one_sub_inv_le_log_of_pos (x := (P - 1) / P) (by positivity)
    rw [Real.log_div hQ.ne' (by positivity)] at h1
    have e : 1 - ((P - 1) / P)⁻¹ = -(1 / (P - 1)) := by field_simp; ring
    rw [e] at h1
    linarith
  have hprod : (P - 1) ^ 2 / 2 * (L - 1 / (P - 1)) ≤ (P - 1) ^ 2 / 2 * Real.log (P - 1) :=
    mul_le_mul_of_nonneg_left hlogQ (by positivity)
  have e2 : (P - 1) ^ 2 / 2 * (L - 1 / (P - 1)) = (P - 1) ^ 2 / 2 * L - (P - 1) / 2 := by
    field_simp
  have hL0 : 0 ≤ L := Real.log_nonneg (by linarith)
  unfold Psi0 at h
  rw [Real.log_one] at h
  nlinarith

/-! ## Assembly (proof 7.3) -/

open Classical in
/-- (H7.3) (proof 7.3): `log D ≥ 2(S - 1) Lam_p - S p² (C_p(alpha) + Sigma(p))`, `S = p/40`, `alpha = p/S`. -/
theorem H7_3 (q p : ℕ) (hp : 40 ≤ p) (D : ℤ) (hD : 0 < D)
    (hdiv : ∀ l : ℕ, l.Prime → l < p → ELEM.IsInert (ELEM.cq q) l → l ^ (2 * E p (p / 40) l) ∣ D.natAbs)
    (hSig : H3.nonInertSumLE q p ≤ H3.Sigma q p) :
    2 * (((p / 40 : ℕ) : ℝ) - 1) * Lam p - ((p / 40 : ℕ) : ℝ) * (p : ℝ) ^ 2 *
      (Cp ((p : ℝ) / (p / 40 : ℕ)) p + H3.Sigma q p) ≤ Real.log D := by
  set S := p / 40 with hS
  have hS1 : 1 ≤ S := by omega
  have hSR : (1 : ℝ) ≤ S := by exact_mod_cast hS1
  have hp0 : 0 < p := by omega
  set a : ℝ := (p : ℝ) / S with ha
  set P := Nat.primesBelow p with hPdef
  set Pin := P.filter (fun l => ELEM.IsInert (ELEM.cq q) l) with hPin
  set Pn := P.filter (fun l => ¬ ELEM.IsInert (ELEM.cq q) l) with hPn
  have hmemP : ∀ l ∈ P, l.Prime ∧ l < p := fun l hl => by
    rw [hPdef, Nat.mem_primesBelow] at hl; exact ⟨hl.2, hl.1⟩
  -- (H7.1) over the inert primes, for the natural number |D| = D
  have hDn : 0 < D.natAbs := Int.natAbs_pos.2 hD.ne'
  have hDcast : ((D.natAbs : ℕ) : ℝ) = (D : ℝ) := by
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg hD.le]
  have h71 : ∑ l ∈ Pin, ((2 * E p S l : ℕ) : ℝ) * Real.log l ≤ Real.log D := by
    rw [← hDcast]
    refine sum_le_log Pin (fun l hl => (hmemP l (mem_filter.1 hl).1).1) (fun l => 2 * E p S l) D.natAbs hDn ?_
    intro l hl
    obtain ⟨hlP, hin⟩ := mem_filter.1 hl
    exact hdiv l (hmemP l hlP).1 (hmemP l hlP).2 hin
  -- all primes l < p: (H7.2) summed, with (v)
  have hall : (S - 1 : ℝ) * Lam p - S * (p : ℝ) ^ 2 / 2 * Cp a p ≤ ∑ l ∈ P, (E p S l : ℝ) * Real.log l := by
    have hsum : ∑ l ∈ P, (((S : ℝ) - 1) * V p l - S * (p : ℝ) ^ 2 / 2 * (1 / ((l : ℝ) - 1) - w a l)) *
        Real.log l ≤ ∑ l ∈ P, (E p S l : ℝ) * Real.log l := by
      refine sum_le_sum fun l hl => ?_
      have hl' := (hmemP l hl).1
      exact mul_le_mul_of_nonneg_right (E_ge p S l hl' (by omega) hp0)
        (Real.log_nonneg (by exact_mod_cast hl'.one_lt.le))
    have e : ∑ l ∈ P, (((S : ℝ) - 1) * V p l - S * (p : ℝ) ^ 2 / 2 * (1 / ((l : ℝ) - 1) - w a l)) *
        Real.log l = (S - 1 : ℝ) * ∑ l ∈ P, (V p l : ℝ) * Real.log l - S * (p : ℝ) ^ 2 / 2 * Cp a p := by
      rw [Cp, mul_sum, mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun l _ => ?_
      ring
    rw [e] at hsum
    -- (v), Lam_p ≤ ∑_{l < p} V_l log l, times S - 1 ≥ 0
    have hv : (S - 1 : ℝ) * Lam p ≤ (S - 1 : ℝ) * ∑ l ∈ P, (V p l : ℝ) * Real.log l :=
      mul_le_mul_of_nonneg_left (sum_V_log p) (sub_nonneg.2 hSR)
    linarith
  -- the non-inert primes l < p
  have hnon : ∑ l ∈ Pn, (E p S l : ℝ) * Real.log l ≤ S * (p : ℝ) ^ 2 / 2 * H3.Sigma q p := by
    have h1 : ∑ l ∈ Pn, (E p S l : ℝ) * Real.log l ≤
        ∑ l ∈ Pn, S * (p : ℝ) ^ 2 / 2 * (Real.log l / l) := by
      refine sum_le_sum fun l hl => ?_
      have hl' := (hmemP l (mem_filter.1 hl).1).1
      have hlR : (0 : ℝ) < l := by exact_mod_cast hl'.pos
      have hlog : 0 ≤ Real.log l := Real.log_nonneg (by exact_mod_cast hl'.one_lt.le)
      have hE : (E p S l : ℝ) ≤ S * ((p : ℝ) ^ 2 / (2 * l)) := by
        have := E_le p S l
        have hT := T_le hl'.pos p
        calc (E p S l : ℝ) ≤ S * T p l := by exact_mod_cast this
          _ ≤ S * ((p : ℝ) ^ 2 / (2 * l)) := mul_le_mul_of_nonneg_left hT (by positivity)
      calc (E p S l : ℝ) * Real.log l ≤ S * ((p : ℝ) ^ 2 / (2 * l)) * Real.log l :=
            mul_le_mul_of_nonneg_right hE hlog
        _ = S * (p : ℝ) ^ 2 / 2 * (Real.log l / l) := by ring
    -- (H3.2) sums over the non-inert primes l ≤ ⌊p⌋; section 7 over those l < p (a subset; equal, p being inert)
    have h2 : ∑ l ∈ Pn, (Real.log l / l : ℝ) ≤ H3.nonInertSumLE q p := by
      unfold H3.nonInertSumLE
      rw [Nat.floor_natCast]
      refine sum_le_sum_of_subset_of_nonneg ?_ fun l hl _ => ?_
      · intro l hl
        obtain ⟨hlP, hin⟩ := mem_filter.1 hl
        obtain ⟨hpr, hlt⟩ := hmemP l hlP
        rw [mem_filter, Nat.primesLE, Nat.mem_primesBelow]
        exact ⟨⟨by omega, hpr⟩, hin⟩
      · rw [mem_filter, Nat.primesLE, Nat.mem_primesBelow] at hl
        have := hl.1.2
        exact div_nonneg (Real.log_nonneg (by exact_mod_cast this.one_lt.le)) (by positivity)
    rw [← mul_sum] at h1
    have : (0 : ℝ) ≤ S * (p : ℝ) ^ 2 / 2 := by positivity
    have := mul_le_mul_of_nonneg_left (h2.trans hSig) this
    linarith
  have hsplit : ∑ l ∈ P, (E p S l : ℝ) * Real.log l =
      ∑ l ∈ Pin, (E p S l : ℝ) * Real.log l + ∑ l ∈ Pn, (E p S l : ℝ) * Real.log l :=
    (sum_filter_add_sum_filter_not P _ _).symm
  have h71' : ∑ l ∈ Pin, ((2 * E p S l : ℕ) : ℝ) * Real.log l = 2 * ∑ l ∈ Pin, (E p S l : ℝ) * Real.log l := by
    rw [mul_sum]; refine sum_congr rfl fun l _ => ?_; push_cast; ring
  rw [h71'] at h71
  nlinarith

/-- (Lo) (proof 7.3): `log D/(S p²) ≥ L - 3/2 - L/S - 2L/p - C_p(alpha) - Sigma(p)`. -/
theorem lower_bound_Lo (q p : ℕ) (hp : 40 ≤ p) (D : ℤ) (hD : 0 < D)
    (hdiv : ∀ l : ℕ, l.Prime → l < p → ELEM.IsInert (ELEM.cq q) l → l ^ (2 * E p (p / 40) l) ∣ D.natAbs)
    (hSig : H3.nonInertSumLE q p ≤ H3.Sigma q p) :
    Real.log p - 3 / 2 - Real.log p / (p / 40 : ℕ) - 2 * Real.log p / p -
      Cp ((p : ℝ) / (p / 40 : ℕ)) p - H3.Sigma q p ≤ Real.log D / (((p / 40 : ℕ) : ℝ) * (p : ℝ) ^ 2) := by
  have h73 := H7_3 q p hp D hD hdiv hSig
  have hlam := Lam_ge p (by omega)
  set S : ℝ := ((p / 40 : ℕ) : ℝ) with hS
  have hS1 : (1 : ℝ) ≤ S := by rw [hS]; exact_mod_cast (show 1 ≤ p / 40 by omega)
  have hP : (40 : ℝ) ≤ p := by exact_mod_cast hp
  set P : ℝ := (p : ℝ) with hPdef
  set L := Real.log P with hL
  have hL0 : 0 ≤ L := Real.log_nonneg (by linarith)
  set C := Cp ((p : ℝ) / (p / 40 : ℕ)) p + H3.Sigma q p with hC
  have hS0 : S ≠ 0 := by positivity
  have hP0 : P ≠ 0 := by positivity
  rw [le_div_iff₀ (by positivity)]
  -- 2(S - 1) Lam ≥ (S - 1) P² (L - 3/2) - 2 (S - 1) P L
  have h1 : 2 * (S - 1) * (P ^ 2 / 2 * (L - 3 / 2) - P * L) ≤ 2 * (S - 1) * Lam p :=
    mul_le_mul_of_nonneg_left hlam (by linarith)
  have e : (L - 3 / 2 - L / S - 2 * L / P - Cp ((p : ℝ) / (p / 40 : ℕ)) p - H3.Sigma q p) * (S * P ^ 2) =
      S * P ^ 2 * (L - 3 / 2) - P ^ 2 * L - 2 * L * P * S - S * P ^ 2 * C := by
    rw [hC]; field_simp; ring
  rw [e]
  have h3 : 0 ≤ P ^ 2 * (3 / 2) + 2 * P * L := by positivity
  nlinarith

/-! ## H7a: the constants at p = y (proof 7.3, 7.4, 7.5) -/

theorem log_ge_one {y : ℝ} (hy : 4 ≤ y) : 1 ≤ Real.log y :=
  le_trans log_four_ge_one (Real.log_le_log (by norm_num) hy)

/-- `L/S + 2L/p ≤ e_S(y)` for `40 < y < p` (proof 7.3). -/
theorem discrete_error_le (p : ℕ) (y : ℝ) (hy : 40 < y) (hyp : y < p) :
    Real.log p / (p / 40 : ℕ) + 2 * Real.log p / p ≤ eS y := by
  have hpy : (40 : ℝ) < p := by linarith
  have hp40 : 40 ≤ p := by exact_mod_cast hpy.le
  have hy0 : 0 < y := by linarith
  set P : ℝ := (p : ℝ) with hPdef
  set L := Real.log P with hL
  set Ly := Real.log y with hLy
  have hLy1 : 1 ≤ Ly := log_ge_one (by linarith)
  have hLLy : L - Ly ≤ (P - y) / y := by
    have := Real.log_le_sub_one_of_pos (x := P / y) (by positivity)
    rw [Real.log_div (by positivity) hy0.ne'] at this
    have e : P / y - 1 = (P - y) / y := by field_simp
    linarith
  have hLLy' : (L - Ly) * y ≤ P - y := by rwa [le_div_iff₀ hy0] at hLLy
  -- S ≥ (p - 40)/40
  have hS : (P - 40) / 40 ≤ ((p / 40 : ℕ) : ℝ) := by
    have h1 : p < 40 * (p / 40 + 1) := by omega
    have h2 : (p : ℝ) < 40 * (((p / 40 : ℕ) : ℝ) + 1) := by exact_mod_cast h1
    linarith
  have hS0 : (0 : ℝ) < ((p / 40 : ℕ) : ℝ) := by
    have : 1 ≤ p / 40 := by omega
    exact_mod_cast (show 0 < p / 40 by omega)
  have hL0 : 0 ≤ L := Real.log_nonneg (by linarith)
  have hLge : Ly ≤ L := Real.log_le_log hy0 hyp.le
  have hk1 := mul_nonneg (sub_nonneg.2 hLy1) (sub_nonneg.2 hyp.le)
  have hA : L / ((p / 40 : ℕ) : ℝ) ≤ 40 * L / (P - 40) := by
    rw [div_le_div_iff₀ hS0 (by linarith)]
    nlinarith
  have hB : 40 * L / (P - 40) ≤ 40 * Ly / (y - 40) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    -- L (y - 40) ≤ Ly (P - 40)
    have h1 : (L - Ly) * (y - 40) ≤ (L - Ly) * y :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    nlinarith
  have hC : 2 * L / P ≤ 2 * Ly / y := by
    rw [div_le_div_iff₀ (by linarith) hy0]
    nlinarith
  unfold eS
  linarith

theorem alpha_le_alphaMax (p : ℕ) (y : ℝ) (hy : 40 < y) (hyp : y < p) :
    (p : ℝ) / (p / 40 : ℕ) ≤ alphaMax y := by
  have hpy : (40 : ℝ) < p := by linarith
  have hp40 : 40 ≤ p := by exact_mod_cast hpy.le
  have hS : ((p : ℝ) - 40) / 40 ≤ ((p / 40 : ℕ) : ℝ) := by
    have h1 : p < 40 * (p / 40 + 1) := by omega
    have h2 : (p : ℝ) < 40 * (((p / 40 : ℕ) : ℝ) + 1) := by exact_mod_cast h1
    linarith
  have hS0 : (0 : ℝ) < ((p / 40 : ℕ) : ℝ) := by exact_mod_cast (show 0 < p / 40 by omega)
  have e : alphaMax y = 40 * y / (y - 40) := by
    unfold alphaMax
    have : y ≠ 0 := by positivity
    have : y - 40 ≠ 0 := by linarith
    field_simp
  rw [e, div_le_div_iff₀ hS0 (by linarith)]
  nlinarith [mul_le_mul_of_nonneg_left hS (by linarith : (0 : ℝ) ≤ y)]

theorem forty_le_alpha (p : ℕ) (hp : 40 ≤ p) : (40 : ℝ) ≤ (p : ℝ) / (p / 40 : ℕ) := by
  have hS0 : (0 : ℝ) < ((p / 40 : ℕ) : ℝ) := by exact_mod_cast (show 0 < p / 40 by omega)
  rw [le_div_iff₀ hS0]
  have : 40 * (p / 40) ≤ p := Nat.mul_div_le p 40
  have : (40 : ℝ) * ((p / 40 : ℕ) : ℝ) ≤ p := by exact_mod_cast this
  linarith

/-- `C_p(alpha) ≤ Cbar(y)` for every `p > y > 40` (proof 7.4, alpha_max). -/
theorem Cp_le_Cbar (p : ℕ) (y : ℝ) (hy : 40 < y) (hyp : y < p) :
    Cp ((p : ℝ) / (p / 40 : ℕ)) p ≤ Cbar y := by
  have hp40 : 40 ≤ p := by exact_mod_cast (show (40 : ℝ) ≤ p by linarith)
  have ha40 := forty_le_alpha p hp40
  have hamax := alpha_le_alphaMax p y hy hyp
  have h1 := Cp_le (a := (p : ℝ) / (p / 40 : ℕ)) (by linarith) p
  have hl1 : 1 ≤ Real.log ((p : ℝ) / (p / 40 : ℕ)) := log_ge_one (by linarith)
  have hl2 : Real.log ((p : ℝ) / (p / 40 : ℕ)) ≤ Real.log (alphaMax y) :=
    Real.log_le_log (by linarith) hamax
  unfold Cbar
  nlinarith [mul_nonneg (sub_nonneg.2 hl2) (by linarith : (0 : ℝ) ≤ Real.log (alphaMax y) +
    Real.log ((p : ℝ) / (p / 40 : ℕ)) - 1)]

/-- **(Lo')** (proof 7.5): for `40 < y < p`, under the two interfaces (the matrix side of 7.1 and (H3.2) at `Y = p`),
`log D/(S p²) ≥ L - 3/2 - Cbar(y) - Sigma(p) - e_S(y)`, `S = ⌊p/40⌋`, `L = log p`. -/
theorem lower_bound (q p : ℕ) (hq : Hyp q) (h11 : 11 ≤ q) (y : ℝ) (hy4 : (q : ℝ) / 4 ≤ y) (hy : 40 < y)
    (hyp : y < p) (D : ℤ) (hD : 0 < D)
    (hdiv : ∀ l : ℕ, l.Prime → l < p → ELEM.IsInert (ELEM.cq q) l → l ^ (2 * E p (p / 40) l) ∣ D.natAbs) :
    Real.log p - 3 / 2 - Cbar y - H3.Sigma q p - eS y ≤ Real.log D / (((p / 40 : ℕ) : ℝ) * (p : ℝ) ^ 2) := by
  have hp40 : 40 ≤ p := by exact_mod_cast (show (40 : ℝ) ≤ p by linarith)
  have hSig := H3.nonInertSumLE_le_Sigma q hq h11 p (by linarith)
  have h1 := lower_bound_Lo q p hp40 D hD hdiv hSig
  have h2 := discrete_error_le p y hy hyp
  have h3 := Cp_le_Cbar p y hy hyp
  linarith

end H7

end HIST1
