import HIST1.Hyp
import HIST1.Factorial
import HIST1.Wheel

/-!
# HIST1.H4: an inert prime in (y, n] (proof v3.2, 4.3)

Transcribes section 4.3 of the HIST-1 proof (proof v3.2, md5 eeb7fdaf), from Legendre's facts (`HIST1.Factorial`, 4.2)
and the wheel bound (`HIST1.Wheel`, 4.1). The inert-prime step replaces van Dijk's central-binomial step
(van Dijk, hexagon:2610.00568v1, p. 2); the statement and the argument are the HIST-1 proof's.

* `HIST1.H4.A`, `HIST1.H4.K`, `HIST1.H4.Lminus`, `HIST1.H4.Lplus`: `A`, `K`, `L-`, `L+` of 4.3, with `c6bar` in place
  of `c6` (4.3, Status: every statement also holds with `c6bar`).
* `HIST1.H4.exists_inert_prime`: the statement of 4.3. The (y, n] form (H3.3) of H3 enters as the hypothesis
  `nonInertSum q y n ≤ H3ynBound q y n` (H3 is its own section of the proof and its own module).
* `HIST1.H4.nOf`: the integer of 4.3, "the least integer with log n ≥ L- + 1", and
  `HIST1.H4.exists_inert_prime_nOf`: with `q ≥ 10^4`, `log y ≥ 6` and `1 - 4AK ≥ 0.02` ((C2)), `n(q) > y`,
  `log n(q) ≤ L- + 1.01` and some inert prime lies in `(y, n(q)]` (the paragraphs "Check n > y" and "The integer n").

Numerics: `e^5 > 100` is proved from the exponential series (`Real.sum_le_exp_of_nonneg`); no numerical-constant lemma
of Mathlib is used.
-/

set_option autoImplicit false

namespace HIST1

namespace H4

/-- `A = (y/(y-1)) (5/(6 √q))` (proof 4.3). -/
noncomputable def A (q : ℕ) (y : ℝ) : ℝ := y / (y - 1) * (5 / (6 * Real.sqrt q))

/-- `K = 1 + (1/6)(Ly + 3/y)² + c6bar + (y/(y-1)) [-(5/(6 √q)) (Ly² - 2 Ly) + (6 Ly + 4)/√(q y)]` (proof 4.3,
with `c6bar` in place of `c6`). -/
noncomputable def K (q : ℕ) (y : ℝ) : ℝ :=
  1 + (Real.log y + 3 / y) ^ 2 / 6 + c6bar +
    y / (y - 1) * (-(5 / (6 * Real.sqrt q)) * (Real.log y ^ 2 - 2 * Real.log y) +
      (6 * Real.log y + 4) / Real.sqrt (q * y))

/-- `L- = 2K / (1 + √(1 - 4AK))` (proof 4.3). -/
noncomputable def Lminus (q : ℕ) (y : ℝ) : ℝ :=
  2 * K q y / (1 + Real.sqrt (1 - 4 * A q y * K q y))

/-- `L+ = (1 + √(1 - 4AK)) / (2A)` (proof 4.3). -/
noncomputable def Lplus (q : ℕ) (y : ℝ) : ℝ :=
  (1 + Real.sqrt (1 - 4 * A q y * K q y)) / (2 * A q y)

/-- `n(q)`: the least integer `n` with `log n ≥ L- + 1` (proof 4.3, "The integer n"); see `nOf_le`. -/
noncomputable def nOf (q : ℕ) (y : ℝ) : ℕ := ⌈Real.exp (Lminus q y + 1)⌉₊

open Classical in
/-- `∑_{non-inert y < l ≤ n} (log l)/l`, over primes `l` (the ramified prime `q` included). -/
noncomputable def nonInertSum (q : ℕ) (y : ℝ) (n : ℕ) : ℝ :=
  ∑ l ∈ (Nat.primesLE n).filter (fun l => ¬ ELEM.IsInert (ELEM.cq q) l ∧ y < l), Real.log l / l

/-- The right side of (H3.3): `(5/(6 √q)) (Ln² - Ly² + 2 Ly) + 2 Ln/√(q n) + 4 (Ly + 1)/√(q y)`. -/
noncomputable def H3ynBound (q : ℕ) (y : ℝ) (n : ℕ) : ℝ :=
  5 / (6 * Real.sqrt q) * (Real.log n ^ 2 - Real.log y ^ 2 + 2 * Real.log y) +
    2 * Real.log n / Real.sqrt (q * n) + 4 * (Real.log y + 1) / Real.sqrt (q * y)

/-! ## Auxiliary facts -/

/-- With `s = √(1 - 4AK)`, `s² = 1 - 4AK`: `2K/(1 + s) = (1 - s)/(2A)`. -/
theorem two_mul_div_eq {a k : ℝ} (ha : 0 < a) (hD : 0 ≤ 1 - 4 * a * k) :
    2 * k / (1 + Real.sqrt (1 - 4 * a * k)) = (1 - Real.sqrt (1 - 4 * a * k)) / (2 * a) := by
  have hs0 := Real.sqrt_nonneg (1 - 4 * a * k)
  have hss := Real.sq_sqrt hD
  rw [div_eq_div_iff (by positivity) (by positivity)]
  linear_combination hss

/-- Between the roots `L-`, `L+` of `a L² - L + k = 0` the quadratic is negative (proof 4.3, last line). -/
theorem quad_neg {a k L : ℝ} (ha : 0 < a) (hD : 0 < 1 - 4 * a * k)
    (hlo : 2 * k / (1 + Real.sqrt (1 - 4 * a * k)) < L)
    (hhi : L < (1 + Real.sqrt (1 - 4 * a * k)) / (2 * a)) :
    a * L ^ 2 - L + k < 0 := by
  rw [two_mul_div_eq ha hD.le] at hlo
  set s := Real.sqrt (1 - 4 * a * k) with hs
  have hss : s ^ 2 = 1 - 4 * a * k := Real.sq_sqrt hD.le
  set r1 := (1 - s) / (2 * a) with hr1
  set r2 := (1 + s) / (2 * a) with hr2
  have e1 : a * (r1 + r2) = 1 := by
    rw [hr1, hr2]
    field_simp
    ring
  have e2 : a * (r1 * r2) = k := by
    rw [hr1, hr2, show (1 - s) / (2 * a) * ((1 + s) / (2 * a)) = (1 - s ^ 2) / (4 * a ^ 2) by
      field_simp; ring, hss]
    field_simp
    ring
  have key : a * (L - r1) * (r2 - L) = -(a * L ^ 2 - L + k) := by
    linear_combination L * e1 - e2
  have hpos : 0 < a * (L - r1) * (r2 - L) :=
    mul_pos (mul_pos ha (by linarith)) (by linarith)
  linarith

/-- `L ↦ L e^{-L/2}` is decreasing for `L ≥ 2`, in the form `log n / √n ≤ log y / √y` for
`e² ≤ y ≤ n` (proof 4.3). -/
theorem log_div_sqrt_le {y x : ℝ} (hy : 0 < y) (hLy : 2 ≤ Real.log y) (hyx : y ≤ x) :
    Real.log x / Real.sqrt x ≤ Real.log y / Real.sqrt y := by
  have hx : 0 < x := by linarith
  set a := Real.log y with ha
  set b := Real.log x with hb
  have hab : a ≤ b := Real.log_le_log hy hyx
  have hsy : Real.sqrt y = Real.exp (a / 2) := by rw [Real.exp_half, ha, Real.exp_log hy]
  have hsx : Real.sqrt x = Real.exp (b / 2) := by rw [Real.exp_half, hb, Real.exp_log hx]
  rw [hsy, hsx, div_le_div_iff₀ (Real.exp_pos _) (Real.exp_pos _)]
  have hsplit : Real.exp (b / 2) = Real.exp (a / 2) * Real.exp ((b - a) / 2) := by
    rw [← Real.exp_add]
    ring_nf
  rw [hsplit]
  have E := Real.exp_pos (a / 2)
  have h1 := Real.add_one_le_exp ((b - a) / 2)
  have p1 : 0 ≤ Real.exp (a / 2) * ((a - 2) * (b - a)) :=
    mul_nonneg E.le (mul_nonneg (by linarith) (by linarith))
  have p2 : 0 ≤ a * Real.exp (a / 2) * (Real.exp ((b - a) / 2) - ((b - a) / 2 + 1)) :=
    mul_nonneg (mul_nonneg (by linarith) E.le) (by linarith)
  nlinarith [p1, p2]

theorem c6bar_pos : 0 < c6bar := by
  have h2 : Real.log 2 < 1 := by
    have := Real.log_lt_sub_one_of_pos (x := 2) (by norm_num) (by norm_num)
    linarith
  have h2' : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have : Real.log 2 ^ 2 < Real.log 2 := by nlinarith
  unfold c6bar
  nlinarith

/-- `e^5 > 100`, from the exponential series (ten terms at `x = 5` sum to more than `143`). -/
theorem exp_five_gt : (100 : ℝ) < Real.exp 5 := by
  have h := Real.sum_le_exp_of_nonneg (x := 5) (by norm_num) 10
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

/-! ## H4 -/

/-- **H4** (proof 4.3). Assume `Hyp(q)`. Let `y ≥ q/4` with `log y ≥ 4` and `1 - 4AK > 0`. If `n > y` is an integer
with `L- < log n < L+`, and the (y, n] form (H3.3) of H3 holds for `n`, then some inert prime `p` satisfies
`y < p ≤ n`. -/
theorem exists_inert_prime (q : ℕ) (hq : Hyp q) (y : ℝ) (hy : (q : ℝ) / 4 ≤ y) (hLy : 4 ≤ Real.log y)
    (hAK : 0 < 1 - 4 * A q y * K q y) (n : ℕ) (hny : y < n)
    (hlo : Lminus q y < Real.log n) (hhi : Real.log n < Lplus q y)
    (hH3 : nonInertSum q y n ≤ H3ynBound q y n) :
    ∃ p : ℕ, p.Prime ∧ ELEM.IsInert (ELEM.cq q) p ∧ y < p ∧ p ≤ n := by
  classical
  by_contra hcon
  push Not at hcon
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq.prime.two_le
  have hq0 : (0 : ℝ) ≤ q := by linarith
  have hsq : 0 < Real.sqrt q := Real.sqrt_pos.2 (by linarith)
  have hy0 : 0 < y := by linarith
  have hy3 : 3 ≤ y := by
    by_contra h
    push Not at h
    have h1 : Real.log y < Real.log 3 := Real.log_lt_log hy0 h
    have h2 : Real.log 3 < 3 - 1 := Real.log_lt_sub_one_of_pos (by norm_num) (by norm_num)
    linarith
  have hy1 : 0 < y - 1 := by linarith
  have hn0 : (0 : ℝ) < n := by linarith
  have hfac : (0 : ℝ) < y / (y - 1) := div_pos hy0 hy1
  set Ly := Real.log y with hLydef
  set Ln := Real.log n with hLndef
  -- the opening display: n log n - n ≤ log n! ≤ n ∑_{p ≤ n} g(p)
  have s1 := mul_log_sub_le_log_factorial n
  have s2 := log_factorial_le_mul_sum n
  -- split at y
  have hsplit : ∑ p ∈ Nat.primesLE n, Real.log p / ((p : ℝ) - 1) =
      ∑ p ∈ Nat.primesLE ⌊y⌋₊, g p +
        ∑ p ∈ (Nat.primesLE n).filter (fun l : ℕ => ¬ (l : ℝ) ≤ y), g p := by
    rw [← Finset.sum_filter_add_sum_filter_not (Nat.primesLE n) (fun l : ℕ => (l : ℝ) ≤ y)]
    congr 1
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext l
    simp only [Finset.mem_filter, Nat.primesLE, Nat.mem_primesBelow]
    rw [← Nat.le_floor_iff hy0.le]
    constructor
    · rintro ⟨⟨_, hp⟩, hl⟩
      exact ⟨Nat.lt_succ_of_le hl, hp⟩
    · rintro ⟨hl, hp⟩
      have hfl : (⌊y⌋₊ : ℝ) ≤ y := Nat.floor_le hy0.le
      have : ⌊y⌋₊ < n := by exact_mod_cast hfl.trans_lt hny
      exact ⟨⟨by omega, hp⟩, Nat.le_of_lt_succ hl⟩
  -- every prime in (y, n] is non-inert
  have hset : (Nat.primesLE n).filter (fun l : ℕ => ¬ (l : ℝ) ≤ y) =
      (Nat.primesLE n).filter (fun l => ¬ ELEM.IsInert (ELEM.cq q) l ∧ y < l) := by
    ext l
    simp only [Finset.mem_filter, Nat.primesLE, Nat.mem_primesBelow, not_le]
    constructor
    · rintro ⟨⟨hl, hp⟩, hyl⟩
      refine ⟨⟨hl, hp⟩, fun hin => ?_, hyl⟩
      have := hcon l hp hin hyl
      omega
    · rintro ⟨h1, _, h3⟩
      exact ⟨h1, h3⟩
  -- g(l) ≤ (y/(y-1)) (log l)/l for l > y
  have hbig : ∑ p ∈ (Nat.primesLE n).filter (fun l : ℕ => ¬ (l : ℝ) ≤ y), g p ≤
      y / (y - 1) * nonInertSum q y n := by
    rw [hset, nonInertSum, Finset.mul_sum]
    refine Finset.sum_le_sum fun l hl => ?_
    simp only [Finset.mem_filter] at hl
    have hyl : y < l := hl.2.2
    have hl0 : (0 : ℝ) < l := by linarith
    have hl1 : (0 : ℝ) < (l : ℝ) - 1 := by linarith
    have hlog : 0 ≤ Real.log l / l := div_nonneg (Real.log_nonneg (by linarith)) hl0.le
    have e : g l = (l / ((l : ℝ) - 1)) * (Real.log l / l) := by
      unfold g
      field_simp
    have hmono : (l : ℝ) / ((l : ℝ) - 1) ≤ y / (y - 1) := by
      rw [div_le_div_iff₀ hl1 hy1]
      nlinarith
    rw [e]
    exact mul_le_mul_of_nonneg_right hmono hlog
  -- the wheel: ∑_{p ≤ y} g(p) ≤ (Ly + 3/y)²/6 + c6bar
  have hwheel := sum_primesLE_g_le hy3
  -- 2 Ln/√(q n) ≤ 2 Ly/√(q y)
  have hLy2 : (2 : ℝ) ≤ Ly := by linarith
  have hmid : 2 * Ln / Real.sqrt (q * n) ≤ 2 * Ly / Real.sqrt (q * y) := by
    have hsn : 0 < Real.sqrt n := Real.sqrt_pos.2 hn0
    have hsy : 0 < Real.sqrt y := Real.sqrt_pos.2 hy0
    have e1 : 2 * Ln / Real.sqrt (q * n) = 2 / Real.sqrt q * (Ln / Real.sqrt n) := by
      rw [Real.sqrt_mul hq0]
      field_simp
    have e2 : 2 * Ly / Real.sqrt (q * y) = 2 / Real.sqrt q * (Ly / Real.sqrt y) := by
      rw [Real.sqrt_mul hq0]
      field_simp
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_left (log_div_sqrt_le hy0 hLy2 hny.le) (by positivity)
  have hH3' : nonInertSum q y n ≤ 5 / (6 * Real.sqrt q) * (Ln ^ 2 - Ly ^ 2 + 2 * Ly) +
      2 * Ly / Real.sqrt (q * y) + 4 * (Ly + 1) / Real.sqrt (q * y) := by
    have := hH3
    unfold H3ynBound at this
    linarith
  -- collect: Ln - 1 ≤ A Ln² + K - 1
  have hsum : Ln - 1 ≤ ∑ p ∈ Nat.primesLE ⌊y⌋₊, g p +
      ∑ p ∈ (Nat.primesLE n).filter (fun l : ℕ => ¬ (l : ℝ) ≤ y), g p := by
    rw [← hsplit]
    have h : (n : ℝ) * (Ln - 1) ≤ n * ∑ p ∈ Nat.primesLE n, Real.log p / ((p : ℝ) - 1) := by
      linarith
    exact le_of_mul_le_mul_left h hn0
  have hscaled := mul_le_mul_of_nonneg_left hH3' hfac.le
  have hid : (Ly + 3 / y) ^ 2 / 6 + c6bar + y / (y - 1) * (5 / (6 * Real.sqrt q) * (Ln ^ 2 - Ly ^ 2 + 2 * Ly) +
      2 * Ly / Real.sqrt (q * y) + 4 * (Ly + 1) / Real.sqrt (q * y)) = A q y * Ln ^ 2 + K q y - 1 := by
    unfold A K
    rw [← hLydef]
    ring
  have hquad : 0 ≤ A q y * Ln ^ 2 - Ln + K q y := by
    linarith
  have hA : 0 < A q y := mul_pos hfac (by positivity)
  have := quad_neg hA hAK hlo hhi
  linarith

/-! ## The integer n(q) -/

theorem nOf_pos (q : ℕ) (y : ℝ) : (0 : ℝ) < nOf q y :=
  (Real.exp_pos _).trans_le (Nat.le_ceil _)

theorem add_one_le_log_nOf (q : ℕ) (y : ℝ) : Lminus q y + 1 ≤ Real.log (nOf q y) := by
  rw [Real.le_log_iff_exp_le (nOf_pos q y)]
  exact Nat.le_ceil _

/-- `n(q)` is the least such integer. -/
theorem nOf_le (q : ℕ) (y : ℝ) (m : ℕ) (hm : 0 < m) (h : Lminus q y + 1 ≤ Real.log m) : nOf q y ≤ m := by
  rw [nOf, Nat.ceil_le, ← Real.le_log_iff_exp_le (by exact_mod_cast hm)]
  exact h

/-- `log n(q) ≤ L- + 1.01` when `L- ≥ 4` (proof 4.3: `e^{-5} < 0.01`). -/
theorem log_nOf_le (q : ℕ) (y : ℝ) (h4 : 4 ≤ Lminus q y) : Real.log (nOf q y) ≤ Lminus q y + 1.01 := by
  set E := Real.exp (Lminus q y + 1) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have hlt : (nOf q y : ℝ) < E + 1 := Nat.ceil_lt_add_one hE0.le
  have h1 : Real.log (nOf q y) ≤ Real.log (E + 1) := Real.log_le_log (nOf_pos q y) hlt.le
  have h2 : Real.log (E + 1) ≤ Lminus q y + 1 + 1 / E := by
    have e : E + 1 = E * (1 + 1 / E) := by field_simp
    rw [e, Real.log_mul hE0.ne' (by positivity), hE, Real.log_exp]
    have := Real.log_le_sub_one_of_pos (x := 1 + 1 / E) (by positivity)
    rw [← hE]
    linarith
  have h3 : 1 / E ≤ 1 / Real.exp 5 :=
    one_div_le_one_div_of_le (Real.exp_pos 5) (Real.exp_le_exp.2 (by linarith))
  have h4' : 1 / Real.exp 5 < 1 / 100 := one_div_lt_one_div_of_lt (by norm_num) exp_five_gt
  linarith

/-- **H4 at n(q)** (proof 4.3, "Check n > y" and "The integer n"). Assume `Hyp(q)`, `q ≥ 10^4`, `y ≥ q/4`,
`log y ≥ 6` and `1 - 4AK ≥ 0.02`, and the (y, n] form (H3.3) of H3 at `n = n(q)`. Then `n(q) > y`,
`log n(q) ≤ L- + 1.01`, and some inert prime `p` satisfies `y < p ≤ n(q)`. -/
theorem exists_inert_prime_nOf (q : ℕ) (hq : Hyp q) (hq4 : 10 ^ 4 ≤ q) (y : ℝ) (hy : (q : ℝ) / 4 ≤ y)
    (hLy : 6 ≤ Real.log y) (hC2 : 0.02 ≤ 1 - 4 * A q y * K q y)
    (hH3 : nonInertSum q y (nOf q y) ≤ H3ynBound q y (nOf q y)) :
    y < nOf q y ∧ Real.log (nOf q y) ≤ Lminus q y + 1.01 ∧
      ∃ p : ℕ, p.Prime ∧ ELEM.IsInert (ELEM.cq q) p ∧ y < p ∧ p ≤ nOf q y := by
  have hq4' : (10 : ℝ) ^ 4 ≤ q := by exact_mod_cast hq4
  have hy2 : 2 ≤ y := by linarith
  have hy0 : 0 < y := by linarith
  have hy1 : 0 < y - 1 := by linarith
  have hsq : 100 ≤ Real.sqrt q := by
    rw [show (100 : ℝ) = Real.sqrt (100 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_le_sqrt (by linarith)
  set Ly := Real.log y with hLydef
  -- 0 < A ≤ 1/60
  have hfac : y / (y - 1) ≤ 2 := by
    rw [div_le_iff₀ hy1]
    linarith
  have hfac0 : 0 < y / (y - 1) := div_pos hy0 hy1
  have hc : 5 / (6 * Real.sqrt q) ≤ 1 / 120 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hA0 : 0 < A q y := mul_pos hfac0 (by positivity)
  have hA : A q y ≤ 1 / 60 := by
    unfold A
    have := mul_le_mul hfac hc (by positivity) (by norm_num)
    linarith
  -- Check n > y: K ≥ 1 + Ly² (1/6 - A) > Ly
  have hKeq : K q y = 1 + (Ly + 3 / y) ^ 2 / 6 + c6bar - A q y * Ly ^ 2 + 2 * A q y * Ly +
      y / (y - 1) * ((6 * Ly + 4) / Real.sqrt (q * y)) := by
    unfold K A
    rw [← hLydef]
    ring
  have hsqr : Ly ^ 2 ≤ (Ly + 3 / y) ^ 2 := by
    have : 0 ≤ 3 / y := by positivity
    nlinarith
  have hlast : 0 ≤ y / (y - 1) * ((6 * Ly + 4) / Real.sqrt (q * y)) :=
    mul_nonneg hfac0.le (div_nonneg (by linarith) (Real.sqrt_nonneg _))
  have hc6 := c6bar_pos
  have hKlow : 1 + Ly ^ 2 * (1 / 6 - A q y) ≤ K q y := by
    rw [hKeq]
    nlinarith
  have hKLy : Ly < K q y := by nlinarith
  have hK0 : 0 < K q y := by linarith
  -- s = √(1 - 4AK) ∈ [0.02, 1)
  set D := 1 - 4 * A q y * K q y with hD
  have hD0 : 0 < D := by linarith
  have hD1 : D < 1 := by
    have : 0 < A q y * K q y := mul_pos hA0 hK0
    linarith
  set s := Real.sqrt D with hs
  have hss : s ^ 2 = D := Real.sq_sqrt hD0.le
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs1 : s < 1 := (Real.sqrt_lt' one_pos).2 (by linarith)
  have hDs : D ≤ s := by nlinarith
  -- L- > K > Ly ≥ 6
  have hLmK : K q y < Lminus q y := by
    unfold Lminus
    rw [← hD, ← hs, lt_div_iff₀ (by linarith)]
    nlinarith
  have hL4 : 4 ≤ Lminus q y := by linarith
  -- n(q)
  set n := nOf q y with hn
  have hn0 : (0 : ℝ) < n := nOf_pos q y
  have hlo1 := add_one_le_log_nOf q y
  have hhi1 := log_nOf_le q y hL4
  have hny : y < n := by
    rw [← Real.log_lt_log_iff hy0 hn0]
    linarith
  -- log n ≤ L- + 1.01 < L- + s/A = L+
  have hgap : Lplus q y = Lminus q y + s / A q y := by
    unfold Lminus Lplus
    rw [← hD, ← hs, two_mul_div_eq hA0 hD0.le, ← hD, ← hs]
    field_simp
    ring
  have hsA : 1.2 ≤ s / A q y := by
    rw [le_div_iff₀ hA0]
    linarith
  have hhi : Real.log n < Lplus q y := by
    rw [hgap]
    linarith
  refine ⟨hny, hhi1, ?_⟩
  exact exists_inert_prime q hq y hy (by linarith) hD0 n hny (by linarith) hhi hH3

/-- `n(q) > y` (proof 4.3, "Check n > y"), under the hypotheses of `exists_inert_prime_nOf` other than (H3.3).
Exported so that the glue can feed it to H3's (y, n] bound. -/
theorem lt_nOf (q : ℕ) (hq4 : 10 ^ 4 ≤ q) (y : ℝ) (hy : (q : ℝ) / 4 ≤ y)
    (hLy : 6 ≤ Real.log y) (hC2 : 0.02 ≤ 1 - 4 * A q y * K q y) :
    y < (nOf q y : ℝ) := by
  have hq4' : (10 : ℝ) ^ 4 ≤ q := by exact_mod_cast hq4
  have hy2 : 2 ≤ y := by linarith
  have hy0 : 0 < y := by linarith
  have hy1 : 0 < y - 1 := by linarith
  have hsq : 100 ≤ Real.sqrt q := by
    rw [show (100 : ℝ) = Real.sqrt (100 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_le_sqrt (by linarith)
  set Ly := Real.log y with hLydef
  have hfac : y / (y - 1) ≤ 2 := by
    rw [div_le_iff₀ hy1]
    linarith
  have hfac0 : 0 < y / (y - 1) := div_pos hy0 hy1
  have hc : 5 / (6 * Real.sqrt q) ≤ 1 / 120 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hA0 : 0 < A q y := mul_pos hfac0 (by positivity)
  have hA : A q y ≤ 1 / 60 := by
    unfold A
    have := mul_le_mul hfac hc (by positivity) (by norm_num)
    linarith
  have hKeq : K q y = 1 + (Ly + 3 / y) ^ 2 / 6 + c6bar - A q y * Ly ^ 2 + 2 * A q y * Ly +
      y / (y - 1) * ((6 * Ly + 4) / Real.sqrt (q * y)) := by
    unfold K A
    rw [← hLydef]
    ring
  have hsqr : Ly ^ 2 ≤ (Ly + 3 / y) ^ 2 := by
    have : 0 ≤ 3 / y := by positivity
    nlinarith
  have hlast : 0 ≤ y / (y - 1) * ((6 * Ly + 4) / Real.sqrt (q * y)) :=
    mul_nonneg hfac0.le (div_nonneg (by linarith) (Real.sqrt_nonneg _))
  have hc6 := c6bar_pos
  have hKlow : 1 + Ly ^ 2 * (1 / 6 - A q y) ≤ K q y := by
    rw [hKeq]
    nlinarith
  have hKLy : Ly < K q y := by nlinarith
  have hK0 : 0 < K q y := by linarith
  set D := 1 - 4 * A q y * K q y with hD
  have hD0 : 0 < D := by linarith
  have hD1 : D < 1 := by
    have : 0 < A q y * K q y := mul_pos hA0 hK0
    linarith
  set s := Real.sqrt D with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs1 : s < 1 := (Real.sqrt_lt' one_pos).2 (by linarith)
  have hLmK : K q y < Lminus q y := by
    unfold Lminus
    rw [← hD, ← hs, lt_div_iff₀ (by linarith)]
    nlinarith
  have hn0 : (0 : ℝ) < nOf q y := nOf_pos q y
  have hlo1 := add_one_le_log_nOf q y
  rw [← Real.log_lt_log_iff hy0 hn0]
  linarith

end H4

end HIST1
