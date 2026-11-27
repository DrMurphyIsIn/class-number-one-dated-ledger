import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# HIST1.Factorial: Legendre's three facts (proof v3.2, 4.2)

Transcribes section 4.2 of the HIST-1 proof (proof v3.2, md5 eeb7fdaf), the three facts about `n!` that H4 uses:

* `HIST1.log_factorial_eq_sum`: `log n! = ∑_{p ≤ n} v_p(n!) log p` ((L1) and (L3));
* `HIST1.sub_one_mul_factorization_factorial_le`: `(p - 1) v_p(n!) ≤ n`, through the finite geometric sum
  `∑_{j < m} n / p^(j+1)` ((L2), Euclid IX.35);
* `HIST1.mul_log_sub_le_log_factorial`: `n log n - n ≤ log n!`, from `n^n / n! ≤ e^n` ((L4), the exponential series
  through `Real.pow_div_factorial_le_exp`).

They are proved afresh here (PLAN_v0.2 §4 (K)); they carry the content of the lower-bound lemmas of ELEM's Mertens module,
which is not imported. The count behind (L2) is the paper's own, with `e_p(m) = padicValNat p m`, the largest `j` with
`p^j ∣ m` (proof 4.2):

* `HIST1.sum_padicVal_eq_sum_div`: (L1), `∑_{m ≤ n} e_p(m) = ∑_{j ≥ 1} ⌊n / p^j⌋`, by counting the pairs `(m, j)` with
  `p^j ∣ m` in two ways; the count of multiples `HIST1.sum_ite_dvd_succ_eq_div` is proved by induction;
* `HIST1.padicVal_factorial_eq_sum`: `e_p(n!) = ∑_{m ≤ n} e_p(m)`, from `e_p(a b) = e_p(a) + e_p(b)` (Euclid VII.30);
* `HIST1.sub_one_mul_sum_div_le`: (L2), `(p - 1) ∑_{j ≥ 1} ⌊n / p^j⌋ ≤ n`, the finite geometric sum (Euclid IX.35).

In `HIST1.sub_one_mul_factorization_factorial_le`, `v_p(n!)` is the exponent of `p` in Mathlib's `Nat.factorization` of
`n!`; it is at most `e_p(n!)` (`Nat.factorization_le_padicValNat`: `p^(v_p(n!)) ∣ n!`, existence of the factorisation
only, S8), and the steps above are combined inside that proof.
-/

set_option autoImplicit false

open Nat

namespace HIST1

/-- (L1) and (L3) of proof 4.2: `log n! = ∑_{p ≤ n prime} v_p(n!) log p`. -/
theorem log_factorial_eq_sum (n : ℕ) :
    Real.log (n ! : ℝ) = ∑ p ∈ Nat.primesLE n, ((n !).factorization p : ℝ) * Real.log p := by
  have hprod : ((n ! : ℕ) : ℝ) = ∏ p ∈ (n !).primeFactors, ((p : ℝ) ^ ((n !).factorization p)) := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self (Nat.factorial_ne_zero n)]
    rw [Finsupp.prod, Nat.support_factorization]
    push_cast
    rfl
  have hsub : (n !).primeFactors ⊆ Nat.primesLE n := by
    intro p hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpd : p ∣ n ! := Nat.dvd_of_mem_primeFactors hp
    rw [Nat.primesLE, Nat.mem_primesBelow]
    exact ⟨Nat.lt_succ_of_le ((Nat.Prime.dvd_factorial hpp).1 hpd), hpp⟩
  rw [hprod, Real.log_prod]
  · rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun p _ => ?_
      rw [Real.log_pow]
    · intro p _ hp
      rw [Nat.factorization_eq_zero_of_not_dvd]
      · simp
      · intro hd
        apply hp
        have hpp : p.Prime := by
          rename_i hmem
          rw [Nat.primesLE, Nat.mem_primesBelow] at hmem
          exact hmem.2
        exact Nat.mem_primeFactors.2 ⟨hpp, hd, Nat.factorial_ne_zero n⟩
  · intro p hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    exact pow_ne_zero _ (by exact_mod_cast hpp.ne_zero)

/-- The finite geometric sum of (L2) (Euclid IX.35), multiplied out:
`(p - 1) ∑_{j < m} n / p^(j+1) = n - n / p^m` for `p ≠ 0`. -/
theorem sub_one_mul_geom_sum (p n : ℝ) (hp : p ≠ 0) (m : ℕ) :
    (p - 1) * ∑ j ∈ Finset.range m, n / p ^ (j + 1) = n - n / p ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    field_simp
    ring

/-- The count of multiples in (L1) (proof 4.2): exactly `⌊n / d⌋` of `1, ..., n` are multiples of `d`, written
`∑_{m < n} [d ∣ m + 1] = ⌊n / d⌋`; by induction on `n`. -/
theorem sum_ite_dvd_succ_eq_div (d n : ℕ) :
    ∑ m ∈ Finset.range n, (if d ∣ m + 1 then 1 else 0) = n / d := by
  induction n with
  | zero => rw [Finset.sum_range_zero, Nat.zero_div]
  | succ n ih => rw [Finset.sum_range_succ, ih, Nat.succ_div]

/-- `∑_{j < n} [j + 1 ≤ v] = min(v, n)`. -/
theorem sum_ite_succ_le_eq_min (v n : ℕ) :
    ∑ j ∈ Finset.range n, (if j + 1 ≤ v then 1 else 0) = min v n := by
  induction n with
  | zero =>
    rw [Finset.sum_range_zero]
    omega
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    split_ifs with h <;> omega

/-- `e_p(n!) = ∑_{m ≤ n} e_p(m)` with `e_p = padicValNat p` (proof 4.2), from `e_p(a b) = e_p(a) + e_p(b)`
(Euclid VII.30) by induction on `n`. -/
theorem padicVal_factorial_eq_sum {p : ℕ} (hp : p.Prime) (n : ℕ) :
    padicValNat p (n !) = ∑ m ∈ Finset.range n, padicValNat p (m + 1) := by
  haveI := Fact.mk hp
  induction n with
  | zero =>
    rw [Nat.factorial_zero, Finset.sum_range_zero]
    -- `e_p(1) = 0`, since `p ∤ 1`
    by_contra h
    have h1 : p ^ 1 ∣ 1 := (padicValNat_dvd_iff_le one_ne_zero).2 (Nat.one_le_iff_ne_zero.2 h)
    rw [pow_one, Nat.dvd_one] at h1
    exact hp.one_lt.ne' h1
  | succ n ih =>
    rw [Nat.factorial_succ, padicValNat.mul (Nat.succ_ne_zero n) (Nat.factorial_ne_zero n), ih,
      Finset.sum_range_succ, add_comm]

/-- (L1) of proof 4.2: `∑_{m ≤ n} e_p(m) = ∑_{j ≥ 1} ⌊n / p^j⌋` with `e_p = padicValNat p`. Count the pairs `(m, j)`
with `m ≤ n`, `j ≥ 1` and `p^j ∣ m` in two ways: for fixed `m` there are `e_p(m)` values of `j`, and for fixed `j`
there are `⌊n / p^j⌋` values of `m`. The terms with `j > n` are zero (`p^j > j`), so `j` runs over `1, ..., n`. -/
theorem sum_padicVal_eq_sum_div {p : ℕ} (hp : p.Prime) (n : ℕ) :
    ∑ m ∈ Finset.range n, padicValNat p (m + 1) = ∑ j ∈ Finset.range n, n / p ^ (j + 1) := by
  haveI := Fact.mk hp
  -- for fixed `m`: `e_p(m + 1) = #{j < n : p^(j+1) ∣ m + 1}`
  have hm : ∀ m ∈ Finset.range n,
      padicValNat p (m + 1) = ∑ j ∈ Finset.range n, (if p ^ (j + 1) ∣ m + 1 then 1 else 0) := by
    intro m hmn
    rw [Finset.mem_range] at hmn
    have hm0 : m + 1 ≠ 0 := Nat.succ_ne_zero m
    -- `e_p(m + 1) ≤ n`: `p^(e_p(m+1)) ∣ m + 1 ≤ n` and `e < p^e`
    have hv : padicValNat p (m + 1) ≤ n := by
      have h2 : p ^ padicValNat p (m + 1) ≤ m + 1 :=
        Nat.le_of_dvd (Nat.succ_pos m) ((padicValNat_dvd_iff_le hm0).2 le_rfl)
      have h3 : padicValNat p (m + 1) < p ^ padicValNat p (m + 1) := Nat.lt_pow_self hp.one_lt
      omega
    have hj : ∀ j ∈ Finset.range n, (if p ^ (j + 1) ∣ m + 1 then 1 else 0) =
        (if j + 1 ≤ padicValNat p (m + 1) then 1 else 0) := by
      intro j _
      by_cases h : j + 1 ≤ padicValNat p (m + 1)
      · rw [ite_eq_left ((padicValNat_dvd_iff_le hm0).2 h), ite_eq_left h]
      · rw [ite_eq_right (fun h' : p ^ (j + 1) ∣ m + 1 => h ((padicValNat_dvd_iff_le hm0).1 h')),
          ite_eq_right h]
    rw [Finset.sum_congr rfl hj, sum_ite_succ_le_eq_min, min_eq_left hv]
  -- for fixed `j`: `#{m < n : p^(j+1) ∣ m + 1} = ⌊n / p^(j+1)⌋`
  rw [Finset.sum_congr rfl hm, Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => sum_ite_dvd_succ_eq_div (p ^ (j + 1)) n

/-- (L2) of proof 4.2: `(p - 1) ∑_{j=1}^{m} ⌊n / p^j⌋ ≤ n`, from `⌊n / p^j⌋ ≤ n / p^j` and the finite geometric sum
(Euclid IX.35). -/
theorem sub_one_mul_sum_div_le {p : ℕ} (hp : p.Prime) (n m : ℕ) :
    ((p : ℝ) - 1) * ((∑ j ∈ Finset.range m, n / p ^ (j + 1) : ℕ) : ℝ) ≤ n := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  have hcast : ((∑ j ∈ Finset.range m, n / p ^ (j + 1) : ℕ) : ℝ) ≤
      ∑ j ∈ Finset.range m, (n : ℝ) / (p : ℝ) ^ (j + 1) := by
    rw [Nat.cast_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    exact_mod_cast Nat.cast_div_le
  have hgeom := sub_one_mul_geom_sum (p : ℝ) n hp0.ne' m
  have hnonneg : (0 : ℝ) ≤ n / (p : ℝ) ^ m := by positivity
  calc ((p : ℝ) - 1) * ((∑ j ∈ Finset.range m, n / p ^ (j + 1) : ℕ) : ℝ)
      ≤ ((p : ℝ) - 1) * ∑ j ∈ Finset.range m, (n : ℝ) / (p : ℝ) ^ (j + 1) :=
        mul_le_mul_of_nonneg_left hcast (by linarith)
    _ = n - n / (p : ℝ) ^ m := hgeom
    _ ≤ n := by linarith

/-- (L2) of proof 4.2: `(p - 1) v_p(n!) ≤ n`, with `v_p(n!)` the exponent of `p` in `n!`. It is at most `e_p(n!)`
(`Nat.factorization_le_padicValNat`), `e_p(n!) = ∑_{m ≤ n} e_p(m)`, (L1) turns this into `∑_j ⌊n / p^j⌋`, and the
finite geometric sum bounds that. -/
theorem sub_one_mul_factorization_factorial_le {p : ℕ} (hp : p.Prime) (n : ℕ) :
    ((p : ℝ) - 1) * ((n !).factorization p : ℝ) ≤ n := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  have hle : (n !).factorization p ≤ ∑ j ∈ Finset.range n, n / p ^ (j + 1) :=
    calc (n !).factorization p ≤ padicValNat p (n !) := Nat.factorization_le_padicValNat
      _ = ∑ m ∈ Finset.range n, padicValNat p (m + 1) := padicVal_factorial_eq_sum hp n
      _ = ∑ j ∈ Finset.range n, n / p ^ (j + 1) := sum_padicVal_eq_sum_div hp n
  calc ((p : ℝ) - 1) * ((n !).factorization p : ℝ)
      ≤ ((p : ℝ) - 1) * ((∑ j ∈ Finset.range n, n / p ^ (j + 1) : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hle) (by linarith)
    _ ≤ n := sub_one_mul_sum_div_le hp n n

/-- (L4) of proof 4.2: `n log n - n ≤ log n!`, since `n^n / n! ≤ e^n` (the exponential series). -/
theorem mul_log_sub_le_log_factorial (n : ℕ) : (n : ℝ) * Real.log n - n ≤ Real.log (n ! : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hf : (0 : ℝ) < (n ! : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have h := Real.pow_div_factorial_le_exp (x := (n : ℝ)) hn'.le n
  rw [div_le_iff₀ hf] at h
  have hlog := Real.log_le_log (by positivity) h
  rw [Real.log_pow, Real.log_mul (Real.exp_pos _).ne' hf.ne', Real.log_exp] at hlog
  linarith

/-- The opening display of the proof of H4 (4.3), first two steps: `log n! ≤ n ∑_{p ≤ n} log p / (p - 1)`. -/
theorem log_factorial_le_mul_sum (n : ℕ) :
    Real.log (n ! : ℝ) ≤ n * ∑ p ∈ Nat.primesLE n, Real.log p / ((p : ℝ) - 1) := by
  rw [log_factorial_eq_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun p hp => ?_
  rw [Nat.primesLE, Nat.mem_primesBelow] at hp
  have hpp := hp.2
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
    linarith
  have hlog : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hpp.one_lt.le)
  have hL2 := sub_one_mul_factorization_factorial_le hpp n
  rw [mul_div_assoc', le_div_iff₀ hp1]
  calc ((n !).factorization p : ℝ) * Real.log p * ((p : ℝ) - 1)
      = (((p : ℝ) - 1) * ((n !).factorization p : ℝ)) * Real.log p := by ring
    _ ≤ n * Real.log p := mul_le_mul_of_nonneg_right hL2 hlog

end HIST1
