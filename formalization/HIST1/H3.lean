import HIST1.Count.Lattice
import HIST1.H4

/-!
# HIST1.H3: sparsity of the non-inert primes, (H3.2) and (H3.3) (proof v3.2, section 3)

Transcribes the paragraphs "Partial summation" and "The (y, n] form" of section 3 of the HIST-1 proof (proof v3.2,
md5 eeb7fdaf), from the lattice count (H3.1) of `HIST1.Count.Lattice`.

The identity `(log l)/l = (log b)/b + ∫_l^b (log t - 1) t^{-2} dt`, the fundamental theorem of calculus for
`-log t / t`, is summed over the non-inert primes `l` in `(a, b]`, and the finite sum is exchanged with the integral by
the additivity and linearity of the integral alone (inside `weight_le`: by induction on the integer `M`, for the primes
of `(a, M]`, splitting each integral at `M`, so that only integrals of continuous functions occur). On `[M, b]` the
number of these primes is at most `N(t) ≤ G(t) = 5t/(3 √q) + 2 √t/√q` (H3.1), and for `t ≥ a ≥ e` the factor
`log t - 1` is nonnegative, so `G` may be inserted; not counting the primes `≤ a` is the proof's dropping of the `-N(y)`
terms. The integral of `G(t) (log t - 1)/t²` is computed with the two antiderivatives of the proof, combined as
`antiderivH`, and the term `-4 (log b + 1)/√(q b)` is dropped. This gives, for `e ≤ a ≤ b`, the weight of the
non-inert primes in `(a, b]` (`weight_le`), and from it:

* `nonInertSum_le_H3ynBound`: (H3.3), in exactly the terms of `HIST1.H4` (`nonInertSum`, `H3ynBound`), for
  `q ≥ 11`, `y ≥ q/4` and an integer `n > y`; `y ≥ q/4 ≥ 11/4 > e` uses `e < 2.72` (`exp_one_lt`), proved from the
  exponential series;
* `nonInertSumLE_le_Sigma`: (H3.2), `∑_{non-inert l ≤ Y} (log l)/l ≤ Σ(Y)` for `q ≥ 11` and every `Y ≥ q/4`; the sum
  starts above `q/4` since a non-inert prime `l` has `4 l > q` (`Hyp(q)(c)`, `q` odd).

The partial-summation argument re-proves ELEM's `ELEM.Count.Partial` (credited; not vendored) over `HIST1.Hyp` with
the proof's constants. The count and the shape of (H3.2) are van Dijk's (hexagon:2610.00568v1, p. 1, N(x) and (3)).

Numerics: `e < 2.72` from `Real.exp_bound'` (the partial sum `1 + 1 + 1/2 + 1/6 + 1/24` and the tail bound `1/100`);
no numerical-constant lemma of Mathlib is used.
-/

set_option autoImplicit false

namespace HIST1.H3

open Real Finset MeasureTheory

variable {q : ℕ}

/-- `e < 2.72` (proof, coarse bound (iii)): `65/24 + 1/100 < 2.72`, from the exponential series. -/
theorem exp_one_lt : Real.exp 1 < 2.72 := by
  have h := Real.exp_bound' (x := 1) (by norm_num) (by norm_num) (n := 5) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

open Classical in
/-- The indicator of the non-inert primes; its partial sums `∑_{k ≤ t}` count the non-inert primes `≤ t`. -/
noncomputable def nonInertInd (q : ℕ) (k : ℕ) : ℝ :=
  if k.Prime ∧ ¬ ELEM.IsInert (ELEM.cq q) k then 1 else 0

/-- The majorant `G(t) = 5t/(3 √q) + 2 √t/√q` of `N(t)` (H3.1). -/
noncomputable def countBound (q : ℕ) (t : ℝ) : ℝ := 5 * t / (3 * √q) + 2 * √t / √q

/-- An antiderivative of `f'(t) G(t)`, `f(t) = log t / t`: minus the sum of the proof's two antiderivatives,
`(5/(3 √q)) ((log² t)/2 - log t)` and `(2/√q) (-2 (log t + 1) t^{-1/2})`. -/
noncomputable def antiderivH (q : ℕ) (t : ℝ) : ℝ :=
  5 / (6 * √q) * (2 * log t - log t ^ 2) + 4 * (log t + 1) / (√q * √t)

theorem sum_nonInertInd_le (hq : Hyp q) {t : ℝ} (ht : 0 < t) :
    ∑ k ∈ Icc 0 ⌊t⌋₊, nonInertInd q k ≤ countBound q t := by
  classical
  have h := card_nonInert_le hq ht
  unfold nonInertInd countBound
  rw [sum_boole]
  convert h

theorem sum_nonInertInd_nonneg (q : ℕ) (t : ℝ) : 0 ≤ ∑ k ∈ Icc 0 ⌊t⌋₊, nonInertInd q k :=
  sum_nonneg fun k _ => by unfold nonInertInd; split_ifs <;> norm_num

/-- `(log t / t)' = (1 - log t)/t²`. -/
theorem hasDerivAt_log_div {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun x => log x / x) ((1 - log t) / t ^ 2) t := by
  have := (Real.hasDerivAt_log ht.ne').div (hasDerivAt_id' t) ht.ne'
  convert this using 1
  field_simp

/-- `antiderivH' = f' G`. -/
theorem hasDerivAt_antiderivH (hq0 : (0 : ℝ) < q) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (antiderivH q) ((1 - log t) / t ^ 2 * countBound q t) t := by
  have hl := Real.hasDerivAt_log ht.ne'
  have hs := Real.hasDerivAt_sqrt ht.ne'
  have hst : 0 < √t := Real.sqrt_pos.mpr ht
  have hsq : 0 < √(q : ℝ) := Real.sqrt_pos.mpr hq0
  have h1 := (((hl.const_mul 2).sub (hl.pow 2)).const_mul (5 / (6 * √(q : ℝ))))
  have h2 := ((hl.add_const 1).const_mul 4).div (hs.const_mul (√(q : ℝ)))
    (mul_ne_zero hsq.ne' hst.ne')
  have := h1.add h2
  unfold antiderivH
  convert this using 1
  unfold countBound
  obtain ⟨s, hs0, rfl⟩ : ∃ s, 0 < s ∧ t = s ^ 2 := ⟨√t, hst, (Real.sq_sqrt ht.le).symm⟩
  rw [Real.sqrt_sq hs0.le]
  generalize log (s ^ 2) = L
  field_simp
  ring

/-- `f(t) G(t) - antiderivH(t) = (5/(6 √q)) log² t - (2 log t + 4)/(√q √t)`. -/
theorem boundary_identity (hq0 : (0 : ℝ) < q) {t : ℝ} (ht : 0 < t) :
    log t / t * countBound q t - antiderivH q t =
      5 / (6 * √q) * log t ^ 2 - (2 * log t + 4) / (√q * √t) := by
  have hsq : 0 < √(q : ℝ) := Real.sqrt_pos.mpr hq0
  unfold countBound antiderivH
  obtain ⟨s, hs0, rfl⟩ : ∃ s, 0 < s ∧ t = s ^ 2 :=
    ⟨√t, Real.sqrt_pos.mpr ht, (Real.sq_sqrt ht.le).symm⟩
  rw [Real.sqrt_sq hs0.le]
  generalize log (s ^ 2) = L
  field_simp
  ring

open Classical in
/-- **The weight of the non-inert primes in `(a, b]`.** For `e ≤ a ≤ b`,
`∑_{a < l ≤ b non-inert} (log l)/l ≤ (5/(6 √q)) (log² b - log² a + 2 log a) + 2 log b/(√q √b) + 4 (log a + 1)/(√q √a)`
(proof, section 3: the identity, `N ≤ G`, and the dropped terms `-f(a) N(a)` and `-4 (log b + 1)/(√q √b)`). -/
theorem weight_le (hq : Hyp q) {a b : ℝ} (ha : exp 1 ≤ a) (hab : a ≤ b) :
    ∑ p ∈ (Ioc ⌊a⌋₊ ⌊b⌋₊).filter (fun k => k.Prime ∧ ¬ ELEM.IsInert (ELEM.cq q) k), log (p : ℝ) / p ≤
      5 / (6 * √q) * (log b ^ 2 - log a ^ 2 + 2 * log a) + 2 * log b / (√q * √b) +
        4 * (log a + 1) / (√q * √a) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq.prime.pos
  have hsq : 0 < √(q : ℝ) := Real.sqrt_pos.mpr hq0
  have ha0 : 0 < a := (exp_pos 1).trans_le ha
  have hb0 : 0 < b := ha0.trans_le hab
  have hloga : 1 ≤ log a := by rw [← log_exp 1]; exact log_le_log (exp_pos 1) ha
  have hlogb : 1 ≤ log b := hloga.trans (log_le_log ha0 hab)
  -- `(log t - 1)/t²`, the derivative of `-log t / t`, is `≥ 0` for `t ≥ a ≥ e`; both integrands are continuous
  have hgnn : ∀ t, a ≤ t → 0 ≤ (log t - 1) / t ^ 2 := fun t ht =>
    div_nonneg (by have := log_le_log ha0 ht; linarith) (sq_nonneg t)
  have hgc : ∀ c, ContinuousOn (fun t => (log t - 1) / t ^ 2) (Set.Icc a c) := fun c => by
    refine ContinuousOn.div ((Real.continuousOn_log.mono fun t ht => ?_).sub continuousOn_const)
      (continuousOn_pow 2) fun t ht => (pow_pos (ha0.trans_le ht.1) 2).ne'
    exact (ha0.trans_le ht.1).ne'
  have hGc : ∀ c, ContinuousOn (fun t => countBound q t * ((log t - 1) / t ^ 2)) (Set.Icc a c) := fun c => by
    refine ContinuousOn.mul ?_ (hgc c)
    unfold countBound; fun_prop
  -- the number of the non-inert primes of `(a, M]` is at most `N(t) ≤ G(t)` for `t ≥ M` (H3.1)
  have hcount : ∀ (M : ℕ) (t : ℝ), 0 < t → (M : ℝ) ≤ t →
      (((Ioc ⌊a⌋₊ M).filter (fun k => k.Prime ∧ ¬ ELEM.IsInert (ELEM.cq q) k)).card : ℝ) ≤ countBound q t := by
    intro M t ht hMt
    refine le_trans ?_ (card_nonInert_le hq ht)
    refine Nat.cast_le.2 (card_le_card fun l hl => ?_)
    rw [mem_filter, mem_Ioc] at hl
    rw [mem_filter, mem_Icc]
    exact ⟨⟨Nat.zero_le l, Nat.le_floor ((Nat.cast_le.2 hl.1.2).trans hMt)⟩, hl.2⟩
  -- the exchange of the sum over the non-inert primes of `(a, M]` with the integral (S7d), by induction on `M`:
  -- each `∫_l^c` is split at `M + 1`, and on `[M + 1, c]` all these primes are counted
  have hex : ∀ (M : ℕ) (c : ℝ), a ≤ c → (M : ℝ) ≤ c →
      ∑ l ∈ (Ioc ⌊a⌋₊ M).filter (fun k => k.Prime ∧ ¬ ELEM.IsInert (ELEM.cq q) k),
          ∫ t in (l : ℝ)..c, (log t - 1) / t ^ 2 ≤
        ∫ t in a..c, countBound q t * ((log t - 1) / t ^ 2) := by
    have hGnn : ∀ c, a ≤ c → 0 ≤ ∫ t in a..c, countBound q t * ((log t - 1) / t ^ 2) := fun c hac =>
      intervalIntegral.integral_nonneg hac fun t ht =>
        mul_nonneg (by have ht0 : 0 < t := ha0.trans_le ht.1; unfold countBound; positivity) (hgnn t ht.1)
    intro M
    induction M with
    | zero =>
      intro c hac _
      rw [Ioc_eq_empty_of_le (Nat.zero_le _), filter_empty, sum_empty]
      exact hGnn c hac
    | succ M ih =>
      intro c hac hMc
      rcases le_or_gt (M + 1) ⌊a⌋₊ with hM | hM
      · rw [Ioc_eq_empty_of_le hM, filter_empty, sum_empty]
        exact hGnn c hac
      have ham : a ≤ ((M + 1 : ℕ) : ℝ) := by
        have h : (⌊a⌋₊ : ℝ) + 1 ≤ ((M + 1 : ℕ) : ℝ) := by exact_mod_cast hM
        exact (Nat.lt_floor_add_one a).le.trans h
      have hsub : ∀ {x y : ℝ}, a ≤ x → x ≤ y → y ≤ c → Set.uIcc x y ⊆ Set.Icc a c :=
        fun hax hxy hyc => Set.uIcc_subset_Icc ⟨hax, hxy.trans hyc⟩ ⟨hax.trans hxy, hyc⟩
      have hgi : ∀ {x y : ℝ}, a ≤ x → x ≤ y → y ≤ c →
          IntervalIntegrable (fun t => (log t - 1) / t ^ 2) MeasureTheory.volume x y :=
        fun hax hxy hyc => ((hgc c).mono (hsub hax hxy hyc)).intervalIntegrable
      -- the primes of `(a, M + 1]` lie in `[a, M + 1]`
      have hS : ∀ l ∈ (Ioc ⌊a⌋₊ (M + 1)).filter (fun k => k.Prime ∧ ¬ ELEM.IsInert (ELEM.cq q) k),
          a ≤ (l : ℝ) ∧ (l : ℝ) ≤ ((M + 1 : ℕ) : ℝ) := by
        intro l hl
        rw [mem_filter, mem_Ioc] at hl
        have h1 : ⌊a⌋₊ + 1 ≤ l := hl.1.1
        have h2 : ((⌊a⌋₊ + 1 : ℕ) : ℝ) ≤ l := by exact_mod_cast h1
        push_cast at h2
        exact ⟨(Nat.lt_floor_add_one a).le.trans h2, by exact_mod_cast hl.1.2⟩
      -- split each integral at `M + 1`; the term `l = M + 1` of the first part is `0`
      have hsplit : ∑ l ∈ (Ioc ⌊a⌋₊ (M + 1)).filter (fun k => k.Prime ∧ ¬ ELEM.IsInert (ELEM.cq q) k),
            ∫ t in (l : ℝ)..c, (log t - 1) / t ^ 2 =
          ∑ l ∈ (Ioc ⌊a⌋₊ M).filter (fun k => k.Prime ∧ ¬ ELEM.IsInert (ELEM.cq q) k),
            (∫ t in (l : ℝ)..((M + 1 : ℕ) : ℝ), (log t - 1) / t ^ 2) +
          (((Ioc ⌊a⌋₊ (M + 1)).filter (fun k => k.Prime ∧ ¬ ELEM.IsInert (ELEM.cq q) k)).card : ℝ) *
            ∫ t in ((M + 1 : ℕ) : ℝ)..c, (log t - 1) / t ^ 2 := by
        have h : ∀ l ∈ (Ioc ⌊a⌋₊ (M + 1)).filter (fun k => k.Prime ∧ ¬ ELEM.IsInert (ELEM.cq q) k),
            ∫ t in (l : ℝ)..c, (log t - 1) / t ^ 2 =
              (∫ t in (l : ℝ)..((M + 1 : ℕ) : ℝ), (log t - 1) / t ^ 2) +
                ∫ t in ((M + 1 : ℕ) : ℝ)..c, (log t - 1) / t ^ 2 := fun l hl =>
          (intervalIntegral.integral_add_adjacent_intervals (hgi (hS l hl).1 (hS l hl).2 hMc)
            (hgi ham hMc le_rfl)).symm
        rw [sum_congr rfl h, sum_add_distrib, sum_const, nsmul_eq_mul]
        congr 1
        refine (sum_subset (filter_subset_filter _ (Ioc_subset_Ioc_right (Nat.le_succ M)))
          fun l hl hl' => ?_).symm
        rw [mem_filter, mem_Ioc] at hl hl'
        have hlM : l = M + 1 := by
          by_contra hne
          exact hl' ⟨⟨hl.1.1, by omega⟩, hl.2⟩
        subst hlM
        exact intervalIntegral.integral_same
      -- the primes of `(a, M]`, on `[a, M + 1]`
      have hIH := ih ((M + 1 : ℕ) : ℝ) ham (by exact_mod_cast Nat.le_succ M)
      -- on `[M + 1, c]` every prime of `(a, M + 1]` is counted, and `(log t - 1)/t² ≥ 0`
      have hlast : (((Ioc ⌊a⌋₊ (M + 1)).filter (fun k => k.Prime ∧ ¬ ELEM.IsInert (ELEM.cq q) k)).card : ℝ) *
            ∫ t in ((M + 1 : ℕ) : ℝ)..c, (log t - 1) / t ^ 2 ≤
          ∫ t in ((M + 1 : ℕ) : ℝ)..c, countBound q t * ((log t - 1) / t ^ 2) := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_mono_on hMc
          (((continuousOn_const.mul (hgc c)).mono (hsub ham hMc le_rfl)).intervalIntegrable)
          (((hGc c).mono (hsub ham hMc le_rfl)).intervalIntegrable) fun t ht => ?_
        exact mul_le_mul_of_nonneg_right (hcount (M + 1) t (ha0.trans_le (ham.trans ht.1)) ht.1)
          (hgnn t (ham.trans ht.1))
      have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
        (((hGc c).mono (hsub le_rfl ham hMc)).intervalIntegrable)
        (((hGc c).mono (hsub ham hMc le_rfl)).intervalIntegrable)
      rw [hsplit, ← hadd]
      linarith
  -- the identity `(log l)/l = (log b)/b + ∫_l^b (log t - 1)/t²` for each non-inert prime `l` of `(a, b]`
  have hident : ∀ l ∈ (Ioc ⌊a⌋₊ ⌊b⌋₊).filter (fun k => k.Prime ∧ ¬ ELEM.IsInert (ELEM.cq q) k),
      log (l : ℝ) / l = log b / b + ∫ t in (l : ℝ)..b, (log t - 1) / t ^ 2 := by
    intro l hl
    rw [mem_filter, mem_Ioc] at hl
    have h1 : ⌊a⌋₊ + 1 ≤ l := hl.1.1
    have h2 : ((⌊a⌋₊ + 1 : ℕ) : ℝ) ≤ l := by exact_mod_cast h1
    push_cast at h2
    have hal : a ≤ l := (Nat.lt_floor_add_one a).le.trans h2
    have hlb : (l : ℝ) ≤ b := (Nat.cast_le.2 hl.1.2).trans (Nat.floor_le hb0.le)
    have hsub : Set.uIcc (l : ℝ) b ⊆ Set.Icc a b := Set.uIcc_subset_Icc ⟨hal, hlb⟩ ⟨hab, le_rfl⟩
    have h : ∫ t in (l : ℝ)..b, (log t - 1) / t ^ 2 = -(log b / b) - -(log (l : ℝ) / l) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => -(log x / x))
        (f' := fun t => (log t - 1) / t ^ 2)
        (fun t ht => (hasDerivAt_log_div (ha0.trans_le (hsub ht).1)).neg.congr_deriv
          (show -((1 - log t) / t ^ 2) = (log t - 1) / t ^ 2 by ring))
        (((hgc b).mono hsub).intervalIntegrable)
    rw [h]
    ring
  -- the identity summed over the primes, and the exchange of the sum with the integral
  rw [sum_congr rfl hident, sum_add_distrib, sum_const, nsmul_eq_mul]
  have hX := hex ⌊b⌋₊ b hab (Nat.floor_le hb0.le)
  -- the integral of `G(t) (log t - 1)/t²`, by the antiderivative `-antiderivH`
  have hftc : ∫ t in a..b, countBound q t * ((log t - 1) / t ^ 2) = antiderivH q a - antiderivH q b := by
    have h : ∫ t in a..b, countBound q t * ((log t - 1) / t ^ 2) = -antiderivH q b - -antiderivH q a :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => -antiderivH q x)
        (f' := fun t => countBound q t * ((log t - 1) / t ^ 2))
        (fun t ht => (hasDerivAt_antiderivH hq0
            (ha0.trans_le (by rw [Set.uIcc_of_le hab] at ht; exact ht.1))).neg.congr_deriv
          (show -((1 - log t) / t ^ 2 * countBound q t) = countBound q t * ((log t - 1) / t ^ 2) by ring))
        ((hGc b).intervalIntegrable_of_Icc hab)
    rw [h]
    ring
  -- the boundary term `#T (log b)/b ≤ G(b) (log b)/b`, and the dropped terms
  have hfb : 0 ≤ log b / b := div_nonneg (by linarith) hb0.le
  have hcardb := hcount ⌊b⌋₊ b hb0 (Nat.floor_le hb0.le)
  have hNb : (((Ioc ⌊a⌋₊ ⌊b⌋₊).filter (fun k => k.Prime ∧ ¬ ELEM.IsInert (ELEM.cq q) k)).card : ℝ) *
      (log b / b) ≤ log b / b * countBound q b := by
    rw [mul_comm (log b / b)]
    exact mul_le_mul_of_nonneg_right hcardb hfb
  have hid := boundary_identity hq0 hb0
  have hHa : antiderivH q a =
      5 / (6 * √q) * (2 * log a - log a ^ 2) + 4 * (log a + 1) / (√q * √a) := rfl
  have hdrop1 : 0 ≤ 2 * log b / (√q * √b) := by positivity
  have hdrop2 : 0 ≤ (2 * log b + 4) / (√q * √b) := by positivity
  have : 5 / (6 * √q) * (log b ^ 2 - log a ^ 2 + 2 * log a) =
      5 / (6 * √q) * log b ^ 2 + 5 / (6 * √q) * (2 * log a - log a ^ 2) := by ring
  linarith

/-! ## (H3.3), in the terms of `HIST1.H4` -/

/-- `11/4 > e`. -/
theorem exp_one_lt_eleven_div_four : Real.exp 1 < 11 / 4 := by
  have := exp_one_lt
  linarith

open Classical in
/-- **(H3.3) for `y ≥ e`.** For `e ≤ y < n`, `n` an integer,
`∑_{non-inert y < l ≤ n} (log l)/l ≤ (5/(6 √q)) (log² n - log² y + 2 log y) + 2 log n/√(q n) + 4 (log y + 1)/√(q y)`. -/
theorem nonInertSum_le_H3ynBound_of_exp_le (hq : Hyp q) {y : ℝ} (hy : exp 1 ≤ y) {n : ℕ} (hny : y < n) :
    H4.nonInertSum q y n ≤ H4.H3ynBound q y n := by
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hy0 : 0 ≤ y := (exp_pos 1).le.trans hy
  have hW := weight_le hq hy hny.le
  rw [Nat.floor_natCast] at hW
  have hset : (Nat.primesLE n).filter (fun l => ¬ ELEM.IsInert (ELEM.cq q) l ∧ y < l) =
      (Ioc ⌊y⌋₊ n).filter (fun k => k.Prime ∧ ¬ ELEM.IsInert (ELEM.cq q) k) := by
    ext l
    simp only [mem_filter, Nat.primesLE, Nat.mem_primesBelow, mem_Ioc, Nat.floor_lt hy0]
    constructor
    · rintro ⟨⟨hl, hp⟩, hn, hyl⟩
      exact ⟨⟨hyl, by omega⟩, hp, hn⟩
    · rintro ⟨⟨hyl, hl⟩, hp, hn⟩
      exact ⟨⟨by omega, hp⟩, hn, hyl⟩
  unfold H4.nonInertSum H4.H3ynBound
  rw [hset, Real.sqrt_mul hq0, Real.sqrt_mul hq0]
  exact hW

/-- **(H3.3)** (proof v3.2, section 3, "The (y, n] form"), in exactly the terms of `HIST1.H4`: for `Hyp(q)`,
`q ≥ 11`, real `y ≥ q/4` and an integer `n > y`, `nonInertSum q y n ≤ H3ynBound q y n`. This discharges the hypothesis
`hH3` of `HIST1.H4.exists_inert_prime` and `HIST1.H4.exists_inert_prime_nOf`. -/
theorem nonInertSum_le_H3ynBound (q : ℕ) (hq : Hyp q) (hq11 : 11 ≤ q) (y : ℝ) (hy : (q : ℝ) / 4 ≤ y)
    (n : ℕ) (hny : y < n) : H4.nonInertSum q y n ≤ H4.H3ynBound q y n := by
  have hq11' : (11 : ℝ) ≤ q := by exact_mod_cast hq11
  have he : exp 1 ≤ y := by
    have := exp_one_lt_eleven_div_four
    linarith
  exact nonInertSum_le_H3ynBound_of_exp_le hq he hny

/-! ## (H3.2) at every `Y ≥ q/4` -/

open Classical in
/-- `∑_{non-inert l ≤ Y} (log l)/l`, over primes `l` (the ramified prime `q` included). -/
noncomputable def nonInertSumLE (q : ℕ) (Y : ℝ) : ℝ :=
  ∑ l ∈ (Nat.primesLE ⌊Y⌋₊).filter (fun l => ¬ ELEM.IsInert (ELEM.cq q) l), Real.log l / l

/-- `Σ(Y) = (5/(6 √q)) (log² Y - log²(q/4) + 2 log(q/4)) + 2 log Y/√(q Y) + 8 (log(q/4) + 1)/q` (H3.2). -/
noncomputable def Sigma (q : ℕ) (Y : ℝ) : ℝ :=
  5 / (6 * Real.sqrt q) * (Real.log Y ^ 2 - Real.log ((q : ℝ) / 4) ^ 2 + 2 * Real.log ((q : ℝ) / 4)) +
    2 * Real.log Y / Real.sqrt (q * Y) + 8 * (Real.log ((q : ℝ) / 4) + 1) / q

/-- A non-inert prime `l` has `4 l > q` (`Hyp(q)(c)`; `4 l ≠ q` as `q` is odd). -/
theorem lt_four_mul_of_not_inert (hq : Hyp q) {l : ℕ} (hl : l.Prime) (hn : ¬ ELEM.IsInert (ELEM.cq q) l) :
    q < 4 * l := by
  have h1 : ¬ 4 * l < q := fun h => hn (hq.inert_of_lt l hl h)
  have h2 := hq.mod_eight
  omega

open Classical in
/-- **(H3.2)** (proof v3.2, section 3). For `Hyp(q)`, `q ≥ 11` and every real `Y ≥ q/4`,
`∑_{non-inert l ≤ Y} (log l)/l ≤ Σ(Y)`. -/
theorem nonInertSumLE_le_Sigma (q : ℕ) (hq : Hyp q) (hq11 : 11 ≤ q) (Y : ℝ) (hY : (q : ℝ) / 4 ≤ Y) :
    nonInertSumLE q Y ≤ Sigma q Y := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq.prime.pos
  have hq11' : (11 : ℝ) ≤ q := by exact_mod_cast hq11
  have ha : exp 1 ≤ (q : ℝ) / 4 := by
    have := exp_one_lt_eleven_div_four
    linarith
  have hW := weight_le hq ha hY
  have hset : (Nat.primesLE ⌊Y⌋₊).filter (fun l => ¬ ELEM.IsInert (ELEM.cq q) l) =
      (Ioc ⌊(q : ℝ) / 4⌋₊ ⌊Y⌋₊).filter (fun k => k.Prime ∧ ¬ ELEM.IsInert (ELEM.cq q) k) := by
    ext l
    simp only [mem_filter, Nat.primesLE, Nat.mem_primesBelow, mem_Ioc,
      Nat.floor_lt (by positivity : (0 : ℝ) ≤ q / 4)]
    constructor
    · rintro ⟨⟨hl, hp⟩, hn⟩
      have h4 : (q : ℝ) < 4 * l := by exact_mod_cast lt_four_mul_of_not_inert hq hp hn
      exact ⟨⟨by linarith, by omega⟩, hp, hn⟩
    · rintro ⟨⟨_, hl⟩, hp, hn⟩
      exact ⟨⟨by omega, hp⟩, hn⟩
  -- `√q √(q/4) = q/2`
  have hsq : 0 < √(q : ℝ) := Real.sqrt_pos.mpr hq0
  have hsqq : √(q : ℝ) * √(q : ℝ) = q := Real.mul_self_sqrt hq0.le
  have hs4 : √((q : ℝ) / 4) = √(q : ℝ) / 2 := by
    rw [Real.sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 4), show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hlast : 4 * (Real.log ((q : ℝ) / 4) + 1) / (√(q : ℝ) * √((q : ℝ) / 4)) =
      8 * (Real.log ((q : ℝ) / 4) + 1) / q := by
    have e : √(q : ℝ) * (√(q : ℝ) / 2) = q / 2 := by rw [mul_div_assoc', hsqq]
    rw [hs4, e]
    field_simp
    ring
  unfold nonInertSumLE Sigma
  rw [hset, Real.sqrt_mul hq0.le, ← hlast]
  exact hW

end HIST1.H3
