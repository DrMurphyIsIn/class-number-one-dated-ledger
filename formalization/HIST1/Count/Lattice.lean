import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SumIntegralComparisons
import HIST1.Hyp

/-!
# HIST1.Count.Lattice: the lattice count of the non-inert primes, (H3.1) (proof v3.2, section 3)

Transcribes the paragraph "Lattice count" of section 3 of the HIST-1 proof (proof v3.2, md5 eeb7fdaf). Under
`HIST1.Hyp q`, every non-inert prime `l` (the ramified prime `q` included) is a value `f(u, v) = u² + uv + c v²`,
`c = (q + 1)/4`, with `v ≠ 0`. Normalised to `v ≥ 1` and `w = 2u + v ≥ 0`, it gives a lattice point with
`4 l = w² + q v²`, and distinct primes give distinct points. Row `v` (`1 ≤ v ≤ V = √(4x/q)`) holds at most
`√(4x - q v²)/2 + 1 = √x √(1 - (v/V)²) + 1` points. With `√(1 - t²) ≤ 1 - t²/2` and the comparison of the sum of
the decreasing function `s ↦ √x (1 - (s/V)²/2)` with its integral over `[0, V]`, which is `(5/6) V √x`:

`N(x) ≤ 5x/(3 √q) + 2 √x/√q` for every `x > 0` (H3.1; `2 √x/√q = 2 √(x/q)`).

This is van Dijk's count with his constants 5/3 and 2 (van Dijk, hexagon:2610.00568v1, p. 1). The argument re-proves,
over `HIST1.Hyp` and with the proof's constants, the lattice-point argument of ELEM's `ELEM.Count.Lattice` (credited;
not vendored, since it imports `ELEM.Hypotheses`). The pairing of primes with lattice points was suggested in the Tao
thread by Kyle Pratt.
-/

set_option autoImplicit false

namespace HIST1.H3

open Real Finset

variable {q : ℕ}

/-! ## The norm form -/

/-- `4 c = q + 1` for `c = (q + 1)/4` and `q ≡ 3 (mod 8)`. -/
theorem four_mul_cq (hq : Hyp q) : 4 * (ELEM.cq q : ℤ) = q + 1 := by
  have h := hq.mod_eight
  have : 4 * ((q + 1) / 4) = q + 1 := by omega
  unfold ELEM.cq
  exact_mod_cast this

/-- `4 f(u, v) = (2u + v)² + q v²`. -/
theorem four_mul_norm (hq : Hyp q) (u v : ℤ) :
    4 * (u ^ 2 + u * v + (ELEM.cq q : ℤ) * v ^ 2) = (2 * u + v) ^ 2 + q * v ^ 2 := by
  linear_combination v ^ 2 * four_mul_cq hq

/-- A non-inert prime is `f(u, v)` with `v ≥ 1` and `w = 2u + v ≥ 0`: `v ≠ 0` since `f(u, 0) = u²` is not prime;
`(u, v) ↦ (-u, -v)` makes `v > 0`, and `(u, v) ↦ (-u - v, v)` replaces `w` by `-w`. -/
theorem exists_rep_norm (hq : Hyp q) {p : ℕ} (hp : p.Prime) (hn : ¬ ELEM.IsInert (ELEM.cq q) p) :
    ∃ u v : ℤ, 1 ≤ v ∧ 0 ≤ 2 * u + v ∧ u ^ 2 + u * v + (ELEM.cq q : ℤ) * v ^ 2 = p := by
  obtain ⟨a, b, hab⟩ := hq.rep p hp hn
  have hb : b ≠ 0 := by
    rintro rfl
    have hpi : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    have h1 : (p : ℤ) = a * a := by rw [← hab]; ring
    rcases hpi.irreducible.isUnit_or_isUnit h1 with hu | hu <;>
    · rcases Int.isUnit_iff.mp hu with rfl | rfl <;>
      · have : (p : ℤ) = 1 := by rw [h1]; norm_num
        exact hp.one_lt.ne' (by exact_mod_cast this)
  obtain ⟨a', b', hb', hab'⟩ :
      ∃ a' b' : ℤ, 1 ≤ b' ∧ a' ^ 2 + a' * b' + (ELEM.cq q : ℤ) * b' ^ 2 = p := by
    rcases lt_or_gt_of_ne hb with h | h
    · exact ⟨-a, -b, by omega, by rw [← hab]; ring⟩
    · exact ⟨a, b, by omega, hab⟩
  rcases le_or_gt 0 (2 * a' + b') with h | h
  · exact ⟨a', b', hb', h, hab'⟩
  · exact ⟨-a' - b', b', hb', by omega, by rw [← hab']; ring⟩

/-! ## The lattice box -/

/-- `√(4x - q v²)` for the row `v = i + 1`. -/
noncomputable def rowW (q : ℕ) (x : ℝ) (i : ℕ) : ℝ := √(4 * x - q * ((i : ℝ) + 1) ^ 2)

/-- The box: rows `v = i + 1 ≤ √(4x/q)`, and in row `v` the integers `u` with `0 ≤ 2u + v ≤ √(4x - q v²)`. -/
noncomputable def box (q : ℕ) (x : ℝ) : Finset (Σ _ : ℕ, ℤ) :=
  (range ⌊√(4 * x / q)⌋₊).sigma fun i =>
    Icc ⌈-((i : ℝ) + 1) / 2⌉ ⌊(-((i : ℝ) + 1) + rowW q x i) / 2⌋

/-- `f(u, v)` at the point `(i, u)`, `v = i + 1`. -/
def normAt (q : ℕ) (z : Σ _ : ℕ, ℤ) : ℤ :=
  z.2 ^ 2 + z.2 * ((z.1 : ℤ) + 1) + (ELEM.cq q : ℤ) * ((z.1 : ℤ) + 1) ^ 2

/-- Integers in a real interval `[lo, hi]`, `lo ≤ hi`: at most `hi - lo + 1`. -/
theorem card_Icc_ceil_floor_le {lo hi : ℝ} (h : lo ≤ hi) :
    ((Icc ⌈lo⌉ ⌊hi⌋).card : ℝ) ≤ hi - lo + 1 := by
  by_cases hle : ⌈lo⌉ ≤ ⌊hi⌋ + 1
  · have hc := Int.card_Icc_of_le _ _ hle
    have h1 : ((Icc ⌈lo⌉ ⌊hi⌋).card : ℝ) = ((⌊hi⌋ + 1 - ⌈lo⌉ : ℤ) : ℝ) := by
      rw [← hc]; norm_cast
    rw [h1]; push_cast
    linarith [Int.floor_le hi, Int.le_ceil lo]
  · have : (Icc ⌈lo⌉ ⌊hi⌋).card = 0 := by
      rw [Int.card_Icc]; omega
    rw [this]; push_cast; linarith

/-- Row `v` holds at most `√(4x - q v²)/2 + 1` points (a fixed parity of `w` in `[0, √(4x - q v²)]`). -/
theorem card_box_le (q : ℕ) (x : ℝ) :
    ((box q x).card : ℝ) ≤ ∑ i ∈ range ⌊√(4 * x / q)⌋₊, (rowW q x i / 2 + 1) := by
  rw [box, card_sigma]; push_cast
  refine sum_le_sum fun i _ => ?_
  have hw : 0 ≤ rowW q x i := Real.sqrt_nonneg _
  have := card_Icc_ceil_floor_le (lo := -((i : ℝ) + 1) / 2) (hi := (-((i : ℝ) + 1) + rowW q x i) / 2)
    (by linarith)
  linarith

/-! ## The row sum against the integral -/

/-- `√(1 - t²) ≤ 1 - t²/2`, in the form `√(4x - q s²)/2 ≤ √x - q s²/(8 √x)` for `q s² ≤ 4x`, `x > 0`. -/
theorem half_sqrt_le {x s : ℝ} (hx : 0 < x) (hs : (q : ℝ) * s ^ 2 ≤ 4 * x) :
    √(4 * x - q * s ^ 2) / 2 ≤ √x - q * s ^ 2 / (8 * √x) := by
  set r := √x with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 hx
  have hrr : r ^ 2 = x := Real.sq_sqrt hx.le
  have hhalf : q * s ^ 2 / (8 * r) ≤ r / 2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hpos : 0 ≤ r - q * s ^ 2 / (8 * r) := by linarith
  have hsq : 4 * x - q * s ^ 2 ≤ (2 * (r - q * s ^ 2 / (8 * r))) ^ 2 := by
    have e : (2 * (r - q * s ^ 2 / (8 * r))) ^ 2 = 4 * r ^ 2 - q * s ^ 2 + (q * s ^ 2 / (8 * r)) ^ 2 * 4 := by
      field_simp
      ring
    rw [e, hrr]
    nlinarith [sq_nonneg (q * s ^ 2 / (8 * r))]
  have := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq (by linarith)] at this
  linarith

open Classical in
/-- **(H3.1).** For `x > 0`, the number `N(x)` of non-inert primes `l ≤ x` (the ramified prime `q` included) is at
most `5x/(3 √q) + 2 √x/√q`. -/
theorem card_nonInert_le (hq : Hyp q) {x : ℝ} (hx : 0 < x) :
    (((Icc 0 ⌊x⌋₊).filter fun k => k.Prime ∧ ¬ ELEM.IsInert (ELEM.cq q) k).card : ℝ) ≤
      5 * x / (3 * √q) + 2 * √x / √q := by
  classical
  set P := (Icc 0 ⌊x⌋₊).filter fun k => k.Prime ∧ ¬ ELEM.IsInert (ELEM.cq q) k
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq.prime.pos
  -- each non-inert prime `p ≤ x` has a point of norm `p` in the box
  have hfib : ∀ p ∈ P, ((box q x).filter fun z => normAt q z = p).Nonempty := by
    intro p hpP
    obtain ⟨hpI, hp, hn⟩ := by simpa [P] using hpP
    obtain ⟨u, v, hv, hw, huv⟩ := exists_rep_norm hq hp hn
    have h4 := four_mul_norm hq u v
    rw [huv] at h4
    have hpx : (p : ℝ) ≤ x := (Nat.cast_le.mpr hpI).trans (Nat.floor_le hx.le)
    have h4r : 4 * (p : ℝ) = (2 * (u : ℝ) + v) ^ 2 + q * (v : ℝ) ^ 2 := by exact_mod_cast h4
    set i := (v - 1).toNat with hi
    have hiv : ((i : ℤ) + 1) = v := by rw [hi, Int.toNat_of_nonneg (by omega)]; ring
    have hivr : ((i : ℝ) + 1) = v := by exact_mod_cast hiv
    have hw' : (0 : ℝ) ≤ 2 * (u : ℝ) + v := by exact_mod_cast hw
    refine ⟨⟨i, u⟩, ?_⟩
    rw [mem_filter, box, mem_sigma, mem_range, mem_Icc, Int.ceil_le, Int.le_floor]
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · rw [Nat.lt_iff_add_one_le]
      apply Nat.le_floor
      push_cast
      rw [hivr]
      apply Real.le_sqrt_of_sq_le
      rw [le_div_iff₀ hq0]
      nlinarith [sq_nonneg (2 * (u : ℝ) + v)]
    · rw [hivr]
      linarith
    · unfold rowW
      rw [hivr]
      have : 2 * (u : ℝ) + v ≤ √(4 * x - q * (v : ℝ) ^ 2) := Real.le_sqrt_of_sq_le (by linarith)
      linarith
    · simp only [normAt, hiv]
      exact huv
  -- the fibres are disjoint, so `#P ≤ #box`
  have hdisj : (P : Set ℕ).PairwiseDisjoint fun p => (box q x).filter fun z => normAt q z = p := by
    intro p _ p' _ hpp'
    simp only [Function.onFun]
    rw [disjoint_filter]
    intro z _ h1 h2
    exact hpp' (by rw [h1] at h2; exact_mod_cast h2)
  have hsub : (P.biUnion fun p => (box q x).filter fun z => normAt q z = p) ⊆ box q x :=
    biUnion_subset.mpr fun p _ => filter_subset _ _
  have hP : P.card ≤ (box q x).card := by
    calc P.card = ∑ p ∈ P, 1 := by rw [sum_const, smul_eq_mul, mul_one]
      _ ≤ ∑ p ∈ P, ((box q x).filter fun z => normAt q z = p).card :=
          sum_le_sum fun p hp => Finset.card_pos.mpr (hfib p hp)
      _ = (P.biUnion fun p => (box q x).filter fun z => normAt q z = p).card :=
          (card_biUnion hdisj).symm
      _ ≤ (box q x).card := card_le_card hsub
  have hP' : (P.card : ℝ) ≤ (box q x).card := by exact_mod_cast hP
  -- the row sum
  set r := √x with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 hx
  have hrr : r ^ 2 = x := Real.sq_sqrt hx.le
  set V := √(4 * x / q) with hV
  have hV0 : 0 ≤ V := Real.sqrt_nonneg _
  have hVV : V ^ 2 = 4 * x / q := Real.sq_sqrt (by positivity)
  set m := ⌊V⌋₊ with hm
  have hmV : (m : ℝ) ≤ V := Nat.floor_le hV0
  set h : ℝ → ℝ := fun s => r - q / (8 * r) * s ^ 2 with hh
  have hqs : ∀ s : ℝ, 0 ≤ s → s ≤ V → (q : ℝ) * s ^ 2 ≤ 4 * x := by
    intro s hs0 hsV
    have : s ^ 2 ≤ V ^ 2 := pow_le_pow_left₀ hs0 hsV 2
    rw [hVV, le_div_iff₀ hq0] at this
    linarith
  have hhnn : ∀ s : ℝ, 0 ≤ s → s ≤ V → 0 ≤ h s := by
    intro s hs0 hsV
    have h1 := hqs s hs0 hsV
    have : q / (8 * r) * s ^ 2 ≤ r / 2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith
    simp only [hh]
    linarith
  have hrow : ∀ i ∈ range m, rowW q x i / 2 ≤ h ((i : ℝ) + 1) := by
    intro i hi
    rw [mem_range] at hi
    have hiV : (i : ℝ) + 1 ≤ V := by
      have : ((i + 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast hi
      push_cast at this
      linarith
    have := half_sqrt_le (q := q) hx (hqs ((i : ℝ) + 1) (by positivity) hiV)
    unfold rowW
    simp only [hh]
    rw [← hr] at this
    have e : q * ((i : ℝ) + 1) ^ 2 / (8 * r) = q / (8 * r) * ((i : ℝ) + 1) ^ 2 := by ring
    linarith
  have hanti : AntitoneOn h (Set.Icc 0 (0 + m)) := by
    intro s hs t ht hst
    simp only [hh]
    have : s ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ hs.1 hst 2
    have hc : 0 ≤ q / (8 * r) := by positivity
    nlinarith
  have hsumint := hanti.sum_le_integral
  simp only [zero_add] at hsumint
  have hhc : Continuous h := by simp only [hh]; fun_prop
  have hint_mono : ∫ s in (0 : ℝ)..m, h s ≤ ∫ s in (0 : ℝ)..V, h s := by
    have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
      (a := 0) (b := (m : ℝ)) (c := V) (hhc.intervalIntegrable _ _) (hhc.intervalIntegrable _ _)
    have hnn : 0 ≤ ∫ s in (m : ℝ)..V, h s :=
      intervalIntegral.integral_nonneg hmV fun s hs => hhnn s ((Nat.cast_nonneg m).trans hs.1) hs.2
    linarith
  have hint : ∫ s in (0 : ℝ)..V, h s = V * r - q / (8 * r) * (V ^ 3 / 3) := by
    have hF : ∀ s ∈ Set.uIcc (0 : ℝ) V,
        HasDerivAt (fun s => r * s - q / (8 * r) * (s ^ 3 / 3)) (h s) s := by
      intro s _
      have := ((hasDerivAt_id s).const_mul r).sub (((hasDerivAt_pow 3 s).div_const 3).const_mul
        ((q : ℝ) / (8 * r)))
      convert this using 1
      · funext t
        simp
      · show r - (q : ℝ) / (8 * r) * s ^ 2 = _
        norm_num
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hhc.intervalIntegrable _ _)]
    ring
  have hsum_row : ∑ i ∈ range m, h ((i : ℝ) + 1) ≤ V * r - q / (8 * r) * (V ^ 3 / 3) := by
    have e : ∑ i ∈ range m, h ((i : ℝ) + 1) = ∑ i ∈ range m, h (((i + 1 : ℕ) : ℝ)) := by
      refine sum_congr rfl fun i _ => ?_
      push_cast
      rfl
    rw [e, ← hint]
    exact hsumint.trans hint_mono
  have hsum : ∑ i ∈ range m, (rowW q x i / 2 + 1) ≤ V * r - q / (8 * r) * (V ^ 3 / 3) + V := by
    rw [sum_add_distrib]
    simp only [sum_const, card_range, nsmul_eq_mul, mul_one]
    have := sum_le_sum hrow
    linarith
  -- `V r - q V³/(24 r) = (5/6) V r = 5x/(3 √q)` and `V = 2 √x/√q`
  have hsq : 0 < √(q : ℝ) := Real.sqrt_pos.2 hq0
  have hsqq : √(q : ℝ) ^ 2 = q := Real.sq_sqrt hq0.le
  have hVe : V = 2 * r / √q := by
    rw [hV, Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hfin : V * r - q / (8 * r) * (V ^ 3 / 3) + V = 5 * x / (3 * √q) + 2 * r / √q := by
    rw [hVe, ← hrr]
    generalize √(q : ℝ) = sq at hsq hsqq ⊢
    rw [← hsqq]
    field_simp
    ring
  have := (card_box_le q x).trans hsum
  linarith

end HIST1.H3
