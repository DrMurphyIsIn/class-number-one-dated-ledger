import HIST1.H8.Cells
import HIST1.H8.Tail
import HIST1.H3
import HIST1.Route.FTC

/-!
# HIST1.H8.Core: the core analytic theorem `Hyp q → q < Q0`, `Q0 = 32381` (proof v3.2, 8.1-8.3)

Proof 8.1: under `Hyp(q)`, with `y = e^7 q` and the inert prime `p ∈ (y, n(q)]` of H4, the lower bound (Lo') of H7 and the
upper bound (U) of H6 hold for the same `D`, so `(Lo') - (U) = G(log p) ≤ 0`; `G` is concave on `[4, ∞)`, and (C1)-(C3)
give `G(Ly) > 0` and `G(Lmax) > 0` with `Ly < log p ≤ Lmax`, a contradiction. (C1)-(C3) hold for every `q ≥ 32381` by
`HIST1.H8.margins_of_mem_Icc` (S2, `[g, 14]`), `HIST1.H8.margins_of_ge` (S3 and 8.2, `[14, ∞)`) and the rational endpoint
comparison `e^g ≤ 32381` (`HIST1.H8.g_le_log`).

Interfaces (glue). H6 (MATRIX track) and H7's (Lo') (H7 track) are not yet modules; they enter as hypotheses on a function
`X : ℕ → ℝ` that the glue instantiates with `p ↦ log D(q, p)/(S p²)`:
* `hU`: for every prime `p` inert for `q` with `40 ≤ p`, `4 √q < p`: `X p ≤ Ubound q p`, the right side of (U),
  `log p/2 + log q/4 - log 2 + √(2 √q/p) + log p/40 + 4 log p/p`;
* `hLo`: for every real `y ≥ q/4` with `y > 40` and every prime `p` inert for `q` with `y < p`, `4 √q < p`:
  `LoBound q y p ≤ X p`, the right side of (Lo'), `log p - 3/2 - Cbar(y) - Σ(p) - e_S(y)`, with `Σ = HIST1.H3.Sigma`
  ((H3.2) at `Y = p`) and `Cbar`, `e_S` as in `HIST1.H8.Cbarx`, `HIST1.H8.eSx` (proof 7.3, 7.4).
-/

set_option autoImplicit false

namespace HIST1.H8

open Real

/-! ## Convexity of the terms of `E` (proof 8.1, "Concavity") -/

theorem hasDerivAt_lin_mul_exp (α β c L : ℝ) :
    HasDerivAt (fun L => (α * L + β) * Real.exp (-L / c)) ((α - (α * L + β) / c) * Real.exp (-L / c)) L := by
  have hlin : HasDerivAt (fun L => α * L + β) α L := by
    simpa using ((hasDerivAt_id L).const_mul α).add_const β
  have hexp : HasDerivAt (fun L => Real.exp (-L / c)) (Real.exp (-L / c) * (-1 / c)) L := by
    have : HasDerivAt (fun L => -L / c) (-1 / c) L := by simpa using (hasDerivAt_id L).neg.div_const c
    exact this.exp
  have := hlin.mul hexp
  convert this using 1
  ring

/-- `(α L + β) e^(-L/c)` is convex on a convex `D` where `(α L + β)/c² - 2α/c ≥ 0` on `D` (S7e, by the FTC route of
proof 8.1): with `f' = (-(α/c) L + (α - β/c)) e^(-L/c)` and `f'' = ((α L + β)/c² - 2α/c) e^(-L/c)`, `f'` is
nondecreasing on `D` (`f'(t) - f'(s) = ∫_s^t f''`), so `f(y) - f(z) ≥ (y - z) f'(z)` and `f(z) - f(x) ≤ (z - x) f'(z)`,
and the chord inequality at `z = a x + (1 - a) y` follows by weighting. -/
theorem convexOn_lin_mul_exp {α β c : ℝ} {D : Set ℝ} (hD : Convex ℝ D)
    (hpos : ∀ L ∈ D, 0 ≤ (α * L + β) / c ^ 2 - 2 * α / c) :
    ConvexOn ℝ D (fun L => (α * L + β) * Real.exp (-L / c)) := by
  have hd1 : ∀ L, HasDerivAt (fun L => (α * L + β) * Real.exp (-L / c))
      ((-α / c * L + (α - β / c)) * Real.exp (-L / c)) L := fun L =>
    (hasDerivAt_lin_mul_exp α β c L).congr_deriv (by ring)
  have hd2 : ∀ L, HasDerivAt (fun L => (-α / c * L + (α - β / c)) * Real.exp (-L / c))
      ((-(-α / c) / c * L + (-α / c - (α - β / c) / c)) * Real.exp (-L / c)) L := fun L =>
    (hasDerivAt_lin_mul_exp (-α / c) (α - β / c) c L).congr_deriv (by ring)
  have hc2 : Continuous (fun L => (-(-α / c) / c * L + (-α / c - (α - β / c) / c)) * Real.exp (-L / c)) :=
    continuous_iff_continuousAt.2 fun L =>
      (hasDerivAt_lin_mul_exp (-(-α / c) / c) (-α / c - (α - β / c) / c) c L).continuousAt
  have hc1 : Continuous (fun L => (-α / c * L + (α - β / c)) * Real.exp (-L / c)) :=
    continuous_iff_continuousAt.2 fun L => (hd2 L).continuousAt
  -- f' is nondecreasing on D: f'(t) - f'(s) = ∫_s^t f'' ≥ 0
  have mono1 : ∀ s ∈ D, ∀ t ∈ D, s ≤ t →
      (-α / c * s + (α - β / c)) * Real.exp (-s / c) ≤ (-α / c * t + (α - β / c)) * Real.exp (-t / c) := by
    intro s hs t ht hst
    have hI := HIST1.Route.ftc_sub_eq_integral hst (fun L _ => hd2 L) hc2.continuousOn
    have hn : 0 ≤ ∫ L in s..t, (-(-α / c) / c * L + (-α / c - (α - β / c) / c)) * Real.exp (-L / c) :=
      intervalIntegral.integral_nonneg hst fun L hL => by
        have hLD : L ∈ D := hD.ordConnected.out hs ht hL
        have e : -(-α / c) / c * L + (-α / c - (α - β / c) / c) = (α * L + β) / c ^ 2 - 2 * α / c := by ring
        rw [e]
        exact mul_nonneg (hpos L hLD) (Real.exp_pos _).le
    linarith
  -- the chord, for x ≤ y, at z = a x + (1 - a) y
  have chord : ∀ x ∈ D, ∀ y ∈ D, x ≤ y → ∀ a : ℝ, 0 ≤ a → 0 ≤ 1 - a →
      (α * (a * x + (1 - a) * y) + β) * Real.exp (-(a * x + (1 - a) * y) / c) ≤
        a * ((α * x + β) * Real.exp (-x / c)) + (1 - a) * ((α * y + β) * Real.exp (-y / c)) := by
    intro x hx y hy hxy a ha hb
    obtain ⟨z, hz⟩ : ∃ z, z = a * x + (1 - a) * y := ⟨_, rfl⟩
    rw [← hz]
    have hxz : x ≤ z := by rw [hz]; linarith [mul_nonneg hb (sub_nonneg.2 hxy)]
    have hzy : z ≤ y := by rw [hz]; linarith [mul_nonneg ha (sub_nonneg.2 hxy)]
    have hzD : z ∈ D := hD.ordConnected.out hx hy ⟨hxz, hzy⟩
    obtain ⟨k, hk⟩ : ∃ k, k = (-α / c * z + (α - β / c)) * Real.exp (-z / c) := ⟨_, rfl⟩
    -- f(y) - f(z) ≥ (y - z) f'(z)
    have hR : (y - z) * k ≤ (α * y + β) * Real.exp (-y / c) - (α * z + β) * Real.exp (-z / c) := by
      have hd : ∀ L ∈ Set.Icc z y, HasDerivAt (fun L => (α * L + β) * Real.exp (-L / c) - L * k)
          ((-α / c * L + (α - β / c)) * Real.exp (-L / c) - k) L :=
        fun L _ => (hd1 L).sub (hasDerivAt_mul_const k)
      have hI := HIST1.Route.ftc_sub_eq_integral hzy hd (hc1.sub continuous_const).continuousOn
      have hn : 0 ≤ ∫ L in z..y, ((-α / c * L + (α - β / c)) * Real.exp (-L / c) - k) :=
        intervalIntegral.integral_nonneg hzy fun L hL => by
          have := mono1 z hzD L (hD.ordConnected.out hx hy ⟨hxz.trans hL.1, hL.2⟩) hL.1
          linarith
      linarith
    -- f(z) - f(x) ≤ (z - x) f'(z)
    have hL : (α * z + β) * Real.exp (-z / c) - (α * x + β) * Real.exp (-x / c) ≤ (z - x) * k := by
      have hd : ∀ L ∈ Set.Icc x z, HasDerivAt (fun L => L * k - (α * L + β) * Real.exp (-L / c))
          (k - (-α / c * L + (α - β / c)) * Real.exp (-L / c)) L :=
        fun L _ => (hasDerivAt_mul_const k).sub (hd1 L)
      have hI := HIST1.Route.ftc_sub_eq_integral hxz hd (continuous_const.sub hc1).continuousOn
      have hn : 0 ≤ ∫ L in x..z, (k - (-α / c * L + (α - β / c)) * Real.exp (-L / c)) :=
        intervalIntegral.integral_nonneg hxz fun L hL => by
          have := mono1 L (hD.ordConnected.out hx hy ⟨hL.1, hL.2.trans hzy⟩) z hzD hL.2
          linarith
      linarith
    have hkz : k * z = k * (a * x + (1 - a) * y) := by rw [hz]
    have h1 := mul_le_mul_of_nonneg_left hR hb
    have h2 := mul_le_mul_of_nonneg_left hL ha
    linarith
  refine ⟨hD, ?_⟩
  intro x hx y hy a b ha hb hab
  simp only [smul_eq_mul]
  obtain rfl : b = 1 - a := by linarith
  rcases le_total x y with hxy | hxy
  · exact chord x hx y hy hxy a ha hb
  · have := chord y hy x hx hxy (1 - a) hb (by linarith)
    rw [show (1 - a) * y + (1 - (1 - a)) * x = a * x + (1 - a) * y by ring] at this
    linarith

theorem convex_A : ConvexOn ℝ (Set.Ici 4) (fun L => (1 * L + 0) * Real.exp (-L / 2)) :=
  convexOn_lin_mul_exp (convex_Ici 4) (fun L hL => by
    have : (4 : ℝ) ≤ L := hL
    norm_num
    linarith)

theorem convex_B : ConvexOn ℝ (Set.Ici 4) (fun L => (0 * L + 1) * Real.exp (-L / 2)) :=
  convexOn_lin_mul_exp (convex_Ici 4) (fun L _ => by norm_num)

theorem convex_C : ConvexOn ℝ (Set.Ici 4) (fun L => (1 * L + 0) * Real.exp (-L / 1)) :=
  convexOn_lin_mul_exp (convex_Ici 4) (fun L hL => by
    have : (4 : ℝ) ≤ L := hL
    norm_num
    linarith)

/-- **Concavity** (proof 8.1): `G` is concave on `[4, ∞)` (linear minus convex). -/
theorem G_concave (lam Q Y Ly : ℝ) : ConcaveOn ℝ (Set.Ici 4) (fun L => Gx lam Q Y Ly L) := by
  refine ⟨convex_Ici 4, ?_⟩
  intro x hx y hy a b ha hb hab
  have hA := convex_A.2 hx hy ha hb hab
  have hB := convex_B.2 hx hy ha hb hab
  have hC := convex_C.2 hx hy ha hb hab
  simp only [smul_eq_mul, one_mul, add_zero, zero_mul, zero_add, div_one] at hA hB hC ⊢
  obtain rfl : b = 1 - a := by linarith
  have k0 : 0 ≤ 5 / (6 * Real.sqrt Q) := by positivity
  have k1 : 0 ≤ 2 / Real.sqrt Q := by positivity
  have k2 : 0 ≤ Real.sqrt 2 * Real.exp (lam / 4) := by positivity
  have hsq : (a * x + (1 - a) * y) ^ 2 ≤ a * x ^ 2 + (1 - a) * y ^ 2 := by
    nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x - y))]
  have m0 := mul_le_mul_of_nonneg_left hsq k0
  have m1 := mul_le_mul_of_nonneg_left hA k1
  have m2 := mul_le_mul_of_nonneg_left hB k2
  have m3 := mul_le_mul_of_nonneg_left hC (by norm_num : (0 : ℝ) ≤ 4)
  unfold Gx Ex
  linarith

/-! ## The bounds (U) and (Lo') and their difference -/

noncomputable section

/-- The right side of (U) (proof 6.2; MATRIX track's H6 statement). -/
def Ubound (q p : ℕ) : ℝ :=
  Real.log p / 2 + Real.log q / 4 - Real.log 2 + Real.sqrt (2 * Real.sqrt q / p) + Real.log p / 40 +
    4 * Real.log p / p

/-- The right side of (Lo') (proof 7.5): `log p - 3/2 - Cbar(y) - Σ(p) - e_S(y)`. -/
def LoBound (q : ℕ) (y : ℝ) (p : ℕ) : ℝ :=
  Real.log p - 3 / 2 - Cbarx y - HIST1.H3.Sigma q p - eSx y (Real.log y)

end

/-- `(Lo') - (U) = G(log p)` (proof 8.1, "Writing L = log p and inserting Σ(p) ..."). -/
theorem lo_sub_U {q p : ℕ} (hq : 0 < q) (hp : 0 < p) (y : ℝ) :
    LoBound q y p - Ubound q p = Gx (Real.log q) q y (Real.log y) (Real.log p) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  set lam := Real.log (q : ℝ) with hlam
  set L := Real.log (p : ℝ) with hL
  have hqe : (q : ℝ) = Real.exp lam := (Real.exp_log hq0).symm
  have hpe : (p : ℝ) = Real.exp L := (Real.exp_log hp0).symm
  have l4 : Real.log ((q : ℝ) / 4) = lam - Real.log 4 := Real.log_div hq0.ne' (by norm_num)
  have s1 : Real.sqrt (p : ℝ) = Real.exp (L / 2) := by rw [hpe, sqrt_exp]
  have s2 : Real.sqrt (Real.sqrt (q : ℝ)) = Real.exp (lam / 4) := by
    rw [hqe, sqrt_exp, sqrt_exp]; congr 1; ring
  have e1 : Real.exp (-L / 2) = (Real.exp (L / 2))⁻¹ := by rw [← Real.exp_neg]; congr 1; ring
  have e2 : Real.exp (-L) = (p : ℝ)⁻¹ := by rw [Real.exp_neg, hpe]
  have e3 : Real.exp (-lam) = (q : ℝ)⁻¹ := by rw [Real.exp_neg, hqe]
  have hsp : 0 < Real.exp (L / 2) := Real.exp_pos _
  have hsq0 : 0 ≤ Real.sqrt (q : ℝ) := Real.sqrt_nonneg _
  unfold LoBound Ubound HIST1.H3.Sigma Gx Ex K0x
  rw [Real.sqrt_mul hq0.le, Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), s1, s2,
    l4, e1, e2, e3]
  field_simp
  ring

/-! ## The core theorem -/

/-- (C1)-(C3) at every `q ≥ 32381` (S2 on `[g, 14]`, S3 and 8.2 beyond, `e^g ≤ 32381`). -/
theorem margins_of_ge_Q0 {q : ℕ} (hq : 32381 ≤ q) : Margins (Real.log q) := by
  rcases le_total (Real.log q) 14 with h | h
  · exact margins_of_mem_Icc (g_le_log hq) h
  · exact margins_of_ge h

/-- **Core analytic theorem, conditional on the H6 and H7 interfaces** (proof v3.2, 8.1-8.3, PLAN §4 Core):
`HIST1.Hyp q → q < 32381`. -/
theorem lt_Q0 (q : ℕ) (hq : HIST1.Hyp q) (X : ℕ → ℝ)
    (hU : ∀ p : ℕ, p.Prime → ELEM.IsInert (ELEM.cq q) p → 40 ≤ p → 4 * Real.sqrt q < p → X p ≤ Ubound q p)
    (hLo : ∀ (y : ℝ) (p : ℕ), p.Prime → ELEM.IsInert (ELEM.cq q) p → (q : ℝ) / 4 ≤ y → 40 < y → y < p →
      4 * Real.sqrt q < p → LoBound q y p ≤ X p) :
    q < 32381 := by
  by_contra hcon
  push Not at hcon
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq.prime.pos
  have hq1 : (32381 : ℝ) ≤ q := by exact_mod_cast hcon
  set lam := Real.log (q : ℝ) with hlam
  have hlam0 : 0 ≤ lam := Real.log_nonneg (by linarith)
  set y := Real.exp (lam + 7) with hy
  have hqe : Real.exp lam = q := Real.exp_log hq0
  have hlogy : Real.log y = lam + 7 := Real.log_exp _
  have h7 : (8 : ℝ) ≤ Real.exp 7 := by have := Real.add_one_le_exp 7; linarith
  have hyq : y = Real.exp 7 * q := by rw [hy, Real.exp_add, hqe]; ring
  have hy8 : 8 * (q : ℝ) ≤ y := by rw [hyq]; nlinarith
  obtain ⟨hC1, hC2, hC3⟩ := margins_of_ge_Q0 hcon
  rw [← hlam, hqe, ← hy] at hC1 hC2 hC3
  -- H4 at y = e^7 q
  have h104 : 10 ^ 4 ≤ q := by omega
  have hy4 : (q : ℝ) / 4 ≤ y := by linarith
  have hLy : 6 ≤ Real.log y := by rw [hlogy]; linarith
  have hC2' : (0.02 : ℝ) ≤ 1 - 4 * HIST1.H4.A q y * HIST1.H4.K q y := by
    show (0.02 : ℝ) ≤ 1 - 4 * Ax q y * Kx q y (Real.log y)
    rw [hlogy]
    have : Dx (q : ℝ) y (lam + 7) = 1 - 4 * Ax q y * Kx q y (lam + 7) := rfl
    norm_num
    linarith
  have hny := HIST1.H4.lt_nOf q h104 y hy4 hLy hC2'
  have hH3 := HIST1.H3.nonInertSum_le_H3ynBound q hq (by omega) y hy4 (HIST1.H4.nOf q y) hny
  obtain ⟨_, hlogn, p, hp, hpi, hyp, hpn⟩ := HIST1.H4.exists_inert_prime_nOf q hq h104 y hy4 hLy hC2' hH3
  -- the prime p
  have hp0 : (0 : ℝ) < p := by linarith
  have hsq : Real.sqrt (q : ℝ) ≤ q := by
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith
  have h4sq : 4 * Real.sqrt q < (p : ℝ) := by linarith
  have h40 : 40 ≤ p := by
    have : (40 : ℝ) < p := by linarith
    exact_mod_cast this.le
  have hU' := hU p hp hpi h40 h4sq
  have hLo' := hLo y p hp hpi hy4 (by linarith) hyp h4sq
  have hG := lo_sub_U hq.prime.pos hp.pos y
  rw [hlogy, ← hlam] at hG
  have hGle : Gx lam q y (lam + 7) (Real.log p) ≤ 0 := by linarith
  -- log p ∈ [Ly, Lmax]
  have hLp1 : lam + 7 ≤ Real.log p := by
    rw [← hlogy]
    exact Real.log_le_log (Real.exp_pos _) hyp.le
  have hLp2 : Real.log p ≤ Lmaxx q y (lam + 7) := by
    have hn : (p : ℝ) ≤ HIST1.H4.nOf q y := by exact_mod_cast hpn
    have h1 : Real.log p ≤ Real.log (HIST1.H4.nOf q y) := Real.log_le_log hp0 hn
    have h2 : HIST1.H4.Lminus q y + 1.01 = Lmaxx q y (lam + 7) := by
      show 2 * Kx q y (Real.log y) / (1 + Real.sqrt (1 - 4 * Ax q y * Kx q y (Real.log y))) + 1.01 = _
      rw [hlogy]
      simp only [Lmaxx, Dx]
      norm_num
    linarith
  have hconc := G_concave lam q y (lam + 7)
  have hmin := hconc.ge_on_segment (x := lam + 7) (y := Lmaxx q y (lam + 7)) (z := Real.log p)
    (Set.mem_Ici.mpr (by linarith)) (Set.mem_Ici.mpr (by linarith))
    (by rw [segment_eq_Icc (by linarith)]; exact ⟨hLp1, hLp2⟩)
  have : 0 < min (Gx lam q y (lam + 7) (lam + 7)) (Gx lam q y (lam + 7) (Lmaxx q y (lam + 7))) :=
    lt_min hC1 hC3
  linarith

end HIST1.H8
