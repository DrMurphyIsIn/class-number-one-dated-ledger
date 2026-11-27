import HIST1.H8.Interval
import HIST1.Wheel

/-!
# HIST1.H8.Eval: the three margins of proof v3.2, 8.1-8.3, and their interval evaluation

The functions below are the formulas of proof v3.2 (4.3, 7.3, 7.4, 8.1), written as functions of real arguments
`lam = log q`, `Q = q`, `Y = y`, `Ly = log y` and `L`, so that they agree by definition with `HIST1.H4.A`, `HIST1.H4.K`
and `HIST1.H4.Lminus` at `Q = q`, `Ly = log y` (with `c6bar` in place of `c6`, proof 8.2 C-E6). The margins of (Q0-b),
at the real variable `lam`, take `Q = e^lam`, `y = e^(lam + c2)` with `c2 = 7`, `Ly = lam + 7`:
* (C1) `G(Ly) > 0`; (C2) `1 - 4AK ≥ 0.02`; (C3) `G(Lmax) > 0`, `Lmax = L- + 1.01` (`HIST1.H8.Margins`).

`cellOK` evaluates the three margins on an interval of `lam` with the arithmetic of `HIST1.H8.Interval`, in the order
of operations of the S2 certificate script (p1b/s2_q0_cert_cb3ac944.py, `margin_C1`, `margin_C2`, `margin_C3`), and
`cellOK_sound` proves that a passing cell certifies the three margins at every point of the interval.
-/

set_option autoImplicit false

namespace HIST1.H8

open Real

noncomputable section

/-- `A = (y/(y-1)) (5/(6 √q))` (proof 4.3). -/
def Ax (Q Y : ℝ) : ℝ := Y / (Y - 1) * (5 / (6 * Real.sqrt Q))

/-- `K` of proof 4.3 with `c6bar` (8.2), `Ly` standing for `log y`. -/
def Kx (Q Y Ly : ℝ) : ℝ :=
  1 + (Ly + 3 / Y) ^ 2 / 6 + c6bar +
    Y / (Y - 1) * (-(5 / (6 * Real.sqrt Q)) * (Ly ^ 2 - 2 * Ly) + (6 * Ly + 4) / Real.sqrt (Q * Y))

/-- `1 - 4AK` (C2). -/
def Dx (Q Y Ly : ℝ) : ℝ := 1 - 4 * Ax Q Y * Kx Q Y Ly

/-- `Lmax = L- + 1.01`, `L- = 2K/(1 + √(1 - 4AK))` (proof 4.3). -/
def Lmaxx (Q Y Ly : ℝ) : ℝ := 2 * Kx Q Y Ly / (1 + Real.sqrt (Dx Q Y Ly)) + 101 / 100

/-- `e_S(y) = 40 Ly/(y - 40) + 2 Ly/y` (proof 7.3). -/
def eSx (Y Ly : ℝ) : ℝ := 40 * Ly / (Y - 40) + 2 * Ly / Y

/-- `Cbar(y) = (log² alpha_max - log alpha_max + 11)/6`, `alpha_max = 40/(1 - 40/y)` (proof 7.4). -/
def Cbarx (Y : ℝ) : ℝ :=
  (Real.log (40 / (1 - 40 / Y)) ^ 2 - Real.log (40 / (1 - 40 / Y)) + 11) / 6

/-- `K0(y) = 3/2 - log 2 + Cbar(y)` (proof 8.1). -/
def K0x (Y : ℝ) : ℝ := 3 / 2 - Real.log 2 + Cbarx Y

/-- `E(L)` of proof 8.1, with `q^(1/4) e^(-L/2)` written `e^(lam/4) e^(-L/2)` and `8 (log(q/4) + 1)/q` written
`8 (lam - log 4 + 1) e^(-lam)`. -/
def Ex (lam Q Y Ly L : ℝ) : ℝ :=
  2 / Real.sqrt Q * L * Real.exp (-L / 2) + 8 * (lam - Real.log 4 + 1) * Real.exp (-lam) +
    Real.sqrt 2 * Real.exp (lam / 4) * Real.exp (-L / 2) + 4 * L * Real.exp (-L) + eSx Y Ly

/-- `G(L)` of proof 8.1. -/
def Gx (lam Q Y Ly L : ℝ) : ℝ :=
  19 / 40 * L - lam / 4 - K0x Y -
    5 / (6 * Real.sqrt Q) * (L ^ 2 - (lam - Real.log 4) ^ 2 + 2 * (lam - Real.log 4)) - Ex lam Q Y Ly L

/-- The three conditions (C1)-(C3) of proof 8.1 at `lam = log q`, with `y = e^(lam + 7)` (8.2, `c2 = 7`). -/
def Margins (lam : ℝ) : Prop :=
  0 < Gx lam (Real.exp lam) (Real.exp (lam + 7)) (lam + 7) (lam + 7) ∧
    2 / 100 ≤ Dx (Real.exp lam) (Real.exp (lam + 7)) (lam + 7) ∧
    0 < Gx lam (Real.exp lam) (Real.exp (lam + 7)) (lam + 7)
      (Lmaxx (Real.exp lam) (Real.exp (lam + 7)) (lam + 7))

end

/-! ## Flags -/

theorem ok_add {a b : Iv} (h : (a.add b).ok = true) : a.ok = true ∧ b.ok = true := by
  simpa [Iv.add] using h

theorem ok_sub {a b : Iv} (h : (a.sub b).ok = true) : a.ok = true ∧ b.ok = true := by
  simpa [Iv.sub, Iv.add, Iv.neg] using h

theorem ok_mul {a b : Iv} (h : (a.mul b).ok = true) : a.ok = true ∧ b.ok = true := by
  simp only [Iv.mul, Bool.and_eq_true] at h
  exact ⟨h.1.1.1, h.1.1.2⟩

theorem ok_div {a b : Iv} (h : (a.div b).ok = true) : a.ok = true ∧ b.ok = true := by
  simp only [Iv.div, Bool.and_eq_true] at h
  exact ⟨h.1.1.1, h.1.1.2⟩

theorem ok_log1m {N : ℕ} {a : Iv} (h : (a.log1m N).ok = true) : a.ok = true ∧ a.hi < Sc := by
  simp only [Iv.log1m, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1, h.2⟩

/-- Replace the real number by an equal one. -/
theorem mem_congr {x x' : ℝ} {a : Iv} (e : x' = x) (h : Mem x' a) : Mem x a := e ▸ h

/-- A membership proved under the result's own flag. -/
theorem mem_of_ok {x : ℝ} {a : Iv} (h : a.ok = true → Mem x a) : Mem x a := fun hok => h hok hok

/-! ## Constants -/

/-- The constant enclosures used by every cell. -/
structure Cst where
  log2 : Iv
  log4 : Iv
  log40 : Iv
  c6 : Iv
  sqrt2 : Iv

/-- `log 2`, `log 4 = 2 log 2`, `log 40 = 3 log 2 + log 5`, `c6bar`, `√2`. -/
def cst : Cst where
  log2 := log2I
  log4 := log2I.add log2I
  log40 := ((log2I.add log2I).add log2I).add log5I
  c6 := (((ofFrac 16 9).mul log2I).add ((ofFrac 1 3).mul log3I)).sub ((ofFrac 5 12).mul (log2I.mul log2I))
  sqrt2 := (ofInt 2).sqrt

/-- The constants of `cst` enclose their real values. -/
def CstOK (c : Cst) : Prop :=
  Mem (Real.log 2) c.log2 ∧ Mem (Real.log 4) c.log4 ∧ Mem (Real.log 40) c.log40 ∧ Mem c6bar c.c6 ∧
    Mem (Real.sqrt 2) c.sqrt2

theorem cst_ok : CstOK cst := by
  refine ⟨mem_log2, ?_, ?_, ?_, ?_⟩
  · have h := mem_add mem_log2 mem_log2
    rwa [show Real.log 2 + Real.log 2 = Real.log 4 by rw [HIST1.log_four]; ring] at h
  · have h := mem_add (mem_add (mem_add mem_log2 mem_log2) mem_log2) mem_log5
    have e : Real.log 2 + Real.log 2 + Real.log 2 + Real.log 5 = Real.log 40 := by
      rw [show (40 : ℝ) = 2 * 2 * 2 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num),
        Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)]
    rwa [e] at h
  · have h := mem_sub (mem_add (mem_mul (mem_ofFrac 16 9) mem_log2) (mem_mul (mem_ofFrac 1 3) mem_log3))
      (mem_mul (mem_ofFrac 5 12) (mem_mul mem_log2 mem_log2))
    refine mem_congr ?_ h
    simp only [c6bar]
    push_cast
    ring
  · have h := mem_sqrt (mem_ofInt 2)
    simpa [cst] using h

/-! ## Interval versions of the formulas -/

/-- `y/(y - 1)`. -/
def yyI (y : Iv) : Iv := y.div (y.sub (ofInt 1))

/-- `5/(6 √q)`. -/
def aI (q : Iv) : Iv := (ofInt 5).div ((ofInt 6).mul q.sqrt)

/-- `A`. -/
def AI (q y : Iv) : Iv := (yyI y).mul (aI q)

/-- `K`, with its bracket negated: `1 + (Ly + 3/y)²/6 + c6 - (y/(y-1)) ((5/(6√q))(Ly² - 2Ly) - (6Ly + 4)/√(qy))`. -/
def KI (c : Cst) (q y Ly : Iv) : Iv :=
  let u := Ly.add ((ofInt 3).div y)
  let B := ((aI q).mul ((Ly.mul Ly).sub ((ofInt 2).mul Ly))).sub
    ((((ofInt 6).mul Ly).add (ofInt 4)).div ((q.mul y).sqrt))
  (((ofInt 1).add ((u.mul u).div (ofInt 6))).add c.c6).sub ((yyI y).mul B)

/-- `e_S(y)`. -/
def eSI (y Ly : Iv) : Iv :=
  (((ofInt 40).mul Ly).div (y.sub (ofInt 40))).add (((ofInt 2).mul Ly).div y)

/-- `Cbar(y)`, with `log alpha_max = log 40 - log(1 - 40/y)`. -/
def CbarI (c : Cst) (y : Iv) : Iv :=
  let la := c.log40.add (((ofInt 40).div y).log1m 12)
  (((la.mul la).sub la).add (ofInt 11)).div (ofInt 6)

/-- `K0(y)`. -/
def K0I (c : Cst) (y : Iv) : Iv := ((ofFrac 3 2).sub c.log2).add (CbarI c y)

/-- `E(L)`. -/
def EI (c : Cst) (lam q y Ly L : Iv) : Iv :=
  let eL2 := (L.div (ofInt 2)).neg.exp
  (((((((ofInt 2).div q.sqrt).mul L).mul eL2).add
      (((ofInt 8).mul ((lam.sub c.log4).add (ofInt 1))).mul lam.neg.exp)).add
      ((c.sqrt2.mul (lam.div (ofInt 4)).exp).mul eL2)).add
      (((ofInt 4).mul L).mul L.neg.exp)).add (eSI y Ly)

/-- `G(L)`. -/
def GI (c : Cst) (lam q y Ly L : Iv) : Iv :=
  let t := lam.sub c.log4
  ((((ofFrac 19 40).mul L).sub (lam.div (ofInt 4))).sub (K0I c y)).sub
      ((aI q).mul (((L.mul L).sub (t.mul t)).add ((ofInt 2).mul t))) |>.sub (EI c lam q y Ly L)

/-! ## Soundness of each formula -/

section Sound

variable {c : Cst} {lam Q Y Ly L : ℝ} {lamI q y LyI LI : Iv}

theorem mem_yyI (hy : Mem Y y) : Mem (Y / (Y - 1)) (yyI y) := by
  have h := mem_div hy (mem_sub hy (mem_ofInt 1))
  simpa [yyI] using h

theorem mem_aI (hq : Mem Q q) : Mem (5 / (6 * Real.sqrt Q)) (aI q) := by
  have h := mem_div (mem_ofInt 5) (mem_mul (mem_ofInt 6) (mem_sqrt hq))
  simpa [aI] using h

theorem mem_AI (hq : Mem Q q) (hy : Mem Y y) : Mem (Ax Q Y) (AI q y) := by
  have h := mem_mul (mem_yyI hy) (mem_aI hq)
  simpa [Ax, AI] using h

theorem mem_KI (hc : CstOK c) (hq : Mem Q q) (hy : Mem Y y) (hLy : Mem Ly LyI) : Mem (Kx Q Y Ly) (KI c q y LyI) := by
  have hu := mem_add hLy (mem_div (mem_ofInt 3) hy)
  have hB := mem_sub (mem_mul (mem_aI hq) (mem_sub (mem_mul hLy hLy) (mem_mul (mem_ofInt 2) hLy)))
    (mem_div (mem_add (mem_mul (mem_ofInt 6) hLy) (mem_ofInt 4)) (mem_sqrt (mem_mul hq hy)))
  have h := mem_sub (mem_add (mem_add (mem_ofInt 1) (mem_div (mem_mul hu hu) (mem_ofInt 6))) hc.2.2.2.1)
    (mem_mul (mem_yyI hy) hB)
  refine mem_congr ?_ h
  simp only [Kx]
  push_cast
  ring

theorem mem_eSI (hy : Mem Y y) (hLy : Mem Ly LyI) : Mem (eSx Y Ly) (eSI y LyI) := by
  have h := mem_add (mem_div (mem_mul (mem_ofInt 40) hLy) (mem_sub hy (mem_ofInt 40)))
    (mem_div (mem_mul (mem_ofInt 2) hLy) hy)
  refine mem_congr ?_ h
  simp only [eSx]
  push_cast
  ring

theorem mem_CbarI (hc : CstOK c) (hy : Mem Y y) : Mem (Cbarx Y) (CbarI c y) := by
  apply mem_of_ok
  intro hok
  have hd := mem_div (mem_ofInt 40) hy
  have hl := mem_log1m 12 hd
  have hla := mem_add hc.2.2.1 hl
  have h := mem_div (mem_add (mem_sub (mem_mul hla hla) hla) (mem_ofInt 11)) (mem_ofInt 6)
  -- the flag gives `40/y < 1`
  have hflag : (((ofInt 40).div y).log1m 12).ok = true := by
    simp only [CbarI] at hok
    exact (ok_add (ok_mul (ok_sub (ok_add (ok_div hok).1).1).1).1).2
  obtain ⟨hdok, hdhi⟩ := ok_log1m hflag
  have hlt : ((40 : ℤ) : ℝ) / Y < 1 := by
    have h2 := (hd hdok).2
    have : ((((ofInt 40).div y).hi : ℤ) : ℝ) / Sc < 1 := by
      rw [div_lt_one Sc_posR]
      exact_mod_cast hdhi
    linarith
  have hY : 0 < 1 - 40 / Y := by push_cast at hlt; linarith
  have e : Real.log (40 / (1 - 40 / Y)) = Real.log 40 + -Real.log (1 - ((40 : ℤ) : ℝ) / Y) := by
    rw [Real.log_div (by norm_num) hY.ne']
    push_cast
    ring
  refine mem_congr ?_ h
  simp only [Cbarx, e]
  push_cast
  ring

theorem mem_K0I (hc : CstOK c) (hy : Mem Y y) : Mem (K0x Y) (K0I c y) := by
  have h := mem_add (mem_sub (mem_ofFrac 3 2) hc.1) (mem_CbarI hc hy)
  refine mem_congr ?_ h
  simp only [K0x]
  push_cast
  ring

theorem mem_EI (hc : CstOK c) (hlam : Mem lam lamI) (hq : Mem Q q) (hy : Mem Y y) (hLy : Mem Ly LyI) (hL : Mem L LI) :
    Mem (Ex lam Q Y Ly L) (EI c lamI q y LyI LI) := by
  have he2 := mem_exp (mem_neg (mem_div hL (mem_ofInt 2)))
  have h := mem_add (mem_add (mem_add (mem_add
    (mem_mul (mem_mul (mem_div (mem_ofInt 2) (mem_sqrt hq)) hL) he2)
    (mem_mul (mem_mul (mem_ofInt 8) (mem_add (mem_sub hlam hc.2.1) (mem_ofInt 1))) (mem_exp (mem_neg hlam))))
    (mem_mul (mem_mul hc.2.2.2.2 (mem_exp (mem_div hlam (mem_ofInt 4)))) he2))
    (mem_mul (mem_mul (mem_ofInt 4) hL) (mem_exp (mem_neg hL)))) (mem_eSI hy hLy)
  refine mem_congr ?_ h
  simp only [Ex, neg_div]
  push_cast
  ring

theorem mem_GI (hc : CstOK c) (hlam : Mem lam lamI) (hq : Mem Q q) (hy : Mem Y y) (hLy : Mem Ly LyI) (hL : Mem L LI) :
    Mem (Gx lam Q Y Ly L) (GI c lamI q y LyI LI) := by
  have ht := mem_sub hlam hc.2.1
  have h := mem_sub (mem_sub (mem_sub (mem_sub (mem_mul (mem_ofFrac 19 40) hL) (mem_div hlam (mem_ofInt 4)))
    (mem_K0I hc hy)) (mem_mul (mem_aI hq) (mem_add (mem_sub (mem_mul hL hL) (mem_mul ht ht))
      (mem_mul (mem_ofInt 2) ht)))) (mem_EI hc hlam hq hy hLy hL)
  refine mem_congr ?_ h
  simp only [Gx]
  push_cast
  ring

end Sound

/-! ## The cell check -/

/-- Evaluate (C1), (C2), (C3) on the interval `lamI` of `lam`; `true` certifies all three on it. -/
def cellOK (c : Cst) (lamI : Iv) : Bool :=
  let q := lamI.exp
  let Ly := lamI.add (ofInt 7)
  let y := Ly.exp
  let K := KI c q y Ly
  let D := (ofInt 1).sub (((ofInt 4).mul (AI q y)).mul K)
  let L := (((ofInt 2).mul K).div ((ofInt 1).add D.sqrt)).add (ofFrac 101 100)
  let g1 := GI c lamI q y Ly Ly
  let g3 := GI c lamI q y Ly L
  g1.ok && decide (0 < g1.lo) && D.ok && decide (2 * Sc ≤ 100 * D.lo) && g3.ok && decide (0 < g3.lo)

theorem cellOK_sound {lam : ℝ} {lamI : Iv} (hl : Mem lam lamI) (h : cellOK cst lamI = true) :
    Margins lam := by
  have hc := cst_ok
  simp only [cellOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hg1, hg1p⟩, hD⟩, hDp⟩, hg3⟩, hg3p⟩ := h
  have hq := mem_exp hl
  have hLy : Mem (lam + 7) (lamI.add (ofInt 7)) := by
    have h7 := mem_add hl (mem_ofInt 7)
    push_cast at h7
    exact h7
  have hy := mem_exp hLy
  have hK := mem_KI hc hq hy hLy
  have hD0 := mem_sub (mem_ofInt 1) (mem_mul (mem_mul (mem_ofInt 4) (mem_AI hq hy)) hK)
  have hL0 := mem_add (mem_div (mem_mul (mem_ofInt 2) hK) (mem_add (mem_ofInt 1) (mem_sqrt hD0)))
    (mem_ofFrac 101 100)
  have hL := mem_congr (x := Lmaxx (Real.exp lam) (Real.exp (lam + 7)) (lam + 7))
    (by simp only [Lmaxx, Dx]; push_cast; ring) hL0
  have h1 := mem_GI hc hl hq hy hLy hLy
  have h3 := mem_GI hc hl hq hy hLy hL
  refine ⟨h1.pos hg1 hg1p, ?_, h3.pos hg3 hg3p⟩
  have := hD0.le_of_le hD (n := 2) (d := 100) (by norm_num) hDp
  simp only [Dx]
  push_cast at this ⊢
  linarith

/-! ## Cells of `lam` with dyadic ends -/

/-- `2^112 = Sc / 2^16`. -/
def U16 : ℤ := 5192296858534827628530496329220096

theorem Sc_eq_U16 : Sc = U16 * 65536 := by norm_num [Sc, U16]

/-- The interval `[ka/2^16, kb/2^16]`. -/
def lamCell (ka kb : ℤ) : Iv := ⟨ka * U16, kb * U16, true⟩

theorem mem_lamCell {ka kb : ℤ} {lam : ℝ} (h1 : (ka : ℝ) / 65536 ≤ lam) (h2 : lam ≤ (kb : ℝ) / 65536) :
    Mem lam (lamCell ka kb) := by
  intro _
  have hU : (0 : ℝ) < U16 := by norm_num [U16]
  have hU0 : (U16 : ℝ) ≠ 0 := hU.ne'
  have e : (Sc : ℝ) = U16 * 65536 := by exact_mod_cast Sc_eq_U16
  simp only [lamCell, Int.cast_mul, e]
  constructor
  · calc (ka : ℝ) * U16 / (U16 * 65536) = (ka : ℝ) / 65536 := by field_simp
      _ ≤ lam := h1
  · calc lam ≤ (kb : ℝ) / 65536 := h2
      _ = (kb : ℝ) * U16 / (U16 * 65536) := by field_simp

end HIST1.H8
