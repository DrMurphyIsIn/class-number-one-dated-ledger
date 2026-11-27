import HIST1.H8.Eval
import HIST1.H4

/-!
# HIST1.H8.Tail: the margins for `lam ≥ lambda1 = 14` (proof v3.2, 8.2 and (Q0-a))

Proof 8.2 bounds the three margins below by explicit functions `m1`, `m2`, `m3` of `lam` and shows them increasing for
`lam ≥ 4` (with `Ly ≥ 7.2`, `m2 > 0`); S3 certifies `m1(14) > 0`, `m2(14) ≥ 0.02`, `m3(14) > 0`. Here the same three
functions are defined (`m1x`, `m2x`, `m3x`, with `Kup`, `Klow`, `Lmaxbar` of 8.2), S3 is replayed in the kernel at
`lam = 14` (`tailOK`), and the monotonicity is proved in the following form (route deviation, logged): for `lam ≥ 14`
every term of 8.2 that the proof shows decreasing is bounded by its value at `14`, through one inequality
`v^k e^(-(v - s)/c) ≤ u^k e^(-(u - s)/c)` for `k c ≤ u ≤ v` (from `1 + x ≤ e^x`), and the increasing linear parts are
compared directly. This gives, for `lam ≥ 14`: (C1) `G(Ly) ≥ m1(lam) ≥ m1(14) + (9/40)(lam - 14)`; (C2)
`1 - 4AK ≥ m2(lam) ≥ m2(14)`; (C3) `G(Lmax) ≥ m3(14)`, where for (C3) `√m2(lam)` is replaced by the smaller `√m2(14)`
inside `Lmaxbar` (which only enlarges `Lmaxbar` for `lam ≥ 14`, and agrees with 8.2's `m3` at `14`).
-/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace HIST1.H8

open Real

/-! ## Two elementary inequalities -/

theorem sqrt_exp (x : ℝ) : Real.sqrt (Real.exp x) = Real.exp (x / 2) := by
  rw [show Real.exp x = Real.exp (x / 2) ^ 2 by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring]
  exact Real.sqrt_sq (Real.exp_pos _).le

/-- `v^k e^(-(v - s)/c) ≤ u^k e^(-(u - s)/c)` for `0 < u ≤ v`, `k c ≤ u` (`x ↦ x^k e^(-x/c)` decreases for
`x ≥ k c`; from `v/u ≤ e^((v - u)/u)`). -/
theorem pow_mul_exp_le {k : ℕ} {c s u v : ℝ} (hc : 0 < c) (hu0 : 0 < u) (hku : (k : ℝ) * c ≤ u)
    (huv : u ≤ v) : v ^ k * Real.exp (-(v - s) / c) ≤ u ^ k * Real.exp (-(u - s) / c) := by
  have hv0 : 0 < v := lt_of_lt_of_le hu0 huv
  have hu0' : u ≠ 0 := hu0.ne'
  have h1 : v / u ≤ Real.exp ((v - u) / u) := by
    have := Real.add_one_le_exp ((v - u) / u)
    have e : (v - u) / u + 1 = v / u := by field_simp; ring
    linarith
  have h2 : (v / u) ^ k ≤ Real.exp ((k : ℝ) * ((v - u) / u)) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (div_nonneg hv0.le hu0.le) h1 k
  have h3 : (k : ℝ) * ((v - u) / u) ≤ (v - u) / c := by
    rw [mul_div_assoc', div_le_div_iff₀ hu0 hc]
    have : 0 ≤ v - u := by linarith
    nlinarith [mul_nonneg this (sub_nonneg.mpr hku)]
  have h4 : (v / u) ^ k ≤ Real.exp ((v - u) / c) := le_trans h2 (Real.exp_le_exp.mpr h3)
  have e1 : v ^ k = u ^ k * (v / u) ^ k := by rw [div_pow]; field_simp
  have e2 : Real.exp ((v - u) / c) * Real.exp (-(v - s) / c) = Real.exp (-(u - s) / c) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [e1, ← e2]
  have : 0 ≤ u ^ k := pow_nonneg hu0.le k
  calc u ^ k * (v / u) ^ k * Real.exp (-(v - s) / c)
      = u ^ k * ((v / u) ^ k * Real.exp (-(v - s) / c)) := by ring
    _ ≤ u ^ k * (Real.exp ((v - u) / c) * Real.exp (-(v - s) / c)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le) this

theorem lin_exp_le {c s u v : ℝ} (hc : 0 < c) (hu : c ≤ u) (huv : u ≤ v) :
    v * Real.exp (-(v - s) / c) ≤ u * Real.exp (-(u - s) / c) := by
  have := pow_mul_exp_le (k := 1) (s := s) hc (lt_of_lt_of_le hc hu) (by simpa using hu) huv
  simpa using this

/-! ## The functions of 8.2 -/

noncomputable section

/-- `Kup = 1 + (Ly + 3/y)²/6 + c6bar + (y/(y-1)) (6 Ly + 4)/√(qy)` (8.2; `K` without its negative term). -/
def Kupx (Q Y Ly : ℝ) : ℝ := 1 + (Ly + 3 / Y) ^ 2 / 6 + c6bar + Y / (Y - 1) * ((6 * Ly + 4) / Real.sqrt (Q * Y))

/-- `Klow = 1 + Ly² (1/6 - A)` (4.3, 8.2). -/
def Klowx (Q Y Ly : ℝ) : ℝ := 1 + Ly ^ 2 * (1 / 6 - Ax Q Y)

/-- `m1 = (19/40) Ly - lam/4 - K0(y) - (5/(6√q)) (Ly² + 2 (lam - log 4)) - Ebar` (8.2, with `K0 = 3/2 - log 2 + Cbar`). -/
def m1x (lam Q Y Ly : ℝ) : ℝ :=
  19 / 40 * Ly - lam / 4 - K0x Y - 5 / (6 * Real.sqrt Q) * (Ly ^ 2 + 2 * (lam - Real.log 4)) - Ex lam Q Y Ly Ly

/-- `m2 = 1 - 4 A Kup` (8.2). -/
def m2x (Q Y Ly : ℝ) : ℝ := 1 - 4 * Ax Q Y * Kupx Q Y Ly

/-- `Lmaxbar = 2 Kup/(1 + √m2) + 1.01` (8.2). -/
def Lmaxbarx (Q Y Ly : ℝ) : ℝ := 2 * Kupx Q Y Ly / (1 + Real.sqrt (m2x Q Y Ly)) + 101 / 100

/-- `m3 = (19/40)(Klow + 1) - lam/4 - K0(y) - (5/(6√q)) (Lmaxbar² + 2 (lam - log 4)) - Ebar` (8.2). -/
def m3x (lam Q Y Ly : ℝ) : ℝ :=
  19 / 40 * (Klowx Q Y Ly + 1) - lam / 4 - K0x Y -
    5 / (6 * Real.sqrt Q) * (Lmaxbarx Q Y Ly ^ 2 + 2 * (lam - Real.log 4)) - Ex lam Q Y Ly Ly

end

/-! ## S3 at `lam = 14`, replayed -/

/-- `Kup`. -/
def KupI (c : Cst) (q y Ly : Iv) : Iv :=
  let u := Ly.add ((ofInt 3).div y)
  (((ofInt 1).add ((u.mul u).div (ofInt 6))).add c.c6).add
    ((yyI y).mul ((((ofInt 6).mul Ly).add (ofInt 4)).div ((q.mul y).sqrt)))

/-- The S3 check at `lam = 14`: `m1 > 0`, `m2 ≥ 0.02`, `m3 > 0`, and `A ≤ 1/12`. -/
def tailOK (c : Cst) : Bool :=
  let lamI := ofInt 14
  let q := lamI.exp
  let Ly := lamI.add (ofInt 7)
  let y := Ly.exp
  let A := AI q y
  let Kup := KupI c q y Ly
  let t := lamI.sub c.log4
  let E := EI c lamI q y Ly Ly
  let K0 := K0I c y
  let m1 := (((((ofFrac 19 40).mul Ly).sub (lamI.div (ofInt 4))).sub K0).sub
    ((aI q).mul ((Ly.mul Ly).add ((ofInt 2).mul t)))).sub E
  let m2 := (ofInt 1).sub (((ofInt 4).mul A).mul Kup)
  let Lb := (((ofInt 2).mul Kup).div ((ofInt 1).add m2.sqrt)).add (ofFrac 101 100)
  let Klow := (ofInt 1).add ((Ly.mul Ly).mul ((ofFrac 1 6).sub A))
  let m3 := (((((ofFrac 19 40).mul (Klow.add (ofInt 1))).sub (lamI.div (ofInt 4))).sub K0).sub
    ((aI q).mul ((Lb.mul Lb).add ((ofInt 2).mul t)))).sub E
  m1.ok && decide (0 < m1.lo) && m2.ok && decide (2 * Sc ≤ 100 * m2.lo) && m3.ok && decide (0 < m3.lo) &&
    A.ok && decide (12 * A.hi ≤ Sc)

set_option maxRecDepth 100000 in
/-- S3 (Q0-a) replayed: `tailOK cst` evaluates to `true` (integer interval arithmetic, `decide +kernel`). -/
theorem tailOK_cst : tailOK cst = true := by decide +kernel

theorem mem_KupI {c : Cst} (hc : CstOK c) {Q Y Ly : ℝ} {q y LyI : Iv} (hq : Mem Q q) (hy : Mem Y y)
    (hLy : Mem Ly LyI) : Mem (Kupx Q Y Ly) (KupI c q y LyI) := by
  have hu := mem_add hLy (mem_div (mem_ofInt 3) hy)
  have h := mem_add (mem_add (mem_add (mem_ofInt 1) (mem_div (mem_mul hu hu) (mem_ofInt 6))) hc.2.2.2.1)
    (mem_mul (mem_yyI hy) (mem_div (mem_add (mem_mul (mem_ofInt 6) hLy) (mem_ofInt 4)) (mem_sqrt (mem_mul hq hy))))
  refine mem_congr ?_ h
  simp only [Kupx]
  push_cast
  ring

/-- The four numerical facts at `lam = 14` (S3 and `A(14) ≤ 1/12`). -/
theorem tail_facts :
    0 < m1x 14 (Real.exp 14) (Real.exp (14 + 7)) (14 + 7) ∧
      2 / 100 ≤ m2x (Real.exp 14) (Real.exp (14 + 7)) (14 + 7) ∧
      0 < m3x 14 (Real.exp 14) (Real.exp (14 + 7)) (14 + 7) ∧
      Ax (Real.exp 14) (Real.exp (14 + 7)) ≤ 1 / 12 := by
  have hc := cst_ok
  have h := tailOK_cst
  simp only [tailOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hm1, hm1p⟩, hm2⟩, hm2p⟩, hm3⟩, hm3p⟩, hA⟩, hAp⟩ := h
  have hl : Mem (14 : ℝ) (ofInt 14) := mem_congr (by norm_num) (mem_ofInt 14)
  have hq := mem_exp hl
  have hLy : Mem ((14 : ℝ) + 7) ((ofInt 14).add (ofInt 7)) :=
    mem_congr (by norm_num) (mem_add hl (mem_ofInt 7))
  have hy := mem_exp hLy
  have hA' := mem_AI hq hy
  have hKup := mem_KupI hc hq hy hLy
  have hE := mem_EI hc hl hq hy hLy hLy
  have hK0 := mem_K0I hc hy
  have ht := mem_sub hl hc.2.1
  have hm1' := mem_sub (mem_sub (mem_sub (mem_sub (mem_mul (mem_ofFrac 19 40) hLy) (mem_div hl (mem_ofInt 4)))
    hK0) (mem_mul (mem_aI hq) (mem_add (mem_mul hLy hLy) (mem_mul (mem_ofInt 2) ht)))) hE
  have hm2' := mem_sub (mem_ofInt 1) (mem_mul (mem_mul (mem_ofInt 4) hA') hKup)
  have hLb := mem_add (mem_div (mem_mul (mem_ofInt 2) hKup) (mem_add (mem_ofInt 1) (mem_sqrt hm2')))
    (mem_ofFrac 101 100)
  have hKlow := mem_add (mem_ofInt 1) (mem_mul (mem_mul hLy hLy) (mem_sub (mem_ofFrac 1 6) hA'))
  have hm3' := mem_sub (mem_sub (mem_sub (mem_sub (mem_mul (mem_ofFrac 19 40) (mem_add hKlow (mem_ofInt 1)))
    (mem_div hl (mem_ofInt 4))) hK0) (mem_mul (mem_aI hq) (mem_add (mem_mul hLb hLb)
      (mem_mul (mem_ofInt 2) ht)))) hE
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := hm1'.pos hm1 hm1p
    refine lt_of_lt_of_eq this ?_
    simp only [m1x]
    push_cast
    ring
  · have := hm2'.le_of_le hm2 (n := 2) (d := 100) (by norm_num) hm2p
    simp only [m2x]
    push_cast at this ⊢
    linarith
  · have := hm3'.pos hm3 hm3p
    refine lt_of_lt_of_eq this ?_
    simp only [m3x, Lmaxbarx, Klowx, m2x]
    push_cast
    ring
  · have := hA'.le_hi hA (n := 1) (d := 12) (by norm_num) (by linarith)
    push_cast at this
    exact this

/-! ## Terms at `lam` against `lam = 14` -/

section Mono

variable {x : ℝ}

theorem a_eq (x : ℝ) : 5 / (6 * Real.sqrt (Real.exp x)) = 5 / 6 * Real.exp (-x / 2) := by
  rw [sqrt_exp, show -x / 2 = -(x / 2) by ring, Real.exp_neg]
  field_simp

theorem a_eq' (x : ℝ) :
    5 / (6 * Real.sqrt (Real.exp x)) = 5 / 6 * (Real.exp (-x / 4) * Real.exp (-x / 4)) := by
  rw [a_eq, ← Real.exp_add]
  congr 2
  ring

theorem sqrtQY (x : ℝ) : Real.sqrt (Real.exp x * Real.exp (x + 7)) = Real.exp (x + 7 / 2) := by
  rw [← Real.exp_add, sqrt_exp]
  congr 1
  ring

theorem log_four_le : Real.log 4 ≤ 3 := by
  have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)
  linarith

theorem exp21_ge : (512 : ℝ) ≤ Real.exp (14 + 7) := by
  have h7 : (8 : ℝ) ≤ Real.exp 7 := by have := Real.add_one_le_exp 7; linarith
  have e : Real.exp (14 + 7) = Real.exp 7 ^ 3 := by rw [← Real.exp_nat_mul]; congr 1; norm_num
  rw [e]
  calc (512 : ℝ) = 8 ^ 3 := by norm_num
    _ ≤ Real.exp 7 ^ 3 := by gcongr

theorem yexp_ge (h : 14 ≤ x) : Real.exp (14 + 7) ≤ Real.exp (x + 7) := Real.exp_le_exp.mpr (by linarith)

/-- `5/(6√q) (Ly)²` decreases. -/
theorem P1_le (h : 14 ≤ x) :
    5 / (6 * Real.sqrt (Real.exp x)) * (x + 7) ^ 2 ≤ 5 / (6 * Real.sqrt (Real.exp 14)) * (14 + 7) ^ 2 := by
  have key := pow_mul_exp_le (k := 2) (s := 7) (c := 2) (u := 14 + 7) (v := x + 7) (by norm_num) (by norm_num)
    (by norm_num) (by linarith)
  rw [a_eq, a_eq]
  have e1 : -(x + 7 - 7) / 2 = -x / 2 := by ring
  have e2 : -((14 : ℝ) + 7 - 7) / 2 = -14 / 2 := by ring
  rw [e1, e2] at key
  nlinarith [key]

/-- `5/(6√q) (lam - log 4)` decreases. -/
theorem P2_le (h : 14 ≤ x) :
    5 / (6 * Real.sqrt (Real.exp x)) * (x - Real.log 4) ≤
      5 / (6 * Real.sqrt (Real.exp 14)) * (14 - Real.log 4) := by
  have hl := log_four_le
  have key := lin_exp_le (s := -Real.log 4) (c := 2) (u := 14 - Real.log 4) (v := x - Real.log 4)
    (by norm_num) (by linarith) (by linarith)
  rw [a_eq, a_eq]
  have e1 : -(x - Real.log 4 - -Real.log 4) / 2 = -x / 2 := by ring
  have e2 : -(14 - Real.log 4 - -Real.log 4) / 2 = -14 / 2 := by ring
  rw [e1, e2] at key
  nlinarith [key]

theorem E1_le (h : 14 ≤ x) :
    2 / Real.sqrt (Real.exp x) * (x + 7) * Real.exp (-(x + 7) / 2) ≤
      2 / Real.sqrt (Real.exp 14) * (14 + 7) * Real.exp (-(14 + 7) / 2) := by
  have key := lin_exp_le (s := 7 / 2) (c := 1) (u := 14 + 7) (v := x + 7) (by norm_num) (by norm_num)
    (by linarith)
  have e : ∀ z : ℝ, 2 / Real.sqrt (Real.exp z) * (z + 7) * Real.exp (-(z + 7) / 2) =
      2 * ((z + 7) * Real.exp (-(z + 7 - 7 / 2) / 1)) := by
    intro z
    rw [sqrt_exp, show -(z + 7 - 7 / 2) / 1 = -(z / 2) + -(z + 7) / 2 by ring, Real.exp_add, Real.exp_neg]
    field_simp
  rw [e x, e 14]
  linarith

theorem E2_le (h : 14 ≤ x) :
    8 * (x - Real.log 4 + 1) * Real.exp (-x) ≤ 8 * (14 - Real.log 4 + 1) * Real.exp (-14) := by
  have hl := log_four_le
  have key := lin_exp_le (s := 1 - Real.log 4) (c := 1) (u := 14 - Real.log 4 + 1) (v := x - Real.log 4 + 1)
    (by norm_num) (by linarith) (by linarith)
  have e1 : -(x - Real.log 4 + 1 - (1 - Real.log 4)) / 1 = -x := by ring
  have e2 : -(14 - Real.log 4 + 1 - (1 - Real.log 4)) / 1 = -14 := by ring
  rw [e1, e2] at key
  linarith

theorem E3_le (h : 14 ≤ x) :
    Real.sqrt 2 * Real.exp (x / 4) * Real.exp (-(x + 7) / 2) ≤
      Real.sqrt 2 * Real.exp (14 / 4) * Real.exp (-(14 + 7) / 2) := by
  rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (Real.sqrt_nonneg 2)

theorem E4_le (h : 14 ≤ x) :
    4 * (x + 7) * Real.exp (-(x + 7)) ≤ 4 * (14 + 7) * Real.exp (-(14 + 7)) := by
  have key := lin_exp_le (s := 0) (c := 1) (u := 14 + 7) (v := x + 7) (by norm_num) (by norm_num) (by linarith)
  simp only [sub_zero, div_one] at key
  linarith

/-- `Ly/y` decreases. -/
theorem r_le (h : 14 ≤ x) : (x + 7) / Real.exp (x + 7) ≤ (14 + 7) / Real.exp (14 + 7) := by
  have key := lin_exp_le (s := 0) (c := 1) (u := 14 + 7) (v := x + 7) (by norm_num) (by norm_num) (by linarith)
  simp only [sub_zero, div_one, Real.exp_neg] at key
  simpa [div_eq_mul_inv] using key

theorem eS_le (h : 14 ≤ x) :
    eSx (Real.exp (x + 7)) (x + 7) ≤ eSx (Real.exp (14 + 7)) (14 + 7) := by
  have hY := yexp_ge h
  have h21 := exp21_ge
  have hr := r_le h
  have hY0 : 0 < Real.exp (x + 7) := Real.exp_pos _
  have hY14 : 0 < Real.exp (14 + 7) := Real.exp_pos _
  have e : ∀ z : ℝ, 0 < Real.exp z - 40 →
      40 * z / (Real.exp z - 40) = 40 * (z / Real.exp z) / (1 - 40 / Real.exp z) := by
    intro z hz
    have : Real.exp z ≠ 0 := (Real.exp_pos z).ne'
    have : 1 - 40 / Real.exp z ≠ 0 := by
      have : 40 / Real.exp z < 1 := by rw [div_lt_one (Real.exp_pos z)]; linarith
      linarith
    field_simp
  unfold eSx
  have hd1 : 0 < 1 - 40 / Real.exp (14 + 7) := by
    rw [sub_pos, div_lt_one hY14]; linarith
  have hd2 : 1 - 40 / Real.exp (14 + 7) ≤ 1 - 40 / Real.exp (x + 7) := by
    have : 40 / Real.exp (x + 7) ≤ 40 / Real.exp (14 + 7) := by gcongr
    linarith
  rw [e (x + 7) (by linarith), e (14 + 7) (by linarith)]
  have hr0 : 0 ≤ (x + 7) / Real.exp (x + 7) := div_nonneg (by linarith) hY0.le
  have h1 : 40 * ((x + 7) / Real.exp (x + 7)) / (1 - 40 / Real.exp (x + 7)) ≤
      40 * ((14 + 7) / Real.exp (14 + 7)) / (1 - 40 / Real.exp (14 + 7)) := by
    gcongr
  have h2 : 2 * (x + 7) / Real.exp (x + 7) ≤ 2 * (14 + 7) / Real.exp (14 + 7) := by
    rw [mul_div_assoc, mul_div_assoc]; linarith
  linarith

/-- `Cbar(y)` decreases in `y`. -/
theorem Cbar_le (h : 14 ≤ x) : Cbarx (Real.exp (x + 7)) ≤ Cbarx (Real.exp (14 + 7)) := by
  have hY := yexp_ge h
  have h21 := exp21_ge
  have hY0 : 0 < Real.exp (x + 7) := Real.exp_pos _
  have hY14 : 0 < Real.exp (14 + 7) := Real.exp_pos _
  have hd1 : 0 < 1 - 40 / Real.exp (14 + 7) := by
    rw [sub_pos, div_lt_one hY14]; linarith
  have hd2 : 1 - 40 / Real.exp (14 + 7) ≤ 1 - 40 / Real.exp (x + 7) := by
    have : 40 / Real.exp (x + 7) ≤ 40 / Real.exp (14 + 7) := by gcongr
    linarith
  have hd3 : 1 - 40 / Real.exp (x + 7) ≤ 1 := by
    have : 0 ≤ 40 / Real.exp (x + 7) := by positivity
    linarith
  have hd4 : 0 < 1 - 40 / Real.exp (x + 7) := by linarith
  set a := Real.log (40 / (1 - 40 / Real.exp (x + 7))) with ha
  set b := Real.log (40 / (1 - 40 / Real.exp (14 + 7))) with hb
  have hab : a ≤ b := Real.log_le_log (by positivity) (by gcongr)
  have ha1 : 1 / 2 ≤ a := by
    have h40 : Real.log 40 ≤ a := Real.log_le_log (by norm_num) (by
      rw [le_div_iff₀ (by linarith)]; nlinarith)
    have := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 40 by norm_num)
    norm_num at this
    linarith
  unfold Cbarx
  rw [← ha, ← hb]
  have : a ^ 2 - a ≤ b ^ 2 - b := by nlinarith
  linarith

theorem K0_le (h : 14 ≤ x) : K0x (Real.exp (x + 7)) ≤ K0x (Real.exp (14 + 7)) := by
  unfold K0x
  exact add_le_add le_rfl (Cbar_le h)

theorem Ebar_le (h : 14 ≤ x) :
    Ex x (Real.exp x) (Real.exp (x + 7)) (x + 7) (x + 7) ≤
      Ex 14 (Real.exp 14) (Real.exp (14 + 7)) (14 + 7) (14 + 7) := by
  unfold Ex
  exact add_le_add (add_le_add (add_le_add (add_le_add (E1_le h) (E2_le h)) (E3_le h)) (E4_le h)) (eS_le h)

/-- `y/(y-1)` decreases. -/
theorem yy_le (h : 14 ≤ x) :
    Real.exp (x + 7) / (Real.exp (x + 7) - 1) ≤ Real.exp (14 + 7) / (Real.exp (14 + 7) - 1) := by
  have hY := yexp_ge h
  have h21 := exp21_ge
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

theorem yy_pos (h : 14 ≤ x) : 0 < Real.exp (x + 7) / (Real.exp (x + 7) - 1) := by
  have := Real.add_one_le_exp (x + 7)
  exact div_pos (Real.exp_pos _) (by linarith)


/-- `e^(-lam/4) Kup(lam)` decreases (8.2: `e^(-lam/2) Kup` and `e^(-lam/2) Kup²` decrease). -/
theorem phi_le (h : 14 ≤ x) :
    Real.exp (-x / 4) * Kupx (Real.exp x) (Real.exp (x + 7)) (x + 7) ≤
      Real.exp (-14 / 4) * Kupx (Real.exp 14) (Real.exp (14 + 7)) (14 + 7) := by
  have hY := yexp_ge h
  have h21 := exp21_ge
  have hc6 := HIST1.H4.c6bar_pos
  have hY0 : 0 < Real.exp (x + 7) := Real.exp_pos _
  have he : Real.exp (-x / 4) ≤ Real.exp (-14 / 4) := Real.exp_le_exp.mpr (by linarith)
  -- the constant part
  have T0 : Real.exp (-x / 4) * (1 + c6bar) ≤ Real.exp (-14 / 4) * (1 + c6bar) := by gcongr
  -- the square
  set w : ℝ := 3 / Real.exp (14 + 7) with hw
  have hw0 : 0 ≤ w := by positivity
  have h3 : 3 / Real.exp (x + 7) ≤ w := by rw [hw]; gcongr
  have h3' : 0 ≤ 3 / Real.exp (x + 7) := by positivity
  have key1 := pow_mul_exp_le (k := 2) (s := 7 + w) (c := 4) (u := 14 + 7 + w) (v := x + 7 + w)
    (by norm_num) (by linarith) (by push_cast; linarith) (by linarith)
  rw [show -(x + 7 + w - (7 + w)) / 4 = -x / 4 by ring,
    show -((14 : ℝ) + 7 + w - (7 + w)) / 4 = -14 / 4 by ring] at key1
  have T1 : Real.exp (-x / 4) * (x + 7 + 3 / Real.exp (x + 7)) ^ 2 ≤
      Real.exp (-14 / 4) * (14 + 7 + w) ^ 2 := by
    have : (x + 7 + 3 / Real.exp (x + 7)) ^ 2 ≤ (x + 7 + w) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    calc _ ≤ Real.exp (-x / 4) * (x + 7 + w) ^ 2 := by gcongr
      _ ≤ _ := by linarith
  -- the last term
  have key2 := lin_exp_le (s := 146 / 5) (c := 24 / 5) (u := 6 * (14 + 7) + 4) (v := 6 * (x + 7) + 4)
    (by norm_num) (by norm_num) (by linarith)
  have e2 : ∀ z : ℝ, Real.exp (-z / 4) * ((6 * (z + 7) + 4) / Real.sqrt (Real.exp z * Real.exp (z + 7))) =
      (6 * (z + 7) + 4) * Real.exp (-(6 * (z + 7) + 4 - 146 / 5) / (24 / 5)) := by
    intro z
    rw [sqrtQY, show -(6 * (z + 7) + 4 - 146 / 5) / (24 / 5) = -z / 4 + -(z + 7 / 2) by ring,
      Real.exp_add (-z / 4) (-(z + 7 / 2)), Real.exp_neg (z + 7 / 2)]
    field_simp
  have hB0 : 0 ≤ (6 * (x + 7) + 4) / Real.sqrt (Real.exp x * Real.exp (x + 7)) := by
    apply div_nonneg (by linarith) (Real.sqrt_nonneg _)
  have T2 : Real.exp (x + 7) / (Real.exp (x + 7) - 1) *
        (Real.exp (-x / 4) * ((6 * (x + 7) + 4) / Real.sqrt (Real.exp x * Real.exp (x + 7)))) ≤
      Real.exp (14 + 7) / (Real.exp (14 + 7) - 1) *
        (Real.exp (-14 / 4) * ((6 * (14 + 7) + 4) / Real.sqrt (Real.exp 14 * Real.exp (14 + 7)))) := by
    rw [e2 x, e2 14]
    apply mul_le_mul (yy_le h) key2 (by have := Real.exp_pos (-(6 * (x + 7) + 4 - 146 / 5) / (24 / 5)); positivity)
      (yy_pos (le_refl 14)).le
  have eK : ∀ z : ℝ, Real.exp (-z / 4) * Kupx (Real.exp z) (Real.exp (z + 7)) (z + 7) =
      Real.exp (-z / 4) * (1 + c6bar) + Real.exp (-z / 4) * (z + 7 + 3 / Real.exp (z + 7)) ^ 2 / 6 +
        Real.exp (z + 7) / (Real.exp (z + 7) - 1) *
          (Real.exp (-z / 4) * ((6 * (z + 7) + 4) / Real.sqrt (Real.exp z * Real.exp (z + 7)))) := by
    intro z
    unfold Kupx
    ring
  rw [eK x, eK 14]
  rw [hw] at T1
  linarith

theorem Kup_nonneg (h : 14 ≤ x) : 0 ≤ Kupx (Real.exp x) (Real.exp (x + 7)) (x + 7) := by
  have hc6 := HIST1.H4.c6bar_pos
  have hyy := yy_pos h
  unfold Kupx
  have : 0 ≤ (6 * (x + 7) + 4) / Real.sqrt (Real.exp x * Real.exp (x + 7)) :=
    div_nonneg (by linarith) (Real.sqrt_nonneg _)
  have : 0 ≤ Real.exp (x + 7) / (Real.exp (x + 7) - 1) * ((6 * (x + 7) + 4) /
      Real.sqrt (Real.exp x * Real.exp (x + 7))) := mul_nonneg hyy.le this
  positivity

theorem A_eq (z : ℝ) : Ax (Real.exp z) (Real.exp (z + 7)) =
    Real.exp (z + 7) / (Real.exp (z + 7) - 1) * (5 / 6 * (Real.exp (-z / 4) * Real.exp (-z / 4))) := by
  unfold Ax
  rw [a_eq']

theorem A_nonneg (h : 14 ≤ x) : 0 ≤ Ax (Real.exp x) (Real.exp (x + 7)) := by
  rw [A_eq]
  have := yy_pos h
  positivity

theorem A_le (h : 14 ≤ x) : Ax (Real.exp x) (Real.exp (x + 7)) ≤ Ax (Real.exp 14) (Real.exp (14 + 7)) := by
  rw [A_eq, A_eq]
  have he : Real.exp (-x / 4) ≤ Real.exp (-14 / 4) := Real.exp_le_exp.mpr (by linarith)
  have := yy_pos (le_refl (14 : ℝ))
  apply mul_le_mul (yy_le h) _ (by positivity) this.le
  gcongr

theorem AKup_le (h : 14 ≤ x) :
    Ax (Real.exp x) (Real.exp (x + 7)) * Kupx (Real.exp x) (Real.exp (x + 7)) (x + 7) ≤
      Ax (Real.exp 14) (Real.exp (14 + 7)) * Kupx (Real.exp 14) (Real.exp (14 + 7)) (14 + 7) := by
  have e : ∀ z : ℝ, Ax (Real.exp z) (Real.exp (z + 7)) * Kupx (Real.exp z) (Real.exp (z + 7)) (z + 7) =
      5 / 6 * (Real.exp (z + 7) / (Real.exp (z + 7) - 1)) * Real.exp (-z / 4) *
        (Real.exp (-z / 4) * Kupx (Real.exp z) (Real.exp (z + 7)) (z + 7)) := by
    intro z; rw [A_eq]; ring
  rw [e x, e 14]
  have hyy := yy_pos h
  have hyy14 := yy_pos (le_refl (14 : ℝ))
  have he : Real.exp (-x / 4) ≤ Real.exp (-14 / 4) := Real.exp_le_exp.mpr (by linarith)
  have hphi0 : 0 ≤ Real.exp (-x / 4) * Kupx (Real.exp x) (Real.exp (x + 7)) (x + 7) :=
    mul_nonneg (Real.exp_pos _).le (Kup_nonneg h)
  apply mul_le_mul _ (phi_le h) hphi0 (by positivity)
  apply mul_le_mul _ he (Real.exp_pos _).le (by positivity)
  have := yy_le h
  linarith

theorem Kx_le_Kup (h : 14 ≤ x) :
    Kx (Real.exp x) (Real.exp (x + 7)) (x + 7) ≤ Kupx (Real.exp x) (Real.exp (x + 7)) (x + 7) := by
  have hyy := yy_pos h
  have ha : 0 ≤ 5 / (6 * Real.sqrt (Real.exp x)) := by positivity
  have hL : 0 ≤ (x + 7) ^ 2 - 2 * (x + 7) := by nlinarith
  have e : Kupx (Real.exp x) (Real.exp (x + 7)) (x + 7) - Kx (Real.exp x) (Real.exp (x + 7)) (x + 7) =
      Real.exp (x + 7) / (Real.exp (x + 7) - 1) * (5 / (6 * Real.sqrt (Real.exp x)) *
        ((x + 7) ^ 2 - 2 * (x + 7))) := by
    unfold Kupx Kx; ring
  have : 0 ≤ Real.exp (x + 7) / (Real.exp (x + 7) - 1) * (5 / (6 * Real.sqrt (Real.exp x)) *
      ((x + 7) ^ 2 - 2 * (x + 7))) := mul_nonneg hyy.le (mul_nonneg ha hL)
  linarith

theorem Klow_le_Kx (h : 14 ≤ x) :
    Klowx (Real.exp x) (Real.exp (x + 7)) (x + 7) ≤ Kx (Real.exp x) (Real.exp (x + 7)) (x + 7) := by
  have hyy := yy_pos h
  have hc6 := HIST1.H4.c6bar_pos
  have hA := A_nonneg h
  have h3 : 0 ≤ 3 / Real.exp (x + 7) := by positivity
  have hB : 0 ≤ (6 * (x + 7) + 4) / Real.sqrt (Real.exp x * Real.exp (x + 7)) :=
    div_nonneg (by linarith) (Real.sqrt_nonneg _)
  have e : Kx (Real.exp x) (Real.exp (x + 7)) (x + 7) - Klowx (Real.exp x) (Real.exp (x + 7)) (x + 7) =
      ((x + 7 + 3 / Real.exp (x + 7)) ^ 2 - (x + 7) ^ 2) / 6 + c6bar +
        2 * Ax (Real.exp x) (Real.exp (x + 7)) * (x + 7) +
        Real.exp (x + 7) / (Real.exp (x + 7) - 1) * ((6 * (x + 7) + 4) / Real.sqrt (Real.exp x * Real.exp (x + 7))) := by
    unfold Kx Klowx Ax; ring
  have h1 : 0 ≤ ((x + 7 + 3 / Real.exp (x + 7)) ^ 2 - (x + 7) ^ 2) / 6 := by
    apply div_nonneg _ (by norm_num); nlinarith
  have h2 : 0 ≤ 2 * Ax (Real.exp x) (Real.exp (x + 7)) * (x + 7) := by
    have : 0 ≤ x + 7 := by linarith
    positivity
  have h4 := mul_nonneg hyy.le hB
  linarith

/-- The L-dependent part of `E` decreases for `L ≥ Ly`. -/
theorem Ex_L_le (h : 14 ≤ x) {L : ℝ} (hL : x + 7 ≤ L) :
    Ex x (Real.exp x) (Real.exp (x + 7)) (x + 7) L ≤ Ex x (Real.exp x) (Real.exp (x + 7)) (x + 7) (x + 7) := by
  have k1 := lin_exp_le (s := 0) (c := 2) (u := x + 7) (v := L) (by norm_num) (by linarith) hL
  have k2 := lin_exp_le (s := 0) (c := 1) (u := x + 7) (v := L) (by norm_num) (by linarith) hL
  simp only [sub_zero, div_one] at k1 k2
  have k3 : Real.exp (-L / 2) ≤ Real.exp (-(x + 7) / 2) := Real.exp_le_exp.mpr (by linarith)
  have hq : 0 ≤ 2 / Real.sqrt (Real.exp x) := by positivity
  have hs : 0 ≤ Real.sqrt 2 * Real.exp (x / 4) := by positivity
  unfold Ex
  have t1 : 2 / Real.sqrt (Real.exp x) * L * Real.exp (-L / 2) ≤
      2 / Real.sqrt (Real.exp x) * (x + 7) * Real.exp (-(x + 7) / 2) := by
    rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_left k1 hq
  have t3 : Real.sqrt 2 * Real.exp (x / 4) * Real.exp (-L / 2) ≤
      Real.sqrt 2 * Real.exp (x / 4) * Real.exp (-(x + 7) / 2) := mul_le_mul_of_nonneg_left k3 hs
  have t4 : 4 * L * Real.exp (-L) ≤ 4 * (x + 7) * Real.exp (-(x + 7)) := by
    rw [mul_assoc, mul_assoc]; linarith
  linarith

/-! ## The margins for `lam ≥ 14` -/

/-- **(Q0-a) with 8.2**: (C1), (C2), (C3) hold at every real `lam ≥ 14`. -/
theorem margins_of_ge (h : 14 ≤ x) : Margins x := by
  obtain ⟨hm1, hm2, hm3, hA14⟩ := tail_facts
  have hl4 := log_four_le
  have hA := A_le h
  have hA0 := A_nonneg h
  have hKK := Kx_le_Kup h
  have hKl := Klow_le_Kx h
  have hAK := AKup_le h
  have ha0 : 0 ≤ 5 / (6 * Real.sqrt (Real.exp x)) := by positivity
  have hP1 := P1_le h
  have hP2 := P2_le h
  have hK0 := K0_le h
  have hE := Ebar_le h
  -- (C2)
  have hm2x : m2x (Real.exp 14) (Real.exp (14 + 7)) (14 + 7) ≤ m2x (Real.exp x) (Real.exp (x + 7)) (x + 7) := by
    unfold m2x; linarith
  have hD : m2x (Real.exp x) (Real.exp (x + 7)) (x + 7) ≤ Dx (Real.exp x) (Real.exp (x + 7)) (x + 7) := by
    unfold m2x Dx
    linarith [mul_le_mul_of_nonneg_left hKK hA0]
  have hC2 : 2 / 100 ≤ Dx (Real.exp x) (Real.exp (x + 7)) (x + 7) := le_trans hm2 (le_trans hm2x hD)
  -- (C1)
  have hC1 : 0 < Gx x (Real.exp x) (Real.exp (x + 7)) (x + 7) (x + 7) := by
    have e1 : Gx x (Real.exp x) (Real.exp (x + 7)) (x + 7) (x + 7) = m1x x (Real.exp x) (Real.exp (x + 7)) (x + 7) + 5 / (6 * Real.sqrt (Real.exp x)) * (x - Real.log 4) ^ 2 := by
      unfold Gx m1x; ring
    have e2 : ∀ z : ℝ, m1x z (Real.exp z) (Real.exp (z + 7)) (z + 7) =
        19 / 40 * (z + 7) - z / 4 - K0x (Real.exp (z + 7)) -
          5 / (6 * Real.sqrt (Real.exp z)) * (z + 7) ^ 2 -
          2 * (5 / (6 * Real.sqrt (Real.exp z)) * (z - Real.log 4)) -
          Ex z (Real.exp z) (Real.exp (z + 7)) (z + 7) (z + 7) := by
      intro z; unfold m1x; ring
    have h1 : 0 ≤ 5 / (6 * Real.sqrt (Real.exp x)) * (x - Real.log 4) ^ 2 := by positivity
    have hlin : 19 / 40 * ((14 : ℝ) + 7) - 14 / 4 ≤ 19 / 40 * (x + 7) - x / 4 := by linarith only [h]
    -- `m1(14) ≤ m1(x)`, term by term (8.2: each subtracted term decreases, the linear part increases)
    have key : m1x 14 (Real.exp 14) (Real.exp (14 + 7)) (14 + 7) ≤ m1x x (Real.exp x) (Real.exp (x + 7)) (x + 7) := by
      rw [e2 x, e2 14]
      exact sub_le_sub (sub_le_sub (sub_le_sub (sub_le_sub hlin hK0) hP1)
        (mul_le_mul_of_nonneg_left hP2 (by norm_num))) hE
    rw [e1]
    exact add_pos_of_pos_of_nonneg (lt_of_lt_of_le hm1 key) h1
  -- (C3)
  set K := Kx (Real.exp x) (Real.exp (x + 7)) (x + 7) with hK
  set Kup := Kupx (Real.exp x) (Real.exp (x + 7)) (x + 7) with hKup
  set D := Dx (Real.exp x) (Real.exp (x + 7)) (x + 7) with hDdef
  set s14 := Real.sqrt (m2x (Real.exp 14) (Real.exp (14 + 7)) (14 + 7)) with hs14
  have hKlow0 : 0 ≤ Klowx (Real.exp x) (Real.exp (x + 7)) (x + 7) := by
    unfold Klowx
    have : 0 ≤ 1 / 6 - Ax (Real.exp x) (Real.exp (x + 7)) := sub_nonneg.mpr (le_trans hA (le_trans hA14 (by norm_num)))
    positivity
  have hKpos : 0 ≤ K := le_trans hKlow0 hKl
  have hD1 : D ≤ 1 := by
    have : 0 ≤ 4 * Ax (Real.exp x) (Real.exp (x + 7)) * K := by positivity
    simp only [hDdef, Dx]; linarith
  have hsD : Real.sqrt D ≤ 1 := Real.sqrt_le_one.mpr hD1
  have hs14D : s14 ≤ Real.sqrt D := Real.sqrt_le_sqrt (by linarith)
  have hs140 : 0 ≤ s14 := Real.sqrt_nonneg _
  have hsD0 : 0 ≤ Real.sqrt D := Real.sqrt_nonneg _
  set Lm := Lmaxx (Real.exp x) (Real.exp (x + 7)) (x + 7) with hLm
  have hLm1 : K + 1 ≤ Lm := by
    have : K ≤ 2 * K / (1 + Real.sqrt D) := by
      rw [le_div_iff₀ (by linarith)]
      linarith [mul_nonneg hKpos (sub_nonneg.mpr hsD)]
    simp only [hLm, Lmaxx]
    rw [← hK, ← hDdef]
    linarith
  set M := 2 * Kup / (1 + s14) + 101 / 100 with hM
  have hLm2 : Lm ≤ M := by
    have : 2 * K / (1 + Real.sqrt D) ≤ 2 * Kup / (1 + s14) := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      linarith [mul_nonneg (sub_nonneg.mpr hKK) (add_nonneg zero_le_one hs140),
        mul_nonneg (le_trans hKpos hKK) (sub_nonneg.mpr hs14D)]
    simp only [hLm, hM, Lmaxx]
    rw [← hK, ← hDdef]
    linarith
  have hLy : x + 7 ≤ Lm := by
    unfold Klowx at hKl
    have : Ax (Real.exp x) (Real.exp (x + 7)) ≤ 1 / 12 := le_trans hA hA14
    linarith [mul_nonneg (sq_nonneg (x + 7)) (sub_nonneg.mpr this),
      mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr h)]
  have hLm0 : 0 ≤ Lm := by linarith
  -- `a Lm² ≤ a(14) Lmaxbar(14)²`
  have hMb : 5 / (6 * Real.sqrt (Real.exp x)) * Lm ^ 2 ≤ 5 / (6 * Real.sqrt (Real.exp 14)) *
      Lmaxbarx (Real.exp 14) (Real.exp (14 + 7)) (14 + 7) ^ 2 := by
    have hphi := phi_le h
    have he : Real.exp (-x / 4) ≤ Real.exp (-14 / 4) := Real.exp_le_exp.mpr (by linarith)
    have hKup14 := Kup_nonneg (le_refl (14 : ℝ))
    have heM : Real.exp (-x / 4) * M ≤ Real.exp (-14 / 4) * Lmaxbarx (Real.exp 14) (Real.exp (14 + 7)) (14 + 7) := by
      have e1 : Real.exp (-x / 4) * M = 2 * (Real.exp (-x / 4) * Kup) / (1 + s14) + 101 / 100 * Real.exp (-x / 4) := by
        simp only [hM]; ring
      have e2 : Real.exp (-14 / 4) * Lmaxbarx (Real.exp 14) (Real.exp (14 + 7)) (14 + 7) =
          2 * (Real.exp (-14 / 4) * Kupx (Real.exp 14) (Real.exp (14 + 7)) (14 + 7)) / (1 + s14) +
            101 / 100 * Real.exp (-14 / 4) := by
        simp only [Lmaxbarx, hs14]; ring
      rw [e1, e2]
      have : 2 * (Real.exp (-x / 4) * Kup) / (1 + s14) ≤
          2 * (Real.exp (-14 / 4) * Kupx (Real.exp 14) (Real.exp (14 + 7)) (14 + 7)) / (1 + s14) := by
        gcongr
      linarith
    have hM0 : 0 ≤ Real.exp (-x / 4) * M := by
      have : 0 ≤ M := by linarith
      positivity
    have hsq : (Real.exp (-x / 4) * M) ^ 2 ≤
        (Real.exp (-14 / 4) * Lmaxbarx (Real.exp 14) (Real.exp (14 + 7)) (14 + 7)) ^ 2 := by gcongr
    have e3 : 5 / (6 * Real.sqrt (Real.exp x)) * M ^ 2 = 5 / 6 * (Real.exp (-x / 4) * M) ^ 2 := by
      rw [a_eq']; ring
    have e4 : 5 / (6 * Real.sqrt (Real.exp 14)) * Lmaxbarx (Real.exp 14) (Real.exp (14 + 7)) (14 + 7) ^ 2 =
        5 / 6 * (Real.exp (-14 / 4) * Lmaxbarx (Real.exp 14) (Real.exp (14 + 7)) (14 + 7)) ^ 2 := by
      rw [a_eq']; ring
    have : 5 / (6 * Real.sqrt (Real.exp x)) * Lm ^ 2 ≤ 5 / (6 * Real.sqrt (Real.exp x)) * M ^ 2 := by gcongr
    linarith
  have hEL := Ex_L_le h hLy
  have hC3 : 0 < Gx x (Real.exp x) (Real.exp (x + 7)) (x + 7) Lm := by
    have e1 : Gx x (Real.exp x) (Real.exp (x + 7)) (x + 7) Lm = 19 / 40 * Lm - x / 4 - K0x (Real.exp (x + 7)) - 5 / (6 * Real.sqrt (Real.exp x)) * Lm ^ 2 -
        2 * (5 / (6 * Real.sqrt (Real.exp x)) * (x - Real.log 4)) + 5 / (6 * Real.sqrt (Real.exp x)) * (x - Real.log 4) ^ 2 - Ex x (Real.exp x) (Real.exp (x + 7)) (x + 7) Lm := by
      unfold Gx; ring
    have e3 : m3x 14 (Real.exp 14) (Real.exp (14 + 7)) (14 + 7) =
        19 / 40 * (Klowx (Real.exp 14) (Real.exp (14 + 7)) (14 + 7) + 1) - 14 / 4 - K0x (Real.exp (14 + 7)) -
          5 / (6 * Real.sqrt (Real.exp 14)) * Lmaxbarx (Real.exp 14) (Real.exp (14 + 7)) (14 + 7) ^ 2 -
          2 * (5 / (6 * Real.sqrt (Real.exp 14)) * (14 - Real.log 4)) -
          Ex 14 (Real.exp 14) (Real.exp (14 + 7)) (14 + 7) (14 + 7) := by
      unfold m3x; ring
    have hlin : 19 / 40 * (Klowx (Real.exp 14) (Real.exp (14 + 7)) (14 + 7) + 1) - 14 / 4 ≤
        19 / 40 * Lm - x / 4 := by
      unfold Klowx at hKl ⊢
      have h1 : 1 / 12 ≤ 1 / 6 - Ax (Real.exp 14) (Real.exp (14 + 7)) := by linarith
      have h2 : (14 + 7 : ℝ) ^ 2 + 42 * (x - 14) ≤ (x + 7) ^ 2 := by linarith [sq_nonneg (x - 14)]
      have h3 : ((14 + 7 : ℝ) ^ 2 + 42 * (x - 14)) * (1 / 6 - Ax (Real.exp 14) (Real.exp (14 + 7))) ≤
          (x + 7) ^ 2 * (1 / 6 - Ax (Real.exp x) (Real.exp (x + 7))) := by
        have h4 : 0 ≤ 1 / 6 - Ax (Real.exp 14) (Real.exp (14 + 7)) := by linarith
        calc _ ≤ (x + 7) ^ 2 * (1 / 6 - Ax (Real.exp 14) (Real.exp (14 + 7))) := by gcongr
          _ ≤ _ := by gcongr
      linarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr h1)]
    have h1 : 0 ≤ 5 / (6 * Real.sqrt (Real.exp x)) * (x - Real.log 4) ^ 2 := by positivity
    rw [e1]
    -- `m3(14) ≤ G(Lmax)`, term by term (8.2)
    refine lt_of_lt_of_le hm3 ?_
    rw [e3]
    exact sub_le_sub (le_add_of_le_of_nonneg (sub_le_sub (sub_le_sub (sub_le_sub hlin hK0) hMb)
      (mul_le_mul_of_nonneg_left hP2 (by norm_num))) h1) (le_trans hEL hE)
  exact ⟨hC1, hC2, hC3⟩

end Mono

end HIST1.H8
