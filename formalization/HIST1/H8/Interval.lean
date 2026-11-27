import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.Exponential

/-!
# HIST1.H8.Interval: directed-rounding enclosures for the H8 margins (proof v3.2, 8.3, (Q0-a) and (Q0-b))

Proof 8.3 asks for interval evaluation of the three margins with directed rounding. This module is the arithmetic used
to replay the S2 and S3 certificates in the kernel. It is exact integer arithmetic on fixed-point numbers: an interval
is a pair of integer mantissas `lo, hi` at the scale `Sc = 2^128` and a flag `ok`; `Mem x a` says that, when the flag is
set, `lo/Sc ≤ x ≤ hi/Sc`. Every operation rounds its lower end down and its upper end up (`fdiv`, `cdiv`), and clears
the flag when its side condition (a sign, or the range of a series) fails at run time, so that `Mem` is preserved by
every operation without any hypothesis on the data. A margin is certified only when the final flag is set.

The enclosures of `exp`, `log (1 - x)` and the constants `log 2`, `log 3`, `log 5` come from the series alone:
* `Real.sum_le_exp_of_nonneg` and `Real.exp_bound'` (the exponential series and its Taylor remainder on `[0, 1]`),
  with the argument reduced by `2^8` and squared back (`Real.exp_nat_mul`);
* `Real.abs_log_sub_add_sum_range_le` (the series of `-log (1 - x)` with its remainder `|x|^(n+1)/(1 - |x|)`);
  `log 2 = -log (1 - 1/2)`, `log 3 = log 2 - log (1 - 1/3)`, `log 5 = 2 log 2 - log (1 - 1/5)`.
No numerical-constant lemma of Mathlib is used (KT (4)); `√` is enclosed by integer squares checked at run time.
-/

set_option autoImplicit false

namespace HIST1.H8

/-! ## Fixed-point scale and rounded division -/

/-- The fixed-point scale `2^128`. -/
def Sc : ℤ := 340282366920938463463374607431768211456

/-- The scale `2^136 = 2^8 Sc` of the Taylor stage of `exp`. -/
def Wc : ℤ := 87112285931760246646623899502532662132736

theorem Sc_eq : Sc = 2 ^ 128 := by norm_num [Sc]
theorem Wc_eq : Wc = 256 * Sc := by norm_num [Wc, Sc]
theorem Sc_pos : (0 : ℤ) < Sc := by norm_num [Sc]
theorem Wc_pos : (0 : ℤ) < Wc := by norm_num [Wc]
theorem Sc_posR : (0 : ℝ) < Sc := by exact_mod_cast Sc_pos
theorem Wc_posR : (0 : ℝ) < Wc := by exact_mod_cast Wc_pos
theorem Wc_eqR : (Wc : ℝ) = 256 * Sc := by exact_mod_cast Wc_eq

/-- Division rounded down (for a positive divisor). -/
def fdiv (x y : ℤ) : ℤ := x / y

/-- Division rounded up (for a positive divisor). -/
def cdiv (x y : ℤ) : ℤ := -((-x) / y)

theorem fdiv_mul_le (x : ℤ) {y : ℤ} (hy : 0 < y) : fdiv x y * y ≤ x := Int.ediv_mul_le x hy.ne'

theorem le_cdiv_mul (x : ℤ) {y : ℤ} (hy : 0 < y) : x ≤ cdiv x y * y := by
  have := Int.ediv_mul_le (-x) hy.ne'
  unfold cdiv
  rw [neg_mul]
  linarith

theorem fdiv_le_div (x : ℤ) {y : ℤ} (hy : 0 < y) : (fdiv x y : ℝ) ≤ (x : ℝ) / y := by
  rw [le_div_iff₀ (by exact_mod_cast hy)]
  exact_mod_cast fdiv_mul_le x hy

theorem div_le_cdiv (x : ℤ) {y : ℤ} (hy : 0 < y) : (x : ℝ) / y ≤ cdiv x y := by
  rw [div_le_iff₀ (by exact_mod_cast hy)]
  exact_mod_cast le_cdiv_mul x hy

theorem fdiv_nonneg {x y : ℤ} (hx : 0 ≤ x) (hy : 0 < y) : 0 ≤ fdiv x y := Int.ediv_nonneg hx hy.le

theorem cdiv_nonneg {x y : ℤ} (hx : 0 ≤ x) (hy : 0 < y) : 0 ≤ cdiv x y := by
  have h := le_cdiv_mul x hy
  by_contra hneg
  push Not at hneg
  have : cdiv x y * y < 0 := Int.mul_neg_of_neg_of_pos hneg hy
  omega

/-! ## Intervals -/

/-- A closed interval `[lo/Sc, hi/Sc]` with a validity flag. -/
structure Iv where
  lo : ℤ
  hi : ℤ
  ok : Bool

/-- `x` lies in `a` whenever the flag of `a` is set. -/
def Mem (x : ℝ) (a : Iv) : Prop := a.ok = true → (a.lo : ℝ) / Sc ≤ x ∧ x ≤ (a.hi : ℝ) / Sc

theorem Mem.pos {x : ℝ} {a : Iv} (h : Mem x a) (hok : a.ok = true) (hlo : 0 < a.lo) : 0 < x := by
  have h1 := (h hok).1
  have : (0 : ℝ) < (a.lo : ℝ) / Sc := div_pos (by exact_mod_cast hlo) Sc_posR
  linarith

theorem Mem.le_of_le {x : ℝ} {a : Iv} (h : Mem x a) (hok : a.ok = true) {n d : ℤ} (hd : 0 < d)
    (hle : n * Sc ≤ d * a.lo) : (n : ℝ) / d ≤ x := by
  have h1 := (h hok).1
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hle' : (n : ℝ) * Sc ≤ d * a.lo := by exact_mod_cast hle
  have : (n : ℝ) / d ≤ (a.lo : ℝ) / Sc := by
    rw [div_le_div_iff₀ hd' Sc_posR]
    linarith
  linarith

theorem Mem.le_hi {x : ℝ} {a : Iv} (h : Mem x a) (hok : a.ok = true) {n d : ℤ} (hd : 0 < d)
    (hle : d * a.hi ≤ n * Sc) : x ≤ (n : ℝ) / d := by
  have h1 := (h hok).2
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hle' : (d : ℝ) * a.hi ≤ n * Sc := by exact_mod_cast hle
  have : (a.hi : ℝ) / Sc ≤ (n : ℝ) / d := by
    rw [div_le_div_iff₀ Sc_posR hd']
    linarith
  linarith

/-- The point `n`. -/
def ofInt (n : ℤ) : Iv := ⟨n * Sc, n * Sc, true⟩

theorem mem_ofInt (n : ℤ) : Mem (n : ℝ) (ofInt n) := by
  intro _
  simp only [ofInt, Int.cast_mul]
  rw [mul_div_cancel_right₀ _ Sc_posR.ne']
  exact ⟨le_rfl, le_rfl⟩

/-- The point `n/d` (`d > 0`), rounded outward. -/
def ofFrac (n d : ℤ) : Iv := ⟨fdiv (n * Sc) d, cdiv (n * Sc) d, decide (0 < d)⟩

theorem mem_ofFrac (n d : ℤ) : Mem ((n : ℝ) / d) (ofFrac n d) := by
  intro h
  simp only [ofFrac, decide_eq_true_eq] at h
  have hS := Sc_posR
  have e : (n : ℝ) / d = ((n * Sc : ℤ) : ℝ) / d / Sc := by
    push_cast
    field_simp
  rw [e]
  exact ⟨div_le_div_of_nonneg_right (fdiv_le_div _ h) hS.le,
    div_le_div_of_nonneg_right (div_le_cdiv _ h) hS.le⟩

/-- Sum. -/
def Iv.add (a b : Iv) : Iv := ⟨a.lo + b.lo, a.hi + b.hi, a.ok && b.ok⟩

theorem mem_add {x y : ℝ} {a b : Iv} (hx : Mem x a) (hy : Mem y b) : Mem (x + y) (a.add b) := by
  intro h
  simp only [Iv.add, Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := hx h.1
  obtain ⟨h3, h4⟩ := hy h.2
  simp only [Iv.add, Int.cast_add, add_div]
  constructor <;> linarith

/-- Negation. -/
def Iv.neg (a : Iv) : Iv := ⟨-a.hi, -a.lo, a.ok⟩

theorem mem_neg {x : ℝ} {a : Iv} (hx : Mem x a) : Mem (-x) a.neg := by
  intro h
  obtain ⟨h1, h2⟩ := hx h
  simp only [Iv.neg, Int.cast_neg, neg_div]
  constructor <;> linarith

/-- Difference. -/
def Iv.sub (a b : Iv) : Iv := a.add b.neg

theorem mem_sub {x y : ℝ} {a b : Iv} (hx : Mem x a) (hy : Mem y b) : Mem (x - y) (a.sub b) := by
  rw [sub_eq_add_neg]
  exact mem_add hx (mem_neg hy)

/-- Product of two intervals with nonnegative lower ends (flag cleared otherwise). -/
def Iv.mul (a b : Iv) : Iv :=
  ⟨fdiv (a.lo * b.lo) Sc, cdiv (a.hi * b.hi) Sc, a.ok && b.ok && decide (0 ≤ a.lo) && decide (0 ≤ b.lo)⟩

theorem mem_mul {x y : ℝ} {a b : Iv} (hx : Mem x a) (hy : Mem y b) : Mem (x * y) (a.mul b) := by
  intro h
  simp only [Iv.mul, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨ha, hb⟩, hal⟩, hbl⟩ := h
  obtain ⟨h1, h2⟩ := hx ha
  obtain ⟨h3, h4⟩ := hy hb
  have hS := Sc_posR
  have e1 : (0 : ℝ) ≤ (a.lo : ℝ) / Sc := div_nonneg (by exact_mod_cast hal) hS.le
  have e2 : (0 : ℝ) ≤ (b.lo : ℝ) / Sc := div_nonneg (by exact_mod_cast hbl) hS.le
  constructor
  · calc ((fdiv (a.lo * b.lo) Sc : ℤ) : ℝ) / Sc ≤ ((a.lo * b.lo : ℤ) : ℝ) / Sc / Sc :=
          div_le_div_of_nonneg_right (fdiv_le_div _ Sc_pos) hS.le
      _ = ((a.lo : ℝ) / Sc) * ((b.lo : ℝ) / Sc) := by push_cast; ring
      _ ≤ x * y := mul_le_mul h1 h3 e2 (le_trans e1 h1)
  · calc x * y ≤ ((a.hi : ℝ) / Sc) * ((b.hi : ℝ) / Sc) :=
          mul_le_mul h2 h4 (le_trans e2 h3) (le_trans (le_trans e1 h1) h2)
      _ = ((a.hi * b.hi : ℤ) : ℝ) / Sc / Sc := by push_cast; ring
      _ ≤ ((cdiv (a.hi * b.hi) Sc : ℤ) : ℝ) / Sc :=
          div_le_div_of_nonneg_right (div_le_cdiv _ Sc_pos) hS.le

/-- Quotient of an interval with nonnegative lower end by an interval with positive lower end. -/
def Iv.div (a b : Iv) : Iv :=
  ⟨fdiv (a.lo * Sc) b.hi, cdiv (a.hi * Sc) b.lo, a.ok && b.ok && decide (0 ≤ a.lo) && decide (0 < b.lo)⟩

theorem mem_div {x y : ℝ} {a b : Iv} (hx : Mem x a) (hy : Mem y b) : Mem (x / y) (a.div b) := by
  intro h
  simp only [Iv.div, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨ha, hb⟩, hal⟩, hbl⟩ := h
  obtain ⟨h1, h2⟩ := hx ha
  obtain ⟨h3, h4⟩ := hy hb
  have hS := Sc_posR
  have hal' : (0 : ℝ) ≤ a.lo := by exact_mod_cast hal
  have hbl' : (0 : ℝ) < b.lo := by exact_mod_cast hbl
  have hy0 : 0 < y := lt_of_lt_of_le (div_pos hbl' hS) h3
  have hbh' : (0 : ℝ) < b.hi := by
    have : (0 : ℝ) < (b.hi : ℝ) / Sc := lt_of_lt_of_le hy0 h4
    exact (div_pos_iff_of_pos_right hS).mp this
  have hbh : (0 : ℤ) < b.hi := by exact_mod_cast hbh'
  have hx0 : 0 ≤ x := le_trans (div_nonneg hal' hS.le) h1
  constructor
  · set F : ℤ := fdiv (a.lo * Sc) b.hi with hF
    have hF0 : (0 : ℝ) ≤ F := by exact_mod_cast fdiv_nonneg (mul_nonneg hal Sc_pos.le) hbh
    have hFm : (F : ℝ) * b.hi ≤ a.lo * Sc := by exact_mod_cast fdiv_mul_le (a.lo * Sc) hbh
    rw [le_div_iff₀ hy0]
    calc (F : ℝ) / Sc * y ≤ (F : ℝ) / Sc * ((b.hi : ℝ) / Sc) :=
          mul_le_mul_of_nonneg_left h4 (div_nonneg hF0 hS.le)
      _ = ((F : ℝ) * b.hi) / Sc / Sc := by ring
      _ ≤ ((a.lo : ℝ) * Sc) / Sc / Sc := by gcongr
      _ = (a.lo : ℝ) / Sc := by field_simp
      _ ≤ x := h1
  · set C : ℤ := cdiv (a.hi * Sc) b.lo with hC
    have hah : (0 : ℝ) ≤ a.hi := by
      have : (0 : ℝ) ≤ (a.hi : ℝ) / Sc := le_trans hx0 h2
      exact (div_nonneg_iff.mp this).elim (fun h => h.1) (fun h => absurd h.2 (not_le.mpr hS))
    have hCm : (a.hi : ℝ) * Sc ≤ C * b.lo := by exact_mod_cast le_cdiv_mul (a.hi * Sc) hbl
    have hC0 : (0 : ℝ) ≤ C := by
      by_contra hneg
      push Not at hneg
      have := mul_neg_of_neg_of_pos hneg hbl'
      nlinarith
    rw [div_le_iff₀ hy0]
    calc x ≤ (a.hi : ℝ) / Sc := h2
      _ = ((a.hi : ℝ) * Sc) / Sc / Sc := by field_simp
      _ ≤ ((C : ℝ) * b.lo) / Sc / Sc := by gcongr
      _ = (C : ℝ) / Sc * ((b.lo : ℝ) / Sc) := by ring
      _ ≤ (C : ℝ) / Sc * y := mul_le_mul_of_nonneg_left h3 (div_nonneg hC0 hS.le)

/-! ## The exponential -/

/-- Lower Taylor sum of `exp t`, `t = m/Wc`: `j` more terms from index `i`, current term `T ≈ t^i/i!`, sum `acc`
(all at scale `Wc`, rounded down). -/
def tayLoAux (m : ℤ) : ℕ → ℕ → ℤ → ℤ → ℤ
  | 0, _, _, acc => acc
  | j + 1, i, T, acc => tayLoAux m j (i + 1) (fdiv (T * m) (Wc * (i + 1))) (acc + T)

/-- Upper Taylor sum of `exp t`, `t = m/Wc`, with the remainder `t^i (i+1)/(i! i)` added at the end. -/
def tayHiAux (m : ℤ) : ℕ → ℕ → ℤ → ℤ → ℤ
  | 0, i, T, acc => acc + cdiv (T * (i + 1)) i
  | j + 1, i, T, acc => tayHiAux m j (i + 1) (cdiv (T * m) (Wc * (i + 1))) (acc + T)

/-- `k` squarings at scale `Wc`, rounded down. -/
def sqLo : ℕ → ℤ → ℤ
  | 0, x => x
  | k + 1, x => sqLo k (fdiv (x * x) Wc)

/-- `k` squarings at scale `Wc`, rounded up. -/
def sqHi : ℕ → ℤ → ℤ
  | 0, x => x
  | k + 1, x => sqHi k (cdiv (x * x) Wc)

theorem term_succ_eq (t : ℝ) (i : ℕ) :
    t ^ (i + 1) / ((i + 1).factorial : ℝ) = t ^ i / (i.factorial : ℝ) * t / ((i : ℝ) + 1) := by
  rw [Nat.factorial_succ]
  push_cast
  have : (i.factorial : ℝ) ≠ 0 := by positivity
  field_simp
  ring

theorem tayLoAux_le {m : ℤ} (hm : 0 ≤ m) :
    ∀ (j i : ℕ) (T acc : ℤ), 0 ≤ T →
      (T : ℝ) / Wc ≤ ((m : ℝ) / Wc) ^ i / (i.factorial : ℝ) →
      (acc : ℝ) / Wc ≤ ∑ k ∈ Finset.range i, ((m : ℝ) / Wc) ^ k / (k.factorial : ℝ) →
      (tayLoAux m j i T acc : ℝ) / Wc ≤ ∑ k ∈ Finset.range (i + j), ((m : ℝ) / Wc) ^ k / (k.factorial : ℝ) := by
  intro j
  induction j with
  | zero => intro i T acc _ _ hacc; simpa [tayLoAux] using hacc
  | succ j ih =>
    intro i T acc hT hTle hacc
    simp only [tayLoAux]
    have hW := Wc_posR
    have hdpos : (0 : ℤ) < Wc * ((i : ℤ) + 1) := mul_pos Wc_pos (by omega)
    have ht0 : (0 : ℝ) ≤ (m : ℝ) / Wc := div_nonneg (by exact_mod_cast hm) hW.le
    rw [show i + (j + 1) = i + 1 + j by omega]
    apply ih
    · exact fdiv_nonneg (mul_nonneg hT hm) hdpos
    · rw [term_succ_eq]
      calc ((fdiv (T * m) (Wc * ((i : ℤ) + 1)) : ℤ) : ℝ) / Wc
          ≤ ((T * m : ℤ) : ℝ) / ((Wc * ((i : ℤ) + 1) : ℤ) : ℝ) / Wc :=
            div_le_div_of_nonneg_right (fdiv_le_div _ hdpos) hW.le
        _ = (T : ℝ) / Wc * ((m : ℝ) / Wc) / ((i : ℝ) + 1) := by push_cast; field_simp
        _ ≤ ((m : ℝ) / Wc) ^ i / (i.factorial : ℝ) * ((m : ℝ) / Wc) / ((i : ℝ) + 1) := by gcongr
    · rw [Finset.sum_range_succ]
      push_cast
      rw [add_div]
      exact add_le_add hacc hTle

theorem le_tayHiAux {m : ℤ} (hm : 0 ≤ m) (hm1 : m ≤ Wc) :
    ∀ (j i : ℕ) (T acc : ℤ), 0 < i + j →
      ((m : ℝ) / Wc) ^ i / (i.factorial : ℝ) ≤ (T : ℝ) / Wc →
      ∑ k ∈ Finset.range i, ((m : ℝ) / Wc) ^ k / (k.factorial : ℝ) ≤ (acc : ℝ) / Wc →
      Real.exp ((m : ℝ) / Wc) ≤ (tayHiAux m j i T acc : ℝ) / Wc := by
  have hW := Wc_posR
  have ht0 : (0 : ℝ) ≤ (m : ℝ) / Wc := div_nonneg (by exact_mod_cast hm) hW.le
  have ht1 : (m : ℝ) / Wc ≤ 1 := by
    rw [div_le_one hW]
    exact_mod_cast hm1
  intro j
  induction j with
  | zero =>
    intro i T acc hi hTle hacc
    simp only [tayHiAux, Nat.add_zero] at hi ⊢
    have hi' : (0 : ℤ) < (i : ℤ) := by exact_mod_cast hi
    have hir : (0 : ℝ) < (i : ℝ) := by exact_mod_cast hi
    have hb := Real.exp_bound' ht0 ht1 hi
    have hrem : ((m : ℝ) / Wc) ^ i * ((i : ℝ) + 1) / ((i.factorial : ℝ) * i) ≤
        ((cdiv (T * ((i : ℤ) + 1)) (i : ℤ) : ℤ) : ℝ) / Wc := by
      calc ((m : ℝ) / Wc) ^ i * ((i : ℝ) + 1) / ((i.factorial : ℝ) * i)
          = ((m : ℝ) / Wc) ^ i / (i.factorial : ℝ) * (((i : ℝ) + 1) / i) := by
            have : (i.factorial : ℝ) ≠ 0 := by positivity
            field_simp
        _ ≤ (T : ℝ) / Wc * (((i : ℝ) + 1) / i) := by gcongr
        _ = ((T * ((i : ℤ) + 1) : ℤ) : ℝ) / ((i : ℤ) : ℝ) / Wc := by push_cast; field_simp
        _ ≤ _ := div_le_div_of_nonneg_right (div_le_cdiv _ hi') hW.le
    push_cast at hrem ⊢
    rw [add_div]
    linarith
  | succ j ih =>
    intro i T acc _ hTle hacc
    simp only [tayHiAux]
    have hdpos : (0 : ℤ) < Wc * ((i : ℤ) + 1) := mul_pos Wc_pos (by omega)
    apply ih (i + 1) _ _ (by omega)
    · rw [term_succ_eq]
      calc ((m : ℝ) / Wc) ^ i / (i.factorial : ℝ) * ((m : ℝ) / Wc) / ((i : ℝ) + 1)
          ≤ (T : ℝ) / Wc * ((m : ℝ) / Wc) / ((i : ℝ) + 1) := by gcongr
        _ = ((T * m : ℤ) : ℝ) / ((Wc * ((i : ℤ) + 1) : ℤ) : ℝ) / Wc := by push_cast; field_simp
        _ ≤ _ := div_le_div_of_nonneg_right (div_le_cdiv _ hdpos) hW.le
    · rw [Finset.sum_range_succ]
      push_cast
      rw [add_div]
      exact add_le_add hacc hTle

theorem tayLoAux_ge {m : ℤ} (hm : 0 ≤ m) :
    ∀ (j i : ℕ) (T acc : ℤ), 0 ≤ T → acc ≤ tayLoAux m j i T acc := by
  intro j
  induction j with
  | zero => intro i T acc _; simp [tayLoAux]
  | succ j ih =>
    intro i T acc hT
    simp only [tayLoAux]
    have hdpos : (0 : ℤ) < Wc * ((i : ℤ) + 1) := mul_pos Wc_pos (by omega)
    have := ih (i + 1) (fdiv (T * m) (Wc * ((i : ℤ) + 1))) (acc + T)
      (fdiv_nonneg (mul_nonneg hT hm) hdpos)
    linarith

theorem tayLoAux_ge_succ {m : ℤ} (hm : 0 ≤ m) (j i : ℕ) (T acc : ℤ) (hT : 0 ≤ T) :
    acc + T ≤ tayLoAux m (j + 1) i T acc := by
  simp only [tayLoAux]
  exact tayLoAux_ge hm j (i + 1) _ _ (fdiv_nonneg (mul_nonneg hT hm) (mul_pos Wc_pos (by omega)))

theorem sqLo_le : ∀ (k : ℕ) (x : ℤ) (v : ℝ), 0 ≤ x → (x : ℝ) / Wc ≤ v →
    (sqLo k x : ℝ) / Wc ≤ v ^ (2 ^ k) := by
  intro k
  induction k with
  | zero => intro x v _ h; simpa [sqLo] using h
  | succ k ih =>
    intro x v hx h
    simp only [sqLo]
    have hW := Wc_posR
    have hx0 : (0 : ℝ) ≤ (x : ℝ) / Wc := div_nonneg (by exact_mod_cast hx) hW.le
    rw [pow_succ', pow_mul]
    apply ih _ _ (fdiv_nonneg (mul_nonneg hx hx) Wc_pos)
    calc ((fdiv (x * x) Wc : ℤ) : ℝ) / Wc ≤ ((x * x : ℤ) : ℝ) / Wc / Wc :=
          div_le_div_of_nonneg_right (fdiv_le_div _ Wc_pos) hW.le
      _ = ((x : ℝ) / Wc) ^ 2 := by push_cast; ring
      _ ≤ v ^ 2 := by gcongr

theorem le_sqHi : ∀ (k : ℕ) (x : ℤ) (v : ℝ), 0 ≤ v → v ≤ (x : ℝ) / Wc →
    v ^ (2 ^ k) ≤ (sqHi k x : ℝ) / Wc := by
  intro k
  induction k with
  | zero => intro x v _ h; simpa [sqHi] using h
  | succ k ih =>
    intro x v hv h
    simp only [sqHi]
    have hW := Wc_posR
    rw [pow_succ', pow_mul]
    apply ih _ _ (by positivity)
    calc v ^ 2 ≤ ((x : ℝ) / Wc) ^ 2 := by gcongr
      _ = ((x * x : ℤ) : ℝ) / Wc / Wc := by push_cast; ring
      _ ≤ ((cdiv (x * x) Wc : ℤ) : ℝ) / Wc := div_le_div_of_nonneg_right (div_le_cdiv _ Wc_pos) hW.le

theorem sqLo_ge : ∀ (k : ℕ) (x : ℤ), Wc ≤ x → Wc ≤ sqLo k x := by
  intro k
  induction k with
  | zero => intro x h; simpa [sqLo] using h
  | succ k ih =>
    intro x h
    simp only [sqLo]
    apply ih
    have h1 : Wc * Wc ≤ x * x := Int.mul_le_mul h h Wc_pos.le (le_trans Wc_pos.le h)
    calc Wc = fdiv (Wc * Wc) Wc := by simp [fdiv, Int.mul_ediv_cancel _ Wc_pos.ne']
      _ ≤ fdiv (x * x) Wc := Int.ediv_le_ediv Wc_pos h1

/-- Lower end of `exp (m/Sc)` for `0 ≤ m ≤ Wc` (40 Taylor terms after reduction by `2^8`, 8 squarings). -/
def expPosLo (m : ℤ) : ℤ := fdiv (sqLo 8 (tayLoAux m 40 0 Wc 0)) 256

/-- Upper end of `exp (m/Sc)` for `0 ≤ m ≤ Wc`. -/
def expPosHi (m : ℤ) : ℤ := cdiv (sqHi 8 (tayHiAux m 40 0 Wc 0)) 256

theorem exp_eq_pow (m : ℤ) : Real.exp ((m : ℝ) / Sc) = Real.exp ((m : ℝ) / Wc) ^ (2 ^ 8) := by
  rw [← Real.exp_nat_mul, Wc_eqR]
  congr 1
  have := Sc_posR.ne'
  push_cast
  field_simp

theorem expPosLo_le {m : ℤ} (hm : 0 ≤ m) : (expPosLo m : ℝ) / Sc ≤ Real.exp ((m : ℝ) / Sc) := by
  have hW := Wc_posR
  have hS := Sc_posR
  set X := tayLoAux m 40 0 Wc 0 with hX
  have hX0 : Wc ≤ X := by
    have h := tayLoAux_ge_succ hm 39 0 Wc 0 Wc_pos.le
    rw [zero_add] at h
    exact h
  have hT : (X : ℝ) / Wc ≤ Real.exp ((m : ℝ) / Wc) := by
    have h := tayLoAux_le hm 40 0 Wc 0 Wc_pos.le (by simp [hW.ne']) (by simp)
    simp only [Nat.zero_add] at h
    exact le_trans h (Real.sum_le_exp_of_nonneg (div_nonneg (by exact_mod_cast hm) hW.le) 40)
  have hsq := sqLo_le 8 X _ (le_trans Wc_pos.le hX0) hT
  rw [exp_eq_pow]
  calc ((expPosLo m : ℤ) : ℝ) / Sc ≤ ((sqLo 8 X : ℤ) : ℝ) / 256 / Sc :=
        div_le_div_of_nonneg_right (by simpa [expPosLo, hX] using fdiv_le_div (sqLo 8 X) (by norm_num : (0 : ℤ) < 256)) hS.le
    _ = ((sqLo 8 X : ℤ) : ℝ) / Wc := by rw [Wc_eqR]; field_simp
    _ ≤ _ := hsq

theorem le_expPosHi {m : ℤ} (hm : 0 ≤ m) (hm1 : m ≤ Wc) :
    Real.exp ((m : ℝ) / Sc) ≤ (expPosHi m : ℝ) / Sc := by
  have hW := Wc_posR
  have hS := Sc_posR
  have hT := le_tayHiAux hm hm1 40 0 Wc 0 (by norm_num) (by simp [hW.ne']) (by simp)
  have hsq := le_sqHi 8 _ _ (Real.exp_pos _).le hT
  rw [exp_eq_pow]
  calc _ ≤ ((sqHi 8 (tayHiAux m 40 0 Wc 0) : ℤ) : ℝ) / Wc := hsq
    _ = ((sqHi 8 (tayHiAux m 40 0 Wc 0) : ℤ) : ℝ) / 256 / Sc := by rw [Wc_eqR]; field_simp
    _ ≤ ((expPosHi m : ℤ) : ℝ) / Sc := by
        have h256 : (0 : ℤ) < 256 := by norm_num
        have h1 := div_le_cdiv (sqHi 8 (tayHiAux m 40 0 Wc 0)) h256
        have h2 : ((sqHi 8 (tayHiAux m 40 0 Wc 0) : ℤ) : ℝ) / 256 ≤ ((expPosHi m : ℤ) : ℝ) := by
          simpa [expPosHi] using h1
        exact div_le_div_of_nonneg_right h2 hS.le

theorem expPosLo_ge {m : ℤ} (hm : 0 ≤ m) : Sc ≤ expPosLo m := by
  have hX0 : Wc ≤ tayLoAux m 40 0 Wc 0 := by
    have h := tayLoAux_ge_succ hm 39 0 Wc 0 Wc_pos.le
    rw [zero_add] at h
    exact h
  have h := sqLo_ge 8 _ hX0
  unfold expPosLo fdiv
  rw [Wc_eq] at h
  have : Sc = 256 * Sc / 256 := by omega
  calc Sc = 256 * Sc / 256 := this
    _ ≤ _ := Int.ediv_le_ediv (by norm_num) h

/-- Lower end of `exp (m/Sc)`, `|m| ≤ Wc`. -/
def expLoM (m : ℤ) : ℤ := if 0 ≤ m then expPosLo m else fdiv (Sc * Sc) (expPosHi (-m))

/-- Upper end of `exp (m/Sc)`, `|m| ≤ Wc`. -/
def expHiM (m : ℤ) : ℤ := if 0 ≤ m then expPosHi m else cdiv (Sc * Sc) (expPosLo (-m))

theorem expLoM_le {m : ℤ} (hm1 : -Wc ≤ m) : (expLoM m : ℝ) / Sc ≤ Real.exp ((m : ℝ) / Sc) := by
  have hS := Sc_posR
  unfold expLoM
  split_ifs with h
  · exact expPosLo_le h
  · push Not at h
    have hpos : 0 ≤ -m := by omega
    have hup := le_expPosHi hpos (by omega)
    have hE := Real.exp_pos ((((-m : ℤ)) : ℝ) / Sc)
    have hH : (0 : ℝ) < (expPosHi (-m) : ℝ) / Sc := lt_of_lt_of_le hE hup
    have hH' : (0 : ℤ) < expPosHi (-m) := by
      have : (0 : ℝ) < expPosHi (-m) := (div_pos_iff_of_pos_right hS).mp hH
      exact_mod_cast this
    have e : Real.exp ((m : ℝ) / Sc) = (Real.exp ((((-m : ℤ)) : ℝ) / Sc))⁻¹ := by
      rw [← Real.exp_neg]; congr 1; push_cast; ring
    rw [e]
    calc ((fdiv (Sc * Sc) (expPosHi (-m)) : ℤ) : ℝ) / Sc
        ≤ ((Sc * Sc : ℤ) : ℝ) / (expPosHi (-m) : ℝ) / Sc :=
          div_le_div_of_nonneg_right (fdiv_le_div _ hH') hS.le
      _ = ((expPosHi (-m) : ℝ) / Sc)⁻¹ := by push_cast; field_simp
      _ ≤ _ := inv_anti₀ hE hup

theorem le_expHiM {m : ℤ} (hm1 : m ≤ Wc) : Real.exp ((m : ℝ) / Sc) ≤ (expHiM m : ℝ) / Sc := by
  have hS := Sc_posR
  unfold expHiM
  split_ifs with h
  · exact le_expPosHi h hm1
  · push Not at h
    have hpos : 0 ≤ -m := by omega
    have hlo := expPosLo_le hpos
    have hge := expPosLo_ge hpos
    have hL' : (0 : ℤ) < expPosLo (-m) := lt_of_lt_of_le Sc_pos hge
    have hL : (0 : ℝ) < (expPosLo (-m) : ℝ) / Sc := div_pos (by exact_mod_cast hL') hS
    have e : Real.exp ((m : ℝ) / Sc) = (Real.exp ((((-m : ℤ)) : ℝ) / Sc))⁻¹ := by
      rw [← Real.exp_neg]; congr 1; push_cast; ring
    rw [e]
    calc (Real.exp ((((-m : ℤ)) : ℝ) / Sc))⁻¹ ≤ ((expPosLo (-m) : ℝ) / Sc)⁻¹ := inv_anti₀ hL hlo
      _ = ((Sc * Sc : ℤ) : ℝ) / (expPosLo (-m) : ℝ) / Sc := by push_cast; field_simp
      _ ≤ _ := div_le_div_of_nonneg_right (div_le_cdiv _ hL') hS.le

/-- `exp` of an interval (flag cleared unless `-2^8 ≤ lo` and `hi ≤ 2^8`). -/
def Iv.exp (a : Iv) : Iv := ⟨expLoM a.lo, expHiM a.hi, a.ok && decide (-Wc ≤ a.lo) && decide (a.hi ≤ Wc)⟩

theorem mem_exp {x : ℝ} {a : Iv} (hx : Mem x a) : Mem (Real.exp x) a.exp := by
  intro h
  simp only [Iv.exp, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨ha, hlo⟩, hhi⟩ := h
  obtain ⟨h1, h2⟩ := hx ha
  exact ⟨le_trans (expLoM_le hlo) (Real.exp_le_exp.mpr h1), le_trans (Real.exp_le_exp.mpr h2) (le_expHiM hhi)⟩

/-! ## Square roots, by checked integer squares -/

/-- Newton's iteration for the integer square root (any result is checked where it is used). -/
def isqrtAux : ℕ → ℕ → ℕ → ℕ
  | 0, _, x => x
  | f + 1, n, x => if (x + n / x) / 2 < x then isqrtAux f n ((x + n / x) / 2) else x

/-- Candidate integer square root of `n`. -/
def isqrt (n : ℕ) : ℕ := isqrtAux 600 n n

/-- `√` of an interval with nonnegative lower end; the two ends are checked squares. -/
def Iv.sqrt (a : Iv) : Iv :=
  let r1 : ℤ := (isqrt (a.lo * Sc).toNat : ℤ)
  let r2 : ℤ := (isqrt (a.hi * Sc).toNat : ℤ) + 1
  ⟨r1, r2, a.ok && decide (0 ≤ a.lo) && decide (r1 * r1 ≤ a.lo * Sc) && decide (a.hi * Sc ≤ r2 * r2)⟩

theorem mem_sqrt {x : ℝ} {a : Iv} (hx : Mem x a) : Mem (Real.sqrt x) a.sqrt := by
  intro h
  simp only [Iv.sqrt, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  obtain ⟨⟨⟨ha, hal⟩, h1⟩, h2⟩ := h
  obtain ⟨hx1, hx2⟩ := hx ha
  have hS := Sc_posR
  set r1 : ℤ := (isqrt (a.lo * Sc).toNat : ℤ)
  set r2 : ℤ := (isqrt (a.hi * Sc).toNat : ℤ) + 1
  have hr1 : (0 : ℝ) ≤ r1 := by positivity
  have hr2 : (0 : ℝ) ≤ r2 := by positivity
  have h1' : (r1 : ℝ) * r1 ≤ a.lo * Sc := by exact_mod_cast h1
  have h2' : (a.hi : ℝ) * Sc ≤ r2 * r2 := by exact_mod_cast h2
  have hal' : (0 : ℝ) ≤ (a.lo : ℝ) / Sc := div_nonneg (by exact_mod_cast hal) hS.le
  constructor
  · calc (r1 : ℝ) / Sc ≤ Real.sqrt ((a.lo : ℝ) / Sc) := by
          rw [Real.le_sqrt (div_nonneg hr1 hS.le) hal']
          rw [div_pow, div_le_div_iff₀ (by positivity) hS]
          nlinarith
      _ ≤ Real.sqrt x := Real.sqrt_le_sqrt hx1
  · calc Real.sqrt x ≤ Real.sqrt ((a.hi : ℝ) / Sc) := Real.sqrt_le_sqrt hx2
      _ ≤ (r2 : ℝ) / Sc := by
          rw [Real.sqrt_le_left (div_nonneg hr2 hS.le)]
          rw [div_pow, div_le_div_iff₀ hS (by positivity)]
          nlinarith

/-! ## `-log (1 - x)` by its series -/

/-- Lower partial sum of `∑_{k<N} u^(k+1)/(k+1)`, `u = m/Sc`; `P ≈ u^(i+1)` (rounded down). -/
def lgLoAux (m : ℤ) : ℕ → ℕ → ℤ → ℤ → ℤ
  | 0, _, _, acc => acc
  | j + 1, i, P, acc => lgLoAux m j (i + 1) (fdiv (P * m) Sc) (acc + fdiv P (i + 1))

/-- Upper partial sum (rounded up). -/
def lgHiAux (m : ℤ) : ℕ → ℕ → ℤ → ℤ → ℤ
  | 0, _, _, acc => acc
  | j + 1, i, P, acc => lgHiAux m j (i + 1) (cdiv (P * m) Sc) (acc + cdiv P (i + 1))

/-- Upper end of `u^(i+1+j)` at scale `Sc`, from `P ≥ u^(i+1)`. -/
def powHi (m : ℤ) : ℕ → ℤ → ℤ
  | 0, P => P
  | j + 1, P => powHi m j (cdiv (P * m) Sc)

/-- Upper end of the remainder `u^(N+1)/(1 - u)`. -/
def lgErr (m : ℤ) (N : ℕ) : ℤ := cdiv (powHi m N m * Sc) (Sc - m)

/-- Lower end of `-log (1 - m/Sc)`. -/
def log1mLo (m : ℤ) (N : ℕ) : ℤ := lgLoAux m N 0 m 0 - lgErr m N

/-- Upper end of `-log (1 - m/Sc)`. -/
def log1mHi (m : ℤ) (N : ℕ) : ℤ := lgHiAux m N 0 m 0 + lgErr m N

theorem lgLoAux_le {m : ℤ} (hm : 0 ≤ m) :
    ∀ (j i : ℕ) (P acc : ℤ), 0 ≤ P →
      (P : ℝ) / Sc ≤ ((m : ℝ) / Sc) ^ (i + 1) →
      (acc : ℝ) / Sc ≤ ∑ k ∈ Finset.range i, ((m : ℝ) / Sc) ^ (k + 1) / ((k : ℝ) + 1) →
      (lgLoAux m j i P acc : ℝ) / Sc ≤ ∑ k ∈ Finset.range (i + j), ((m : ℝ) / Sc) ^ (k + 1) / ((k : ℝ) + 1) := by
  intro j
  induction j with
  | zero => intro i P acc _ _ hacc; simpa [lgLoAux] using hacc
  | succ j ih =>
    intro i P acc hP hPle hacc
    simp only [lgLoAux]
    have hS := Sc_posR
    have hi1 : (0 : ℤ) < (i : ℤ) + 1 := by omega
    have hu0 : (0 : ℝ) ≤ (m : ℝ) / Sc := div_nonneg (by exact_mod_cast hm) hS.le
    rw [show i + (j + 1) = i + 1 + j by omega]
    apply ih
    · exact fdiv_nonneg (mul_nonneg hP hm) Sc_pos
    · calc ((fdiv (P * m) Sc : ℤ) : ℝ) / Sc ≤ ((P * m : ℤ) : ℝ) / Sc / Sc :=
            div_le_div_of_nonneg_right (fdiv_le_div _ Sc_pos) hS.le
        _ = (P : ℝ) / Sc * ((m : ℝ) / Sc) := by push_cast; ring
        _ ≤ ((m : ℝ) / Sc) ^ (i + 1) * ((m : ℝ) / Sc) := by gcongr
        _ = ((m : ℝ) / Sc) ^ (i + 1 + 1) := by ring
    · rw [Finset.sum_range_succ]
      have : ((fdiv P ((i : ℤ) + 1) : ℤ) : ℝ) / Sc ≤ ((m : ℝ) / Sc) ^ (i + 1) / ((i : ℝ) + 1) := by
        calc ((fdiv P ((i : ℤ) + 1) : ℤ) : ℝ) / Sc ≤ (P : ℝ) / (((i : ℤ) + 1 : ℤ) : ℝ) / Sc :=
              div_le_div_of_nonneg_right (fdiv_le_div _ hi1) hS.le
          _ = (P : ℝ) / Sc / ((i : ℝ) + 1) := by push_cast; ring
          _ ≤ _ := by gcongr
      push_cast
      rw [add_div]
      exact add_le_add hacc this

theorem le_lgHiAux {m : ℤ} (hm : 0 ≤ m) :
    ∀ (j i : ℕ) (P acc : ℤ),
      ((m : ℝ) / Sc) ^ (i + 1) ≤ (P : ℝ) / Sc →
      ∑ k ∈ Finset.range i, ((m : ℝ) / Sc) ^ (k + 1) / ((k : ℝ) + 1) ≤ (acc : ℝ) / Sc →
      ∑ k ∈ Finset.range (i + j), ((m : ℝ) / Sc) ^ (k + 1) / ((k : ℝ) + 1) ≤ (lgHiAux m j i P acc : ℝ) / Sc := by
  intro j
  induction j with
  | zero => intro i P acc _ hacc; simpa [lgHiAux] using hacc
  | succ j ih =>
    intro i P acc hPle hacc
    simp only [lgHiAux]
    have hS := Sc_posR
    have hi1 : (0 : ℤ) < (i : ℤ) + 1 := by omega
    have hu0 : (0 : ℝ) ≤ (m : ℝ) / Sc := div_nonneg (by exact_mod_cast hm) hS.le
    rw [show i + (j + 1) = i + 1 + j by omega]
    apply ih
    · calc ((m : ℝ) / Sc) ^ (i + 1 + 1) = ((m : ℝ) / Sc) ^ (i + 1) * ((m : ℝ) / Sc) := by ring
        _ ≤ (P : ℝ) / Sc * ((m : ℝ) / Sc) := by gcongr
        _ = ((P * m : ℤ) : ℝ) / Sc / Sc := by push_cast; ring
        _ ≤ _ := div_le_div_of_nonneg_right (div_le_cdiv _ Sc_pos) hS.le
    · rw [Finset.sum_range_succ]
      have : ((m : ℝ) / Sc) ^ (i + 1) / ((i : ℝ) + 1) ≤ ((cdiv P ((i : ℤ) + 1) : ℤ) : ℝ) / Sc := by
        calc ((m : ℝ) / Sc) ^ (i + 1) / ((i : ℝ) + 1) ≤ (P : ℝ) / Sc / ((i : ℝ) + 1) := by gcongr
          _ = (P : ℝ) / (((i : ℤ) + 1 : ℤ) : ℝ) / Sc := by push_cast; ring
          _ ≤ _ := div_le_div_of_nonneg_right (div_le_cdiv _ hi1) hS.le
      push_cast
      rw [add_div]
      exact add_le_add hacc this

theorem le_powHi {m : ℤ} (hm : 0 ≤ m) : ∀ (j i : ℕ) (P : ℤ), ((m : ℝ) / Sc) ^ (i + 1) ≤ (P : ℝ) / Sc →
    ((m : ℝ) / Sc) ^ (i + 1 + j) ≤ (powHi m j P : ℝ) / Sc := by
  intro j
  induction j with
  | zero => intro i P h; simpa [powHi] using h
  | succ j ih =>
    intro i P h
    simp only [powHi]
    have hS := Sc_posR
    have hu0 : (0 : ℝ) ≤ (m : ℝ) / Sc := div_nonneg (by exact_mod_cast hm) hS.le
    rw [show i + 1 + (j + 1) = i + 1 + 1 + j by omega]
    apply ih (i + 1)
    calc ((m : ℝ) / Sc) ^ (i + 1 + 1) = ((m : ℝ) / Sc) ^ (i + 1) * ((m : ℝ) / Sc) := by ring
      _ ≤ (P : ℝ) / Sc * ((m : ℝ) / Sc) := by gcongr
      _ = ((P * m : ℤ) : ℝ) / Sc / Sc := by push_cast; ring
      _ ≤ _ := div_le_div_of_nonneg_right (div_le_cdiv _ Sc_pos) hS.le

theorem lgErr_ge {m : ℤ} (hm : 0 ≤ m) (hm1 : m < Sc) (N : ℕ) :
    ((m : ℝ) / Sc) ^ (N + 1) / (1 - (m : ℝ) / Sc) ≤ (lgErr m N : ℝ) / Sc := by
  have hS := Sc_posR
  have hd : (0 : ℤ) < Sc - m := by omega
  have hd' : (0 : ℝ) < (Sc : ℝ) - m := by exact_mod_cast hd
  have hp := le_powHi hm N 0 m (by simp)
  rw [show 0 + 1 + N = N + 1 by omega] at hp
  have e : 1 - (m : ℝ) / Sc = ((Sc : ℝ) - m) / Sc := by field_simp
  rw [e]
  calc ((m : ℝ) / Sc) ^ (N + 1) / (((Sc : ℝ) - m) / Sc)
      ≤ (powHi m N m : ℝ) / Sc / (((Sc : ℝ) - m) / Sc) := by gcongr
    _ = ((powHi m N m * Sc : ℤ) : ℝ) / ((Sc - m : ℤ) : ℝ) / Sc := by push_cast; field_simp
    _ ≤ _ := div_le_div_of_nonneg_right (div_le_cdiv _ hd) hS.le

theorem log1m_bounds {m : ℤ} (hm : 0 ≤ m) (hm1 : m < Sc) (N : ℕ) :
    (log1mLo m N : ℝ) / Sc ≤ -Real.log (1 - (m : ℝ) / Sc) ∧
      -Real.log (1 - (m : ℝ) / Sc) ≤ (log1mHi m N : ℝ) / Sc := by
  have hS := Sc_posR
  have hu0 : (0 : ℝ) ≤ (m : ℝ) / Sc := div_nonneg (by exact_mod_cast hm) hS.le
  have hu1 : (m : ℝ) / Sc < 1 := by
    rw [div_lt_one hS]
    exact_mod_cast hm1
  have habs : |(m : ℝ) / Sc| = (m : ℝ) / Sc := abs_of_nonneg hu0
  have hser := Real.abs_log_sub_add_sum_range_le (show |(m : ℝ) / Sc| < 1 by rw [habs]; exact hu1) N
  rw [habs] at hser
  have herr := lgErr_ge hm hm1 N
  have hlo := lgLoAux_le hm N 0 m 0 hm (by simp) (by simp)
  have hhi := le_lgHiAux hm N 0 m 0 (by simp) (by simp)
  simp only [Nat.zero_add] at hlo hhi
  have h1 := (abs_le.mp hser).1
  have h2 := (abs_le.mp hser).2
  unfold log1mLo log1mHi
  push_cast
  rw [sub_div, add_div]
  constructor <;> linarith

/-- `-log (1 - x)` of an interval inside `[0, 1)`, with `N` series terms. -/
def Iv.log1m (N : ℕ) (a : Iv) : Iv :=
  ⟨log1mLo a.lo N, log1mHi a.hi N, a.ok && decide (0 ≤ a.lo) && decide (a.hi < Sc)⟩

theorem mem_log1m (N : ℕ) {x : ℝ} {a : Iv} (hx : Mem x a) : Mem (-Real.log (1 - x)) (a.log1m N) := by
  intro h
  simp only [Iv.log1m, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨ha, hlo⟩, hhi⟩ := h
  obtain ⟨h1, h2⟩ := hx ha
  have hS := Sc_posR
  have hlh : a.lo ≤ a.hi := by
    have : (a.lo : ℝ) / Sc ≤ (a.hi : ℝ) / Sc := le_trans h1 h2
    have := (div_le_div_iff_of_pos_right hS).mp this
    exact_mod_cast this
  have hb1 := log1m_bounds hlo (by omega) N
  have hb2 := log1m_bounds (le_trans hlo hlh) hhi N
  have hu1 : (a.hi : ℝ) / Sc < 1 := by
    rw [div_lt_one hS]
    exact_mod_cast hhi
  have hx1 : 0 < 1 - x := by linarith
  constructor
  · refine le_trans hb1.1 ?_
    have : Real.log (1 - x) ≤ Real.log (1 - (a.lo : ℝ) / Sc) := Real.log_le_log hx1 (by linarith)
    linarith
  · refine le_trans ?_ hb2.2
    have : Real.log (1 - (a.hi : ℝ) / Sc) ≤ Real.log (1 - x) := Real.log_le_log (by linarith) (by linarith)
    linarith

/-! ## Constants -/

/-- `log 2 = -log (1 - 1/2)`. -/
def log2I : Iv := (ofFrac 1 2).log1m 110

/-- `log 3 = log 2 - log (1 - 1/3)`. -/
def log3I : Iv := log2I.add ((ofFrac 1 3).log1m 80)

/-- `log 5 = 2 log 2 - log (1 - 1/5)`. -/
def log5I : Iv := (log2I.add log2I).add ((ofFrac 1 5).log1m 60)

theorem mem_log2 : Mem (Real.log 2) log2I := by
  have h := mem_log1m 110 (mem_ofFrac 1 2)
  have e : -Real.log (1 - ((1 : ℤ) : ℝ) / ((2 : ℤ) : ℝ)) = Real.log 2 := by
    rw [show (1 : ℝ) - ((1 : ℤ) : ℝ) / ((2 : ℤ) : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv, neg_neg]
  rw [e] at h
  exact h

theorem mem_log3 : Mem (Real.log 3) log3I := by
  have h := mem_log1m 80 (mem_ofFrac 1 3)
  have e : -Real.log (1 - ((1 : ℤ) : ℝ) / ((3 : ℤ) : ℝ)) = Real.log 3 - Real.log 2 := by
    rw [show (1 : ℝ) - ((1 : ℤ) : ℝ) / ((3 : ℤ) : ℝ) = 2 / 3 by norm_num,
      Real.log_div (by norm_num) (by norm_num)]
    ring
  rw [e] at h
  have := mem_add mem_log2 h
  rw [show Real.log 2 + (Real.log 3 - Real.log 2) = Real.log 3 by ring] at this
  exact this

theorem mem_log5 : Mem (Real.log 5) log5I := by
  have h := mem_log1m 60 (mem_ofFrac 1 5)
  have e : -Real.log (1 - ((1 : ℤ) : ℝ) / ((5 : ℤ) : ℝ)) = Real.log 5 - 2 * Real.log 2 := by
    rw [show (1 : ℝ) - ((1 : ℤ) : ℝ) / ((5 : ℤ) : ℝ) = 4 / 5 by norm_num,
      Real.log_div (by norm_num) (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    push_cast
    ring
  rw [e] at h
  have := mem_add (mem_add mem_log2 mem_log2) h
  rw [show Real.log 2 + Real.log 2 + (Real.log 5 - 2 * Real.log 2) = Real.log 5 by ring] at this
  exact this

end HIST1.H8
