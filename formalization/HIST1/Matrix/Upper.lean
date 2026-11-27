import HIST1.Matrix.Points
import HIST1.Matrix.Leibniz
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# HIST1.Matrix.Upper: H6, the upper bound for `log D` (proof §6.2, (U))

For `q ≡ 3 (mod 4)`, `q ≥ 11`, `p ≥ 40` and `p > 4 √q`, with the points of proof §6.1 and `S = ⌊p/40⌋`:

  `log D / (S p²) ≤ (log p)/2 + (log q)/4 - log 2 + δ_B(p) + (log p)/40 + 4 (log p)/p`,  `δ_B(p) = √(2 √q / p)`   (U)

(van Dijk, hexagon 2610.00568v1, p. 2, (4) and his Leibniz bound; his `0.001` is `δ_B` and his `10⁻⁶` is `4 log p / p`).

Route (proof §6.2). Every entry has `|(r)_j z_i^(r-j) z̄_i^s| ≤ p^j B^(r+s-j) = B^(r+s) (p/B)^j`, so the Leibniz bound with
row weight `B^(r+s)` and column weight `(p/B)^j` gives `|Δ| ≤ (pS)! B^(∑(r+s)) (p/B)^(∑ j)`, and with
`∑ (r + s) = S p(p-1)/2 + p S(S-1)/2`, `∑ j = p S(S-1)/2`:

  `log D = 2 log |Δ| ≤ 2 log (pS)! + p S (S-1) log p + p S (p-1) log B`.

Then `log (pS)! ≤ pS log (pS) ≤ 2 pS log p`, `(S-1)/p ≤ 1/40`, `(p-1)/p log B ≤ log B` (`log B > 0`) and (H6.1)
`log B ≤ (log p)/2 + (log q)/4 - log 2 + 1/m₀` with `1/m₀ = δ_B(p)`. The hypothesis `p` prime is not needed here.
-/

set_option autoImplicit false

open QuadraticAlgebra

namespace HIST1.VD

/-- `∑_{i < n} i = n (n - 1)/2`. -/
theorem sum_fin_cast (n : ℕ) : ∑ i : Fin n, ((i : ℕ) : ℝ) = n * (n - 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, ih]
    push_cast; ring

/-- `∑_{r < p, s < S} (r + s) = S p(p-1)/2 + p S(S-1)/2` (proof §6.2: every row once). -/
theorem sum_rows (p S : ℕ) :
    ∑ x : Fin p × Fin S, (((x.1 : ℕ) : ℝ) + ((x.2 : ℕ) : ℝ)) =
      S * (p * (p - 1) / 2) + p * (S * (S - 1) / 2) := by
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum, sum_fin_cast]

/-- `∑_{i < p, j < S} j = p S(S-1)/2` (proof §6.2: every column once). -/
theorem sum_cols (p S : ℕ) :
    ∑ x : Fin p × Fin S, ((x.2 : ℕ) : ℝ) = p * (S * (S - 1) / 2) := by
  rw [Fintype.sum_prod_type]
  simp only [sum_fin_cast, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- **Entry bound** (proof §6.2): `|(r)_j z^(r-j) z̄^s| ≤ B^(r+s) (p/B)^j` when `|z_i| ≤ B`, `B > 0` and `r < p`. -/
theorem norm_emb_entry_le {c : ℕ} (hc : 1 ≤ c) {p S : ℕ} (z : Fin p → ELEM.OK c) {B : ℝ}
    (hB : 0 < B) (hz : ∀ i, ‖emb c hc (z i)‖ ≤ B) (rs ij : Fin p × Fin S) :
    ‖emb c hc (vdMatrix p S z rs ij)‖ ≤ B ^ ((rs.1 : ℕ) + (rs.2 : ℕ)) * ((p : ℝ) / B) ^ (ij.2 : ℕ) := by
  simp only [vdMatrix, map_mul, map_pow, map_natCast, norm_mul, norm_pow, Complex.norm_natCast,
    norm_emb_star]
  have hzi := hz ij.1
  have hn0 := norm_nonneg (emb c hc (z ij.1))
  have hr := rs.1.isLt
  by_cases hjr : (ij.2 : ℕ) ≤ rs.1
  · have hdf : (((rs.1 : ℕ).descFactorial ij.2 : ℕ) : ℝ) ≤ (p : ℝ) ^ (ij.2 : ℕ) := by
      exact_mod_cast (Nat.descFactorial_le_pow _ _).trans (Nat.pow_le_pow_left hr.le _)
    calc _ ≤ (p : ℝ) ^ (ij.2 : ℕ) * B ^ ((rs.1 : ℕ) - ij.2) * B ^ (rs.2 : ℕ) := by gcongr
      _ = _ := by
        rw [div_pow, show (rs.1 : ℕ) + rs.2 = ((rs.1 : ℕ) - ij.2) + rs.2 + ij.2 by omega,
          pow_add, pow_add]
        field_simp
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega), Nat.cast_zero, zero_mul, zero_mul]
    positivity

/-- **The Leibniz bound in logarithms** (proof §6.2): `log D ≤ 2 log (pS)! + p S (S-1) log p + p S (p-1) log B`. -/
theorem log_D_le_leibniz {q p : ℕ} (hq : q % 4 = 3) (h11 : 11 ≤ q) (h40 : 40 ≤ p)
    (hp : 4 * Real.sqrt q < p) :
    Real.log (D q p) ≤ 2 * Real.log ((p * Sof p).factorial) +
      p * Sof p * ((Sof p : ℝ) - 1) * Real.log p + p * Sof p * ((p : ℝ) - 1) * Real.log (Bof q p) := by
  set S := Sof p with hSdef
  set B := Bof q p with hBdef
  have hc := one_le_cq hq
  have hB1 : 1 < B := one_lt_Bof h11 hp
  have hB0 : 0 < B := by linarith
  have hS1 : 1 ≤ S := by rw [hSdef, Sof]; omega
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (by omega : 1 ≤ p)
  have hS1r : (1 : ℝ) ≤ S := by exact_mod_cast hS1
  have hlB : 0 ≤ Real.log B := Real.log_nonneg hB1.le
  have hlp : 0 ≤ Real.log p := Real.log_nonneg hp1
  have hF : 0 ≤ Real.log ((p * S).factorial : ℝ) := Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero _))
  -- `D = |Δ|²`
  have hD : (D q p : ℝ) = ‖emb (ELEM.cq q) hc (Delta q p)‖ ^ 2 := by
    rw [norm_emb_sq]; rfl
  -- the Leibniz bound
  set A := (vdMatrix p S (points q p)).map (emb (ELEM.cq q) hc) with hA
  have hdet : emb (ELEM.cq q) hc (Delta q p) = A.det := by
    rw [Delta, vdDelta, AlgHom.map_det, AlgHom.mapMatrix_apply]
  have hbound := norm_det_le_factorial_mul_prod_mul_prod A
    (fun rs => B ^ ((rs.1 : ℕ) + (rs.2 : ℕ))) (fun ij => ((p : ℝ) / B) ^ (ij.2 : ℕ))
    (fun rs ij => norm_emb_entry_le hc (points q p) hB0 (norm_emb_points_le hq h11 hp) rs ij)
  rw [← hdet, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hbound
  set X := ((p * S).factorial : ℝ) * (∏ rs : Fin p × Fin S, B ^ ((rs.1 : ℕ) + (rs.2 : ℕ))) *
    ∏ ij : Fin p × Fin S, ((p : ℝ) / B) ^ (ij.2 : ℕ) with hX
  have hpB : 0 < (p : ℝ) / B := div_pos (by linarith) hB0
  have hlogX : Real.log X = Real.log ((p * S).factorial : ℝ) +
      Real.log B * (S * (p * (p - 1) / 2) + p * (S * (S - 1) / 2)) +
      (Real.log p - Real.log B) * (p * (S * (S - 1) / 2)) := by
    rw [hX, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_prod (fun _ _ => by positivity), Real.log_prod (fun _ _ => by positivity)]
    simp only [Real.log_pow, Real.log_div (by linarith : (p : ℝ) ≠ 0) hB0.ne']
    rw [← sum_rows, ← sum_cols, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · congr 1
      refine Finset.sum_congr rfl fun x _ => ?_
      push_cast; ring
    · refine Finset.sum_congr rfl fun x _ => ?_
      ring
  have hS0 : (0 : ℝ) ≤ S - 1 := by linarith
  have hp0 : (0 : ℝ) ≤ p - 1 := by linarith
  have hR1 : 0 ≤ p * S * ((S : ℝ) - 1) * Real.log p := mul_nonneg (mul_nonneg (by positivity) hS0) hlp
  have hR2 : 0 ≤ p * S * ((p : ℝ) - 1) * Real.log B := mul_nonneg (mul_nonneg (by positivity) hp0) hlB
  rcases eq_or_lt_of_le (norm_nonneg (emb (ELEM.cq q) hc (Delta q p))) with h0 | hpos
  · have hl : Real.log (D q p) = 0 := by rw [hD, ← h0]; simp
    rw [hl]
    linarith
  · have hle : Real.log (D q p) ≤ 2 * Real.log X := by
      rw [hD, Real.log_pow]
      push_cast
      have := Real.log_le_log hpos hbound
      linarith
    rw [hlogX] at hle
    linarith

/-- **(H6.1)** `log B ≤ (log p)/2 + (log q)/4 - log 2 + δ_B(p)`, `δ_B(p) = 1/m₀ = √(2 √q / p)` (proof §6.1). -/
theorem log_Bof_le {q p : ℕ} (h11 : 11 ≤ q) (hp : 4 * Real.sqrt q < p) :
    Real.log (Bof q p) ≤ Real.log p / 2 + Real.log q / 4 - Real.log 2 +
      Real.sqrt (2 * Real.sqrt q / p) := by
  have hu3 : (3 : ℝ) ≤ Real.sqrt q := three_le_sqrt h11
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hp0 : (0 : ℝ) < p := by linarith
  have hm0 : 1 ≤ m0 q p := one_le_m0 h11 hp
  have hm1 : (1 : ℝ) ≤ mOf q p := one_le_m h11 hp
  have hmm : (mOf q p : ℝ) < m0 q p + 1 := m_lt_m0_add_one
  -- log B = log m + (log q - log 2)/2
  have hB : Real.log (Bof q p) = Real.log (mOf q p) + (Real.log q - Real.log 2) / 2 := by
    rw [Bof, Real.log_mul (by positivity) (by positivity), Real.log_sqrt (by positivity),
      Real.log_div hq0.ne' (by norm_num)]
  -- log m ≤ log m₀ + 1/m₀
  have hlm : Real.log (mOf q p) ≤ Real.log (m0 q p) + 1 / m0 q p := by
    have h1 : Real.log (mOf q p) ≤ Real.log (m0 q p + 1) := Real.log_le_log (by linarith) hmm.le
    have h2 : Real.log ((m0 q p + 1) / m0 q p) ≤ (m0 q p + 1) / m0 q p - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    rw [Real.log_div (by positivity) (by positivity)] at h2
    have h3 : (m0 q p + 1) / m0 q p - 1 = 1 / m0 q p := by field_simp; ring
    linarith
  -- log m₀ = (log p - log 2 - (log q)/2)/2
  have hl0 : Real.log (m0 q p) = (Real.log p - Real.log 2 - Real.log q / 2) / 2 := by
    rw [m0, Real.log_sqrt (by positivity), Real.log_div hp0.ne' (by positivity),
      Real.log_mul (by norm_num) (by positivity), Real.log_sqrt hq0.le]
    ring
  -- 1/m₀ = √(2 √q / p)
  have hd : 1 / m0 q p = Real.sqrt (2 * Real.sqrt q / p) := by
    rw [m0, one_div, ← Real.sqrt_inv, inv_div]
  rw [hB, ← hd]
  linarith

/-- **H6, (U)** (proof §6.2): for `q ≡ 3 (mod 4)`, `q ≥ 11`, `p ≥ 40` and `p > 4 √q`, with the points of proof §6.1 and
`S = ⌊p/40⌋`,
`log D / (S p²) ≤ (log p)/2 + (log q)/4 - log 2 + √(2 √q / p) + (log p)/40 + 4 (log p)/p`. -/
theorem log_D_div_le {q p : ℕ} (hq : q % 4 = 3) (h11 : 11 ≤ q) (h40 : 40 ≤ p)
    (hp : 4 * Real.sqrt q < p) :
    Real.log (D q p) / (Sof p * (p : ℝ) ^ 2) ≤
      Real.log p / 2 + Real.log q / 4 - Real.log 2 + Real.sqrt (2 * Real.sqrt q / p) +
        Real.log p / 40 + 4 * Real.log p / p := by
  have hmain := log_D_le_leibniz hq h11 h40 hp
  have hB := log_Bof_le h11 hp
  set S := Sof p with hSdef
  set L := Real.log p with hL
  have hS1 : 1 ≤ S := by rw [hSdef, Sof]; omega
  have hS40 : 40 * S ≤ p := by rw [hSdef, Sof]; omega
  have hSp : S ≤ p := by omega
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have hS0 : (0 : ℝ) < S := by exact_mod_cast hS1
  have hS40r : 40 * (S : ℝ) ≤ p := by exact_mod_cast hS40
  have hL0 : 0 ≤ L := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p))
  have hlB : 0 ≤ Real.log (Bof q p) := Real.log_nonneg (one_lt_Bof h11 hp).le
  -- log (pS)! ≤ pS log (pS) ≤ 2 pS L
  have hF : Real.log ((p * S).factorial : ℝ) ≤ (p * S : ℝ) * (2 * L) := by
    have hpS : 0 < p * S := Nat.mul_pos (by omega) (by omega)
    have h1 : ((p * S).factorial : ℝ) ≤ ((p * S : ℕ) : ℝ) ^ (p * S) := by
      exact_mod_cast Nat.factorial_le_pow (p * S)
    have h2 : Real.log ((p * S).factorial : ℝ) ≤ (p * S : ℕ) * Real.log (p * S : ℕ) := by
      rw [← Real.log_pow]
      exact Real.log_le_log (by exact_mod_cast Nat.factorial_pos _) h1
    have h3 : Real.log (p * S : ℕ) ≤ 2 * L := by
      rw [hL, show 2 * Real.log (p : ℝ) = Real.log ((p : ℝ) ^ 2) by rw [Real.log_pow]; push_cast; ring]
      refine Real.log_le_log (by exact_mod_cast hpS) ?_
      push_cast
      have : (S : ℝ) ≤ p := by exact_mod_cast hSp
      nlinarith
    have h4 : (0 : ℝ) ≤ (p * S : ℕ) := Nat.cast_nonneg _
    calc _ ≤ _ := h2
      _ ≤ ((p * S : ℕ) : ℝ) * (2 * L) := mul_le_mul_of_nonneg_left h3 h4
      _ = _ := by push_cast; ring
  rw [div_le_iff₀ (by positivity)]
  set R := Real.log p / 2 + Real.log q / 4 - Real.log 2 + Real.sqrt (2 * Real.sqrt q / p) with hR
  have e1 : (p : ℝ) * S * ((S : ℝ) - 1) * L ≤ L / 40 * (S * (p : ℝ) ^ 2) := by
    have : (p : ℝ) * S * ((S : ℝ) - 1) ≤ (S * (p : ℝ) ^ 2) / 40 := by
      have a1 : (p : ℝ) * S * ((S : ℝ) - 1) ≤ (p * S) * S := by nlinarith
      have a2 : ((p : ℝ) * S) * (40 * S) ≤ (p * S) * p := mul_le_mul_of_nonneg_left hS40r (by positivity)
      nlinarith
    nlinarith
  have e2 : (p : ℝ) * S * ((p : ℝ) - 1) * Real.log (Bof q p) ≤ R * (S * (p : ℝ) ^ 2) := by
    have h1 : (p : ℝ) * S * ((p : ℝ) - 1) ≤ S * (p : ℝ) ^ 2 := by nlinarith
    have h2 : (p : ℝ) * S * ((p : ℝ) - 1) * Real.log (Bof q p) ≤ S * (p : ℝ) ^ 2 * Real.log (Bof q p) :=
      mul_le_mul_of_nonneg_right h1 hlB
    have h3 : S * (p : ℝ) ^ 2 * Real.log (Bof q p) ≤ S * (p : ℝ) ^ 2 * R :=
      mul_le_mul_of_nonneg_left hB (by positivity)
    linarith
  have e3 : 2 * Real.log ((p * S).factorial : ℝ) ≤ 4 * L / p * (S * (p : ℝ) ^ 2) := by
    have : 4 * L / p * (S * (p : ℝ) ^ 2) = 4 * ((p * S : ℝ) * L) := by field_simp
    rw [this]; linarith
  have e4 : (R + L / 40 + 4 * L / p) * (S * (p : ℝ) ^ 2) =
      R * (S * (p : ℝ) ^ 2) + L / 40 * (S * (p : ℝ) ^ 2) + 4 * L / p * (S * (p : ℝ) ^ 2) := by ring
  rw [e4]
  linarith

end HIST1.VD
