import HIST1.Factorial
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# HIST1.H7.RowWeight: the row weights E_l and the row-weight lemma (proof v3.2, 7.1 closed form and 7.2)

Transcribes the closed form of `E_l` in section 7.1 and section 7.2 of the HIST-1 proof (proof v3.2, md5 eeb7fdaf).
The row-weight lemma is van Dijk's Lemma 1, part one (van Dijk, hexagon:2610.00568v1, Lemma 1), re-derived in the
proof; the Lean follows the proof's derivation.

* `HIST1.H7.E p S l = ∑_{r<p} ∑_{s<S} min(⌊r/l⌋, S - 1 - s)`, `HIST1.H7.T p l = ∑_{r<p} ⌊r/l⌋`,
  `HIST1.H7.V p l = ∑_{r<p} v_l(r!)` with the paper's `v_l(r!) = ∑_{j ≥ 1} ⌊r/l^j⌋` (7.1).
* `HIST1.H7.E_eq_sum`: `E_l = ∑_{k ≥ 1} (S - k)_+ (p - k l)_+` (7.1, "Closed form of E_l").
* `HIST1.H7.w a t = 1 / max(a, t) - min(a, t) / (3 max(a, t)²)` (7.2) and `0 ≤ t w(t) ≤ 1`.
* `HIST1.H7.lemma_1a`: `E_l ≥ (S l w_alpha(l) - 1) T_l` with `alpha = p / S` (7.2, Lemma 1a).
* `HIST1.H7.E_ge`: (H7.2), `E_l ≥ (S - 1) V_l - (S p² / 2) (1/(l-1) - w_alpha(l))` for every prime `l`.
* The Legendre bounds (i)-(iv) of 7.2 and (v), `∑_{r<p} log r! ≤ ∑_{l < p} V_l log l` (7.2 (v)).
-/

set_option autoImplicit false

open Finset

namespace HIST1

namespace H7

/-- `E_l = ∑_{r<p, s<S} min(⌊r/l⌋, S - 1 - s)` (proof 7.1). -/
def E (p S l : ℕ) : ℕ := ∑ r ∈ range p, ∑ s ∈ range S, min (r / l) (S - 1 - s)

/-- `T_l = ∑_{r<p} ⌊r/l⌋` (proof 7.1). -/
def T (p l : ℕ) : ℕ := ∑ r ∈ range p, r / l

/-- `V_l = ∑_{r<p} v_l(r!)` with `v_l(r!) = ∑_{j ≥ 1} ⌊r/l^j⌋` (proof 7.1). For `l ≥ 2` the terms with `j > r` are zero
(`l^j > r`), so the inner sum stops at `j = r`. -/
def V (p l : ℕ) : ℕ := ∑ r ∈ range p, ∑ j ∈ range r, r / l ^ (j + 1)

/-- `w_alpha(t) = 1/max(alpha, t) - min(alpha, t)/(3 max(alpha, t)²)` (proof 7.2). -/
noncomputable def w (a t : ℝ) : ℝ := 1 / max a t - min a t / (3 * max a t ^ 2)

/-! ## Closed forms -/

theorem card_filter_succ_le (f S : ℕ) : ((range S).filter (fun k => k + 1 ≤ f)).card = min f S := by
  have : (range S).filter (fun k => k + 1 ≤ f) = range (min f S) := by
    ext k
    simp only [mem_filter, mem_range]
    omega
  rw [this, card_range]

theorem sum_min_eq (f S : ℕ) :
    ∑ s ∈ range S, min f (S - 1 - s) = ∑ k ∈ range S, (S - (k + 1)) * (if k + 1 ≤ f then 1 else 0) := by
  induction S with
  | zero => simp
  | succ S ih =>
    rw [sum_range_succ', sum_range_succ]
    have h1 : ∑ s ∈ range S, min f (S + 1 - 1 - (s + 1)) = ∑ s ∈ range S, min f (S - 1 - s) :=
      sum_congr rfl fun s _ => by congr 1; omega
    have h2 : ∑ k ∈ range S, (S + 1 - (k + 1)) * (if k + 1 ≤ f then 1 else 0) =
        ∑ k ∈ range S, (S - (k + 1)) * (if k + 1 ≤ f then 1 else 0) +
          ∑ k ∈ range S, (if k + 1 ≤ f then 1 else 0) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun k hk => ?_
      rw [mem_range] at hk
      split_ifs <;> omega
    rw [h1, h2, ih, sum_boole, card_filter_succ_le]
    simp

theorem succ_mul_le_iff {l n k : ℕ} (hl : 0 < l) : (k + 1) * l ≤ n ↔ k + 1 ≤ n / l :=
  (Nat.le_div_iff_mul_le hl).symm

/-- `E_l = ∑_{k ≥ 1} (S - k)_+ (p - k l)_+` (proof 7.1), with `k = 1, ..., S` (the other terms vanish). -/
theorem E_eq_sum (p S l : ℕ) (hl : 0 < l) :
    E p S l = ∑ k ∈ range S, (S - (k + 1)) * (p - (k + 1) * l) := by
  induction p with
  | zero => simp [E]
  | succ p ih =>
    rw [E, sum_range_succ, ← E, ih, sum_min_eq, ← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [← mul_add]
    congr 1
    have := @succ_mul_le_iff l p k hl
    split_ifs with h <;> omega

theorem T_eq_sum (p l : ℕ) (hl : 0 < l) : T p l = ∑ k ∈ range p, (p - (k + 1) * l) := by
  induction p with
  | zero => simp [T]
  | succ p ih =>
    rw [T, sum_range_succ, ← T, ih, sum_range_succ]
    have hlast : p + 1 - (p + 1) * l = 0 := Nat.sub_eq_zero_of_le (Nat.le_mul_of_pos_right _ hl)
    have hsplit : ∑ k ∈ range p, (p + 1 - (k + 1) * l) =
        ∑ k ∈ range p, (p - (k + 1) * l) + ∑ k ∈ range p, (if k + 1 ≤ p / l then 1 else 0) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun k _ => ?_
      have := @succ_mul_le_iff l p k hl
      split_ifs with h <;> omega
    rw [hsplit, hlast, sum_boole, card_filter_succ_le, min_eq_left (Nat.div_le_self p l)]
    simp only [Nat.cast_id, add_zero]

/-- `E_l = ∑_{k < min(S, ⌊p/l⌋)} (S - (k+1)) (p - (k+1) l)` in `ℝ`, with no truncation left. -/
theorem E_cast (p S l : ℕ) (hl : 0 < l) :
    (E p S l : ℝ) = ∑ k ∈ range (min S (p / l)), ((S : ℝ) - (k + 1)) * ((p : ℝ) - (k + 1) * l) := by
  rw [E_eq_sum p S l hl]
  rw [← sum_subset (range_subset_range.2 (min_le_left S (p / l)))]
  · push_cast
    refine sum_congr rfl fun k hk => ?_
    rw [mem_range] at hk
    have h1 : k + 1 ≤ S := by omega
    have h2 : (k + 1) * l ≤ p := (succ_mul_le_iff hl).2 (by omega)
    rw [Nat.cast_sub h1, Nat.cast_sub h2]
    push_cast
    ring
  · intro k hk hk'
    rw [mem_range] at hk hk'
    have h2 : ¬ (k + 1) * l ≤ p := fun h => by have := (succ_mul_le_iff hl).1 h; omega
    rw [Nat.sub_eq_zero_of_le (by omega : p ≤ (k + 1) * l), mul_zero]

theorem T_cast (p l : ℕ) (hl : 0 < l) :
    (T p l : ℝ) = ∑ k ∈ range (p / l), ((p : ℝ) - (k + 1) * l) := by
  rw [T_eq_sum p l hl]
  rw [← sum_subset (range_subset_range.2 (Nat.div_le_self p l))]
  · push_cast
    refine sum_congr rfl fun k hk => ?_
    rw [mem_range] at hk
    have h2 : (k + 1) * l ≤ p := (succ_mul_le_iff hl).2 (by omega)
    rw [Nat.cast_sub h2]
    push_cast
    ring
  · intro k hk hk'
    rw [mem_range] at hk hk'
    have h2 : ¬ (k + 1) * l ≤ p := fun h => by have := (succ_mul_le_iff hl).1 h; omega
    rw [Nat.sub_eq_zero_of_le (by omega : p ≤ (k + 1) * l)]

theorem sum_succ (n : ℕ) : ∑ k ∈ range n, ((k : ℝ) + 1) = (n : ℝ) * (n + 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]; push_cast; ring

theorem sum_succ_sq (n : ℕ) : ∑ k ∈ range n, ((k : ℝ) + 1) ^ 2 = (n : ℝ) * (n + 1) * (2 * n + 1) / 6 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]; push_cast; ring

theorem sum_quad (n : ℕ) (S P l : ℝ) :
    ∑ k ∈ range n, (S - (k + 1)) * (P - (k + 1) * l) =
      n * S * P - (S * l + P) * (n * (n + 1) / 2) + l * (n * (n + 1) * (2 * n + 1) / 6) := by
  have e : ∀ k : ℕ, (S - ((k : ℝ) + 1)) * (P - ((k : ℝ) + 1) * l) =
      S * P - (S * l + P) * ((k : ℝ) + 1) + l * ((k : ℝ) + 1) ^ 2 := fun k => by ring
  rw [sum_congr rfl (fun k _ => e k), sum_add_distrib, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul,
    ← mul_sum, ← mul_sum, sum_succ, sum_succ_sq]
  ring

theorem sum_lin (n : ℕ) (P l : ℝ) :
    ∑ k ∈ range n, (P - (k + 1) * l) = n * P - l * (n * (n + 1) / 2) := by
  have e : ∀ k : ℕ, (P - ((k : ℝ) + 1) * l) = P - l * ((k : ℝ) + 1) := fun k => by ring
  rw [sum_congr rfl (fun k _ => e k), sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum, sum_succ]

/-! ## The weight w -/

theorem w_of_le {a t : ℝ} (h : t ≤ a) : w a t = 1 / a - t / (3 * a ^ 2) := by
  rw [w, max_eq_left h, min_eq_right h]

theorem w_of_ge {a t : ℝ} (h : a ≤ t) : w a t = 1 / t - a / (3 * t ^ 2) := by
  rw [w, max_eq_right h, min_eq_left h]

/-- `0 ≤ t w_alpha(t)` (proof 7.2, Properties). -/
theorem mul_w_nonneg {a t : ℝ} (ha : 0 < a) (ht : 0 < t) : 0 ≤ t * w a t := by
  rcases le_total t a with h | h
  · rw [w_of_le h]
    have e : t * (1 / a - t / (3 * a ^ 2)) = (t / a) * (1 - (t / a) / 3) := by field_simp
    have h1 : t / a ≤ 1 := (div_le_one ha).2 h
    rw [e]
    exact mul_nonneg (div_nonneg ht.le ha.le) (by linarith)
  · rw [w_of_ge h]
    have e : t * (1 / t - a / (3 * t ^ 2)) = 1 - (a / t) / 3 := by field_simp
    have h1 : a / t ≤ 1 := (div_le_one ht).2 h
    rw [e]
    linarith

/-- `t w_alpha(t) ≤ 1` (proof 7.2, Properties). -/
theorem mul_w_le_one {a t : ℝ} (ha : 0 < a) (ht : 0 < t) : t * w a t ≤ 1 := by
  rcases le_total t a with h | h
  · rw [w_of_le h]
    have e : t * (1 / a - t / (3 * a ^ 2)) = (t / a) * (1 - (t / a) / 3) := by field_simp
    have h1 : t / a ≤ 1 := (div_le_one ha).2 h
    have h0 : 0 ≤ t / a := div_nonneg ht.le ha.le
    rw [e]
    nlinarith
  · rw [w_of_ge h]
    have e : t * (1 / t - a / (3 * t ^ 2)) = 1 - (a / t) / 3 := by field_simp
    have h1 : 0 ≤ a / t := div_nonneg ha.le ht.le
    rw [e]
    linarith

theorem w_nonneg {a t : ℝ} (ha : 0 < a) (ht : 0 < t) : 0 ≤ w a t := by
  have := mul_w_nonneg ha ht
  exact (mul_nonneg_iff_of_pos_left ht).1 this

/-! ## Lemma 1a -/

/-- **Lemma 1a** (proof 7.2; van Dijk's Lemma 1, part one): `E_l ≥ (S l w_alpha(l) - 1) T_l`, `alpha = p / S`. -/
theorem lemma_1a (p S l : ℕ) (hl : 0 < l) (hS : 0 < S) (hp : 0 < p) :
    ((S : ℝ) * l * w ((p : ℝ) / S) l - 1) * T p l ≤ E p S l := by
  set nn := p / l with hnn
  have hlR : (0 : ℝ) < l := by exact_mod_cast hl
  have hSR : (0 : ℝ) < S := by exact_mod_cast hS
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  set u : ℝ := (p : ℝ) / l with hu
  have hP : (p : ℝ) = u * l := by rw [hu]; field_simp
  have hu0 : 0 < u := div_pos hpR hlR
  -- nn ≤ u < nn + 1
  have hnl : nn * l ≤ p := Nat.div_mul_le_self p l
  have hnl' : p < (nn + 1) * l := by
    have := Nat.lt_div_mul_add (a := p) hl
    rw [hnn]; nlinarith [Nat.div_add_mod p l, Nat.mod_lt p hl]
  have hnu : (nn : ℝ) ≤ u := by
    rw [hu, le_div_iff₀ hlR]; exact_mod_cast hnl
  have hun : u < nn + 1 := by
    rw [hu, div_lt_iff₀ hlR]; exact_mod_cast hnl'
  have hT := T_cast p l hl
  rw [← hnn, sum_lin] at hT
  have hE := E_cast p S l hl
  rw [← hnn, sum_quad] at hE
  have hTnn : (0 : ℝ) ≤ T p l := Nat.cast_nonneg _
  have hEnn : (0 : ℝ) ≤ E p S l := Nat.cast_nonneg _
  have hn0 : (0 : ℝ) ≤ nn := Nat.cast_nonneg _
  rcases le_or_gt S nn with hcase | hcase
  · -- Case u ≥ S (l ≤ alpha).
    have hmin : min S nn = S := min_eq_left hcase
    rw [hmin] at hE
    have hSn : (S : ℝ) ≤ nn := by exact_mod_cast hcase
    have hla : (l : ℝ) ≤ (p : ℝ) / S := by rw [le_div_iff₀ hSR, hP]; nlinarith
    rw [w_of_le hla]
    have hc : (S : ℝ) * l * (1 / ((p : ℝ) / S) - l / (3 * ((p : ℝ) / S) ^ 2)) - 1 =
        (S : ℝ) ^ 2 / u - (S : ℝ) ^ 3 / (3 * u ^ 2) - 1 := by
      rw [hP]; field_simp
    rw [hc]
    set c := (S : ℝ) ^ 2 / u - (S : ℝ) ^ 3 / (3 * u ^ 2) - 1 with hcdef
    rcases le_or_gt c 0 with hc0 | hc0
    · nlinarith
    · -- T ≤ l u² / 2
      have hTu : (T p l : ℝ) ≤ l * u ^ 2 / 2 := by
        rw [hT, hP]; nlinarith [sq_nonneg (u - nn)]
      have hcu : c * (l * u ^ 2 / 2) = l * ((S : ℝ) ^ 2 * u / 2 - (S : ℝ) ^ 3 / 6 - u ^ 2 / 2) := by
        rw [hcdef]; field_simp; ring
      have hEu : (E p S l : ℝ) = l * ((S : ℝ) * (S - 1) / 2 * (u - (S + 1) / 3)) := by
        rw [hE, hP]; ring
      have hSu : (S : ℝ) ≤ u := le_trans hSn hnu
      calc c * (T p l : ℝ) ≤ c * (l * u ^ 2 / 2) := mul_le_mul_of_nonneg_left hTu hc0.le
        _ = l * ((S : ℝ) ^ 2 * u / 2 - (S : ℝ) ^ 3 / 6 - u ^ 2 / 2) := hcu
        _ ≤ l * ((S : ℝ) * (S - 1) / 2 * (u - (S + 1) / 3)) := by
            apply mul_le_mul_of_nonneg_left _ hlR.le
            nlinarith
        _ = E p S l := hEu.symm
  · -- Case u ≤ S (l ≥ alpha).
    have hmin : min S nn = nn := min_eq_right hcase.le
    rw [hmin] at hE
    have hnS : (nn : ℝ) + 1 ≤ S := by exact_mod_cast hcase
    have hla : (p : ℝ) / S ≤ l := by
      rw [div_le_iff₀ hSR, hP]; nlinarith
    rw [w_of_ge hla]
    have hc : (S : ℝ) * l * (1 / (l : ℝ) - ((p : ℝ) / S) / (3 * (l : ℝ) ^ 2)) - 1 = S - u / 3 - 1 := by
      rw [hP]; field_simp
    rw [hc]
    set H : ℝ := nn * u - nn * (nn + 1) / 2 with hH
    have hTH : (T p l : ℝ) = l * H := by rw [hT, hP, hH]; ring
    have hH0 : 0 ≤ H := by
      have := hTnn; rw [hTH] at this; exact nonneg_of_mul_nonneg_right (by linarith) hlR
    have key : (E p S l : ℝ) - (S - u / 3 - 1) * T p l =
        l / 3 * (H + nn * (u - nn) ^ 2 + nn * (nn - 1) / 2) := by
      rw [hE, hTH, hP, hH]; ring
    have hnn1 : (0 : ℝ) ≤ nn * (nn - 1) := by
      rcases Nat.eq_zero_or_pos nn with h0 | h0
      · rw [h0]; simp
      · have : (1 : ℝ) ≤ nn := by exact_mod_cast h0
        nlinarith
    have : 0 ≤ l / 3 * (H + nn * (u - nn) ^ 2 + nn * (nn - 1) / 2) := by positivity
    linarith

/-! ## Legendre bounds (proof 7.2 (i)-(v)) -/

/-- (i): `T_l ≤ V_l` (the `j = 1` term). -/
theorem T_le_V {l : ℕ} (hl : l.Prime) (p : ℕ) : T p l ≤ V p l := by
  refine sum_le_sum fun r _ => ?_
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
  rw [sum_range_succ', zero_add, pow_one]
  exact Nat.le_add_left _ _

/-- (ii): `(l - 1) V_l ≤ l T_l`: `⌊r/l^j⌋ = ⌊⌊r/l⌋/l^(j-1)⌋`, and (L2) for `⌊r/l⌋` bounds the terms `j ≥ 2`
(the finite geometric sum, Euclid IX.35). -/
theorem sub_one_mul_V_le {l : ℕ} (hl : l.Prime) (p : ℕ) : ((l : ℝ) - 1) * V p l ≤ l * T p l := by
  rw [V, T, Nat.cast_sum, Nat.cast_sum, mul_sum, mul_sum]
  refine sum_le_sum fun r _ => ?_
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
  have hsplit : ∑ j ∈ range (m + 1), (m + 1) / l ^ (j + 1) =
      ∑ j ∈ range m, (m + 1) / l / l ^ (j + 1) + (m + 1) / l := by
    rw [sum_range_succ', zero_add, pow_one]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    rw [Nat.div_div_eq_div_mul, ← pow_succ']
  have hL2 := sub_one_mul_sum_div_le hl ((m + 1) / l) m
  rw [hsplit, Nat.cast_add]
  linarith

theorem two_mul_sum_range_le (p : ℕ) : 2 * ∑ r ∈ range p, (r : ℝ) ≤ (p : ℝ) ^ 2 := by
  induction p with
  | zero => simp
  | succ p ih => rw [sum_range_succ]; push_cast; nlinarith

/-- (iii): `(l - 1) V_l ≤ p² / 2`, from (L2) for each `r`. -/
theorem sub_one_mul_V_le_sq {l : ℕ} (hl : l.Prime) (p : ℕ) : ((l : ℝ) - 1) * V p l ≤ (p : ℝ) ^ 2 / 2 := by
  rw [V, Nat.cast_sum, mul_sum]
  have := two_mul_sum_range_le p
  have : ∑ r ∈ range p, ((l : ℝ) - 1) * ((∑ j ∈ range r, r / l ^ (j + 1) : ℕ) : ℝ) ≤ ∑ r ∈ range p, (r : ℝ) :=
    sum_le_sum fun r _ => sub_one_mul_sum_div_le hl r r
  linarith

/-- (iv): `T_l ≤ p² / (2 l)`. -/
theorem T_le {l : ℕ} (hl : 0 < l) (p : ℕ) : (T p l : ℝ) ≤ (p : ℝ) ^ 2 / (2 * l) := by
  have hlR : (0 : ℝ) < l := by exact_mod_cast hl
  rw [T]
  push_cast
  have h1 : ∑ r ∈ range p, ((r / l : ℕ) : ℝ) ≤ ∑ r ∈ range p, (r : ℝ) / l :=
    sum_le_sum fun r _ => Nat.cast_div_le
  have hd : ∑ r ∈ range p, (r : ℝ) / l = (∑ r ∈ range p, (r : ℝ)) / l := by
    simp only [div_eq_mul_inv, ← sum_mul]
  rw [hd] at h1
  have := two_mul_sum_range_le p
  calc _ ≤ _ := h1
    _ ≤ (p : ℝ) ^ 2 / (2 * l) := by rw [div_le_div_iff₀ hlR (by positivity)]; nlinarith

/-- (iv): `E_l ≤ S T_l`. -/
theorem E_le (p S l : ℕ) : E p S l ≤ S * T p l := by
  rw [E, T, mul_sum]
  refine sum_le_sum fun r _ => ?_
  calc ∑ s ∈ range S, min (r / l) (S - 1 - s) ≤ ∑ s ∈ range S, r / l := sum_le_sum fun s _ => min_le_left _ _
    _ = S * (r / l) := by rw [sum_const, card_range, smul_eq_mul]

/-- (v): `Lam_p = ∑_{r<p} log r! ≤ ∑_{primes l < p} V_l log l` (proof 7.2 (v)), by (L3) of 4.2 for each `r!`: the
exponent of `l` in `r!` is at most `e_l(r!)` (existence of the factorisation only, S8), `e_l(r!) = ∑_{m ≤ r} e_l(m)`,
and (L1). The primes `r < l < p` add terms `≥ 0`. -/
theorem sum_V_log (p : ℕ) :
    ∑ r ∈ range p, Real.log (Nat.factorial r : ℝ) ≤ ∑ l ∈ Nat.primesBelow p, (V p l : ℝ) * Real.log l := by
  have hV : ∀ l, (V p l : ℝ) * Real.log l =
      ∑ r ∈ range p, ((∑ j ∈ range r, r / l ^ (j + 1) : ℕ) : ℝ) * Real.log l := by
    intro l
    rw [V, Nat.cast_sum, sum_mul]
  rw [sum_congr rfl fun l _ => hV l, sum_comm]
  refine sum_le_sum fun r hr => ?_
  rw [mem_range] at hr
  have hsub : Nat.primesLE r ⊆ Nat.primesBelow p := by
    intro l hl
    rw [Nat.primesLE, Nat.mem_primesBelow] at hl
    rw [Nat.mem_primesBelow]
    exact ⟨by omega, hl.2⟩
  calc Real.log (Nat.factorial r : ℝ)
      = ∑ l ∈ Nat.primesLE r, ((Nat.factorial r).factorization l : ℝ) * Real.log l := log_factorial_eq_sum r
    _ ≤ ∑ l ∈ Nat.primesLE r, ((∑ j ∈ range r, r / l ^ (j + 1) : ℕ) : ℝ) * Real.log l := by
        refine sum_le_sum fun l hl => ?_
        rw [Nat.primesLE, Nat.mem_primesBelow] at hl
        have hlp := hl.2
        have hle : (Nat.factorial r).factorization l ≤ ∑ j ∈ range r, r / l ^ (j + 1) :=
          calc (Nat.factorial r).factorization l ≤ padicValNat l (Nat.factorial r) :=
                Nat.factorization_le_padicValNat
            _ = ∑ m ∈ range r, padicValNat l (m + 1) := padicVal_factorial_eq_sum hlp r
            _ = ∑ j ∈ range r, r / l ^ (j + 1) := sum_padicVal_eq_sum_div hlp r
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hle)
          (Real.log_nonneg (by exact_mod_cast hlp.one_lt.le))
    _ ≤ ∑ l ∈ Nat.primesBelow p, ((∑ j ∈ range r, r / l ^ (j + 1) : ℕ) : ℝ) * Real.log l := by
        refine sum_le_sum_of_subset_of_nonneg hsub fun l hl _ => ?_
        rw [Nat.mem_primesBelow] at hl
        exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast hl.2.one_lt.le))

/-- (H7.2): `E_l ≥ (S - 1) V_l - (S p² / 2) (1/(l-1) - w_alpha(l))` for every prime `l` (proof 7.2, Consequence). -/
theorem E_ge (p S l : ℕ) (hl : l.Prime) (hS : 0 < S) (hp : 0 < p) :
    ((S : ℝ) - 1) * V p l - S * (p : ℝ) ^ 2 / 2 * (1 / ((l : ℝ) - 1) - w ((p : ℝ) / S) l) ≤ E p S l := by
  have hl2 : (2 : ℝ) ≤ l := by exact_mod_cast hl.two_le
  have hlR : (0 : ℝ) < l := by linarith
  have hSR : (0 : ℝ) < S := by exact_mod_cast hS
  have ha : (0 : ℝ) < (p : ℝ) / S := div_pos (by exact_mod_cast hp) hSR
  set ww := w ((p : ℝ) / S) l with hww
  have h1a := lemma_1a p S l hl.pos hS hp
  rw [← hww] at h1a
  have hw0 : 0 ≤ ww := w_nonneg ha hlR
  have hlw : (l : ℝ) * ww ≤ 1 := mul_w_le_one ha hlR
  have hTV : (T p l : ℝ) ≤ V p l := by exact_mod_cast T_le_V hl p
  have hii := sub_one_mul_V_le hl p
  have hiii := sub_one_mul_V_le_sq hl p
  have hV0 : (0 : ℝ) ≤ V p l := Nat.cast_nonneg _
  -- E ≥ S w (l T) - T ≥ S w (l - 1) V - V
  have s1 : (S : ℝ) * ww * (((l : ℝ) - 1) * V p l) - V p l ≤ E p S l := by
    have : (S : ℝ) * ww * (((l : ℝ) - 1) * V p l) ≤ (S : ℝ) * ww * (l * T p l) :=
      mul_le_mul_of_nonneg_left hii (mul_nonneg hSR.le hw0)
    nlinarith
  -- S V (1 - (l-1) w) ≤ (S p² / 2)(1/(l-1) - w)
  have hl1 : (0 : ℝ) < (l : ℝ) - 1 := by linarith
  have hk : 0 ≤ 1 - ((l : ℝ) - 1) * ww := by nlinarith
  have hV : (V p l : ℝ) ≤ (p : ℝ) ^ 2 / 2 / ((l : ℝ) - 1) := by
    rw [le_div_iff₀ hl1]; linarith
  have s2 : (S : ℝ) * V p l * (1 - ((l : ℝ) - 1) * ww) ≤
      (S : ℝ) * ((p : ℝ) ^ 2 / 2 / ((l : ℝ) - 1)) * (1 - ((l : ℝ) - 1) * ww) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hV hSR.le) hk
  have e : (S : ℝ) * ((p : ℝ) ^ 2 / 2 / ((l : ℝ) - 1)) * (1 - ((l : ℝ) - 1) * ww) =
      S * (p : ℝ) ^ 2 / 2 * (1 / ((l : ℝ) - 1) - ww) := by
    field_simp
  nlinarith

end H7

end HIST1
