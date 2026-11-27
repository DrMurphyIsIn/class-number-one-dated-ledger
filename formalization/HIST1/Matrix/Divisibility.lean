import HIST1.Matrix.Defs
import HIST1.Matrix.RowOps
import HIST1.Matrix.Nonvanishing
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Data.Nat.Choose.Sum

/-!
# HIST1.Matrix.Divisibility: H7.1, `l^(E_l) ∣ Δ` for inert `l` (proof §7.1)

For `l ≥ 1` with `z^l ≡ z̄ (mod l OK)` for every `z` (H2 at an inert prime `l`; the hypothesis `hfrob`, the statement of
`HIST1.Route.frobenius_dvd`) and any points `z : Fin p → OK c`:

  `l ^ E_l ∣ Δ`,  `E_l = ∑_{r < p, s < S} min(⌊r/l⌋, S - 1 - s)`,  hence `l ^ (2 E_l) ∣ D = N(Δ)`.

Route (proof §7.1, van Dijk hexagon 2610.00568v1, p. 2). With `h = h(r, s) = min(⌊r/l⌋, S - 1 - s)`, row `(r, s)` is
replaced by `∑_{k ≤ h} C(h, k) (-1)^k` row `(r - l k, s + k)`; this is `rowOp * A`. The rows are replaced in decreasing
`r`, each adding multiples of rows with smaller `r` not yet modified, so `Δ` is unchanged (S2b, one addition at a time:
`det_rowOp_mul`). Column `(i, j)` of the new row `(r, s)` is `∂_x^j` of `y^s x^(r - l h) (x^l - y)^h` at `(z_i, z̄_i)`,
i.e. `(∂^j (u v^h))(z_i)` with `u = C(w^s) X^(r - l h)`, `v = X^l - C w`, `w = z̄_i`. By proof §7.1's induction,
`(v^h)^(i)` is an explicit combination `∑_{t ≤ h} l^t v^(h-t) g_t` (`IsComb`): every positive derivative of `v` carries
the factor `l`. By the Leibniz rule (S6a) `∂^j (u v^h) = ∑_i C(j, i) u^(j-i) (v^h)^(i)`, and at `z_i`, where
`l ∣ v(z_i) = z_i^l - z̄_i`, each term lies in `l^h OK`. Factoring `l^h` from each row gives `l^(∑ h) ∣ Δ`. No ideal and
no determinant product is used.
-/

set_option autoImplicit false

open Polynomial Matrix

namespace HIST1.VD

/-! ## The shape of proof §7.1: explicit combinations `∑_{t ≤ h} l^t v^(h-t) g_t` -/

section comb

variable {R : Type*} [CommRing R]

/-- **The shape of proof §7.1.** `f` is an explicit combination `∑_{t ≤ h} l^t v^(h-t) g_t` with `g_t ∈ R[X]`. For
`v = X^l - w` every derivative `v^(k)`, `k ≥ 1`, carries the factor `l`, so proof §7.1's products
`v^(h-t) ∏_k (v^(k))^(a_k)` with `∑ a_k = t` have this shape, with the `t` factors `l` collected in `l^t`. -/
def IsComb (l : ℕ) (v : R[X]) (h : ℕ) (f : R[X]) : Prop :=
  ∃ g : ℕ → R[X], f = ∑ t ∈ Finset.range (h + 1), C ((l : R) ^ t) * (v ^ (h - t) * g t)

theorem isComb_zero (l : ℕ) (v : R[X]) (h : ℕ) : IsComb l v h 0 :=
  ⟨fun _ => 0, by simp⟩

theorem isComb_add {l : ℕ} {v : R[X]} {h : ℕ} {f₁ f₂ : R[X]} (h₁ : IsComb l v h f₁)
    (h₂ : IsComb l v h f₂) : IsComb l v h (f₁ + f₂) := by
  obtain ⟨g₁, rfl⟩ := h₁
  obtain ⟨g₂, rfl⟩ := h₂
  refine ⟨g₁ + g₂, ?_⟩
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun t _ => by rw [Pi.add_apply]; ring

theorem isComb_term {l : ℕ} {v : R[X]} {h t : ℕ} (ht : t ≤ h) (a : R[X]) :
    IsComb l v h (C ((l : R) ^ t) * (v ^ (h - t) * a)) := by
  classical
  refine ⟨fun t' => if t' = t then a else 0, ?_⟩
  rw [Finset.sum_eq_single t]
  · simp
  · intro b _ hb
    simp [hb]
  · intro ht'
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le ht)) ht'

theorem isComb_sum {l : ℕ} {v : R[X]} {h : ℕ} {ι : Type*} (s : Finset ι) (f : ι → R[X])
    (hf : ∀ i ∈ s, IsComb l v h (f i)) : IsComb l v h (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isComb_zero l v h
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isComb_add (hf a (Finset.mem_insert_self a s)) (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Differentiating reproduces the shape (proof §7.1, the induction step, by the Leibniz rule S6a): for
`v = X^l - w`, `v' = l X^(l-1)`. -/
theorem isComb_derivative {l : ℕ} {w : R} {h : ℕ} {f : R[X]} (hf : IsComb l (X ^ l - C w) h f) :
    IsComb l (X ^ l - C w) h (derivative f) := by
  obtain ⟨g, rfl⟩ := hf
  rw [derivative_sum]
  refine isComb_sum _ _ fun t ht => ?_
  have ht' : t ≤ h := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
  rw [derivative_C_mul, derivative_mul, derivative_pow, derivative_sub, derivative_X_pow, derivative_C,
    sub_zero, mul_add]
  refine isComb_add ?_ (isComb_term ht' _)
  rcases Nat.lt_or_ge t h with htl | hth
  · convert isComb_term (l := l) (v := X ^ l - C w) htl (C ((h - t : ℕ) : R) * X ^ (l - 1) * g t) using 1
    rw [show h - (t + 1) = h - t - 1 by omega, pow_succ, C_mul]
    ring
  · have e : h - t = 0 := by omega
    simp only [e, Nat.cast_zero, C_0, zero_mul, mul_zero]
    exact isComb_zero _ _ _

theorem isComb_iterate_derivative {l : ℕ} {w : R} {h : ℕ} {f : R[X]} (hf : IsComb l (X ^ l - C w) h f)
    (n : ℕ) : IsComb l (X ^ l - C w) h (derivative^[n] f) := by
  induction n with
  | zero => exact hf
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact isComb_derivative ih

/-- `v^h` has the shape (`t = 0`, `g_0 = 1`). -/
theorem isComb_pow (l : ℕ) (v : R[X]) (h : ℕ) : IsComb l v h (v ^ h) := by
  have := isComb_term (l := l) (v := v) (Nat.zero_le h) 1
  simpa using this

/-- At a point `z` with `l ∣ z^l - w` (H2 at `l`), an explicit combination evaluates into `l^h R`: the term `t` is
`l^t (z^l - w)^(h-t) g_t(z)` (proof §7.1: "each product lies in `l^(h-t) l^t O`"). -/
theorem pow_dvd_eval_of_isComb {l : ℕ} {w z : R} {h : ℕ} {f : R[X]} (hf : IsComb l (X ^ l - C w) h f)
    (hz : (l : R) ∣ z ^ l - w) : (l : R) ^ h ∣ f.eval z := by
  obtain ⟨g, rfl⟩ := hf
  rw [eval_finsetSum]
  refine Finset.dvd_sum fun t ht => ?_
  have ht' : t ≤ h := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
  simp only [eval_mul, eval_C, eval_pow, eval_sub, eval_X]
  rw [show (l : R) ^ h = (l : R) ^ t * (l : R) ^ (h - t) by rw [← pow_add, Nat.add_sub_cancel' ht']]
  exact mul_dvd_mul_left _ ((pow_dvd_pow_of_dvd hz _).mul_right _)

end comb

/-! ## The row operation -/

section rows

variable {c p S l : ℕ}

/-- `h(r, s) = min(⌊r/l⌋, S - 1 - s)` (proof §7.1). -/
def hh (l S : ℕ) {p : ℕ} (x : Fin p × Fin S) : ℕ := min ((x.1 : ℕ) / l) (S - 1 - x.2)

/-- `E_l = ∑_{r < p, s < S} min(⌊r/l⌋, S - 1 - s)` (proof §7.1). -/
def E (p S l : ℕ) : ℕ := ∑ r ∈ Finset.range p, ∑ s ∈ Finset.range S, min (r / l) (S - 1 - s)

theorem sum_hh (p S l : ℕ) : ∑ x : Fin p × Fin S, hh l S x = E p S l := by
  rw [Fintype.sum_prod_type, E,
    ← Fin.sum_univ_eq_sum_range (fun r => ∑ s ∈ Finset.range S, min (r / l) (S - 1 - s))]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← Fin.sum_univ_eq_sum_range (fun s => min ((r : ℕ) / l) (S - 1 - s))]
  rfl

/-- The row operation of proof §7.1: row `(r, s)` of `rowOp` has the entry `C(h, k) (-1)^k` at `(r - l k, s + k)` for
`k ≤ h(r, s)`, and `0` elsewhere. -/
def rowOp (c p S l : ℕ) : Matrix (Fin p × Fin S) (Fin p × Fin S) (ELEM.OK c) :=
  fun x y => if (y.1 : ℕ) ≤ x.1 ∧ l * (((x.1 : ℕ) - y.1) / l) = (x.1 : ℕ) - y.1 ∧
      (y.2 : ℕ) = x.2 + ((x.1 : ℕ) - y.1) / l ∧ ((x.1 : ℕ) - y.1) / l ≤ hh l S x
    then (((hh l S x).choose (((x.1 : ℕ) - y.1) / l) : ℕ) : ELEM.OK c) * (-1) ^ (((x.1 : ℕ) - y.1) / l)
    else 0

/-- The index `(r - l k, s + k)` (the second coordinate taken mod `S`, which is exact for `k ≤ h`). -/
def gIdx (l : ℕ) {p S : ℕ} (x : Fin p × Fin S) (k : ℕ) : Fin p × Fin S :=
  (⟨(x.1 : ℕ) - l * k, lt_of_le_of_lt (Nat.sub_le _ _) x.1.isLt⟩,
    ⟨((x.2 : ℕ) + k) % S, Nat.mod_lt _ (lt_of_le_of_lt (Nat.zero_le _) x.2.isLt)⟩)

theorem lk_le {x : Fin p × Fin S} {k : ℕ} (hk : k ≤ hh l S x) :
    l * k ≤ x.1 ∧ (x.2 : ℕ) + k < S := by
  have h1 : k ≤ (x.1 : ℕ) / l := hk.trans (min_le_left _ _)
  have h2 : k ≤ S - 1 - x.2 := hk.trans (min_le_right _ _)
  have h3 := x.2.isLt
  exact ⟨(Nat.mul_le_mul_left l h1).trans (Nat.mul_div_le _ _), by omega⟩

theorem gIdx_fst (x : Fin p × Fin S) (k : ℕ) : ((gIdx l x k).1 : ℕ) = x.1 - l * k := rfl

theorem gIdx_snd {x : Fin p × Fin S} {k : ℕ} (hk : k ≤ hh l S x) :
    ((gIdx l x k).2 : ℕ) = x.2 + k := Nat.mod_eq_of_lt (lk_le hk).2

theorem rowOp_gIdx (hl : 0 < l) (x : Fin p × Fin S) {k : ℕ} (hk : k ≤ hh l S x) :
    rowOp c p S l x (gIdx l x k) = (((hh l S x).choose k : ℕ) : ELEM.OK c) * (-1) ^ k := by
  have h1 := (lk_le hk).1
  have e3 : (x.1 : ℕ) - ((gIdx l x k).1 : ℕ) = l * k := by rw [gIdx_fst]; omega
  have e4 : l * k / l = k := Nat.mul_div_cancel_left k hl
  have h0 : ((gIdx l x k).1 : ℕ) ≤ x.1 := by rw [gIdx_fst]; omega
  simp only [rowOp, e3, e4, gIdx_snd hk, h0, hk, and_self, ↓reduceIte]

theorem rowOp_eq_zero (x y : Fin p × Fin S)
    (hy : y ∉ (Finset.range (hh l S x + 1)).image (gIdx l x)) : rowOp c p S l x y = 0 := by
  simp only [rowOp]
  refine ite_eq_right_of_eq_false _ _ (eq_false ?_)
  rintro ⟨h1, h2, h3, h4⟩
  apply hy
  rw [Finset.mem_image]
  refine ⟨((x.1 : ℕ) - y.1) / l, Finset.mem_range.mpr (by omega), Prod.ext (Fin.ext ?_) (Fin.ext ?_)⟩
  · rw [gIdx_fst, h2]; omega
  · show ((x.2 : ℕ) + ((x.1 : ℕ) - y.1) / l) % S = y.2
    rw [← h3]; exact Nat.mod_eq_of_lt y.2.isLt

theorem rowOp_diag (x : Fin p × Fin S) : rowOp c p S l x x = 1 := by
  simp [rowOp]

theorem rowOp_lower (x y : Fin p × Fin S) (hxy : x ≠ y) (hlt : ¬ (y.1 < x.1)) :
    rowOp c p S l x y = 0 := by
  simp only [rowOp]
  refine ite_eq_right_of_eq_false _ _ (eq_false ?_)
  rintro ⟨h1, h2, h3, h4⟩
  apply hxy
  have hlt' : ¬ ((y.1 : ℕ) < x.1) := fun h => hlt (Fin.lt_def.mpr h)
  have e : (y.1 : ℕ) = x.1 := by omega
  have e0 : ((x.1 : ℕ) - y.1) / l = 0 := by rw [show (x.1 : ℕ) - y.1 = 0 by omega, Nat.zero_div]
  refine Prod.ext (Fin.ext e.symm) (Fin.ext ?_)
  rw [h3, e0, add_zero]

/-- **The row additions of proof §7.1 leave `Δ` unchanged (S2b, sequentially).** Row `(r, s)` of `rowOp * A` is row
`(r, s)` of `A` plus multiples of rows with smaller `r` (`rowOp_diag`, `rowOp_lower`); the rows are replaced in
decreasing `r` (`det_eq_of_add_lower_rows`). -/
theorem det_rowOp_mul (A : Matrix (Fin p × Fin S) (Fin p × Fin S) (ELEM.OK c)) :
    (rowOp c p S l * A).det = A.det := by
  refine det_eq_of_add_lower_rows A _ (fun x => (x.1 : ℕ)) (rowOp c p S l) fun x => ?_
  funext j
  rw [Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ x), rowOp_diag, one_mul]
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  congr 1
  refine (Finset.sum_subset (fun y hy => ?_) fun y hy hy' => ?_).symm
  · have := (Finset.mem_filter.mp hy).2
    exact Finset.mem_erase.mpr ⟨fun h => by subst h; exact lt_irrefl _ this, Finset.mem_univ y⟩
  · have hxy : x ≠ y := fun h => (Finset.mem_erase.mp hy).1 h.symm
    have hlt : ¬ (y.1 < x.1) := fun h => hy' (Finset.mem_filter.mpr ⟨Finset.mem_univ y, Fin.lt_def.mp h⟩)
    rw [rowOp_lower x y hxy hlt, zero_mul]

/-! ## The new rows -/

/-- `Q = C(w^s) X^(r - l h) (X^l - C w)^h`, the new row `(r, s)` at a point with `y = w` (proof §7.1). -/
noncomputable def rowPoly (l : ℕ) (x : Fin p × Fin S) (w : ELEM.OK c) : (ELEM.OK c)[X] :=
  C (w ^ (x.2 : ℕ)) * X ^ ((x.1 : ℕ) - l * hh l S x) * (X ^ l - C w) ^ hh l S x

theorem rowPoly_eq (x : Fin p × Fin S) (w : ELEM.OK c) :
    rowPoly l x w = ∑ k ∈ Finset.range (hh l S x + 1),
      C ((((hh l S x).choose k : ℕ) : ELEM.OK c) * (-1) ^ k * w ^ ((x.2 : ℕ) + k)) *
        X ^ ((x.1 : ℕ) - l * k) := by
  rw [rowPoly, sub_eq_neg_add, add_pow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ hh l S x := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hlh : l * hh l S x ≤ x.1 := (lk_le (le_refl (hh l S x))).1
  have hlk : l * k ≤ l * hh l S x := Nat.mul_le_mul_left l hk'
  have hX : (X : (ELEM.OK c)[X]) ^ ((x.1 : ℕ) - l * hh l S x) * (X ^ l) ^ (hh l S x - k) =
      X ^ ((x.1 : ℕ) - l * k) := by
    rw [← pow_mul, ← pow_add, Nat.mul_sub]
    congr 1
    omega
  have hneg : (-C w : (ELEM.OK c)[X]) ^ k = (-1) ^ k * C w ^ k := by ring
  rw [← hX, hneg]
  simp only [map_mul, map_pow, map_neg, map_one, map_natCast]
  rw [pow_add]
  ring

/-- The entry of `rowOp * A` is `(∂^j Q)(z_i)`. -/
theorem rowOp_mul_apply (hl : 0 < l) (z : Fin p → ELEM.OK c) (x ij : Fin p × Fin S) :
    (rowOp c p S l * vdMatrix p S z) x ij =
      (derivative^[ij.2] (rowPoly l x (star (z ij.1)))).eval (z ij.1) := by
  classical
  rw [Matrix.mul_apply, ← Finset.sum_subset (Finset.subset_univ
      ((Finset.range (hh l S x + 1)).image (gIdx l x)))
      (fun y _ hy => by rw [rowOp_eq_zero x y hy, zero_mul])]
  rw [Finset.sum_image]
  · rw [rowPoly_eq, iterate_derivative_sum, eval_finsetSum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k ≤ hh l S x := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [rowOp_gIdx hl x hk', iterate_derivative_C_mul, eval_mul, eval_C,
      iterate_derivative_X_pow_eq_natCast_mul, eval_mul, eval_natCast, eval_pow, eval_X]
    simp only [vdMatrix, gIdx_fst, gIdx_snd hk', pow_add]
    ring
  · intro k1 hk1 k2 hk2 h
    have hk1' : k1 ≤ hh l S x := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk1)
    have hk2' : k2 ≤ hh l S x := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk2)
    have := congrArg (fun y : Fin p × Fin S => (y.2 : ℕ)) h
    simp only [gIdx_snd hk1', gIdx_snd hk2'] at this
    omega

/-- Every entry of the new row `(r, s)` is divisible by `l ^ h(r, s)` (proof §7.1, "Claim"). -/
theorem pow_hh_dvd (hl : 0 < l) (hfrob : ∀ w : ELEM.OK c, (l : ELEM.OK c) ∣ w ^ l - star w)
    (z : Fin p → ELEM.OK c) (x ij : Fin p × Fin S) :
    (l : ELEM.OK c) ^ hh l S x ∣ (rowOp c p S l * vdMatrix p S z) x ij := by
  rw [rowOp_mul_apply hl, rowPoly, iterate_derivative_mul, eval_finsetSum]
  refine Finset.dvd_sum fun k _ => ?_
  rw [nsmul_eq_mul, eval_mul, eval_mul, eval_natCast]
  exact Dvd.dvd.mul_left (Dvd.dvd.mul_left
    (pow_dvd_eval_of_isComb (isComb_iterate_derivative (isComb_pow l _ _) k) (hfrob (z ij.1))) _) _

/-- **H7.1 (proof §7.1)**: `l ^ E_l ∣ Δ` in `OK c`, for `l ≥ 1` with Frobenius `z^l ≡ z̄ (mod l)` and any points. -/
theorem pow_E_dvd_vdDelta (hl : 0 < l) (hfrob : ∀ w : ELEM.OK c, (l : ELEM.OK c) ∣ w ^ l - star w)
    (z : Fin p → ELEM.OK c) : (l : ELEM.OK c) ^ E p S l ∣ vdDelta p S z := by
  have h := pow_sum_dvd_det (rowOp c p S l * vdMatrix p S z) (l : ELEM.OK c) (hh l S)
    (pow_hh_dvd hl hfrob z)
  rwa [sum_hh, det_rowOp_mul] at h

/-- **H7.1 (proof §7.1)**: `l ^ (2 E_l) ∣ D = N(Δ)` in `ℤ`. -/
theorem pow_two_mul_E_dvd_vdD (hl : 0 < l) (hfrob : ∀ w : ELEM.OK c, (l : ELEM.OK c) ∣ w ^ l - star w)
    (z : Fin p → ELEM.OK c) : (l : ℤ) ^ (2 * E p S l) ∣ vdD p S z := by
  obtain ⟨u, hu⟩ := pow_E_dvd_vdDelta hl hfrob z
  refine ⟨QuadraticAlgebra.norm u, ?_⟩
  have hN : QuadraticAlgebra.norm (l : ELEM.OK c) = (l : ℤ) ^ 2 := by
    rw [QuadraticAlgebra.norm_def]; simp; ring
  rw [vdD, hu, map_mul, map_pow, hN, ← pow_mul]

end rows

end HIST1.VD
