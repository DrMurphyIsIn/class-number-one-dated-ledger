import HIST1.Route.Frobenius
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.CharP.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.LinearIndependent.Defs

/-!
# HIST1.Matrix.Hermite: the reduced square matrix has independent rows (proof §5, "Nonvanishing")

Over `ELEM.Fp2 c p = (ℤ/p)[ω]` at an inert prime `p` (no zero divisors by proof §2's S9a, `HIST1.Route.noZeroDivisors`,
installed locally), with distinct points `x_i` (`i < p`) and `S ≤ p` orders, the square matrix with
rows `(r, s)` (`r < p`, `s < S`), columns `(i, j)` (`i < p`, `j < S`) and entries `(r)_j x_i^(r-j) (x_i^p)^s` has linearly
independent rows. This is the step of proof §5 after the reduction mod `p`: the entry is the `j`-th derivative of
`X^(r + p s)` at `x_i`, since `(r + p s)_j = (r)_j` in characteristic `p`; a vanishing row combination `c` gives
`G = ∑ c_(r,s) X^(r + p s)`, of degree `< p S`, vanishing to order `S` at each of the `p` points, so `(X - x_i)^S ∣ G` for
each `i` (Lemma S6b, through Mathlib's root multiplicity over a commutative ring), hence `G = 0` by the root bound S9c
(`HIST1.Route.card_mul_le_natDegree`), and `c = 0` because the exponents `r + p s` are distinct. No field and no roots
multiset is used.

The mechanism is van Dijk's (hexagon 2610.00568v1, p. 2). The Lean proofs are ELEM's (ELEM/Nonvanishing/Hermite.lean,
from its E3a probe), re-proved here for the square case under `HIST1.VD` and credited, with the root count replaced by
proof §2's S9c; ELEM's module is not vendored.
-/

set_option autoImplicit false

namespace HIST1.VD

open Polynomial

/-- Vanishing of the derivatives of orders `0, …, J - 1` at `t` gives root multiplicity at least `J`, when
`1, …, J - 1` are nonzero in `(ℤ/p)[ω]` (proof §5, Lemma S6b). -/
theorem le_rootMultiplicity_of_iterate_derivative {c p : ℕ} (hp : p.Prime) (hi : ELEM.IsInert c p)
    {G : (ELEM.Fp2 c p)[X]} (hG : G ≠ 0) {t : ELEM.Fp2 c p} {J : ℕ}
    (hJ : ∀ m, m < J → m ≠ 0 → (m : ELEM.Fp2 c p) ≠ 0)
    (hvan : ∀ k < J, (derivative^[k] G).eval t = 0) : J ≤ G.rootMultiplicity t := by
  have := HIST1.Route.noZeroDivisors hp hi
  rcases J with _ | n
  · exact Nat.zero_le _
  · refine Nat.succ_le_of_lt
      (lt_rootMultiplicity_of_isRoot_iterate_derivative_of_mem_nonZeroDivisors' hG
        (fun m hm => hvan m (Nat.lt_succ_of_le hm)) ?_)
    intro m hm hm0
    exact mem_nonZeroDivisors_of_ne_zero (hJ m (Nat.lt_succ_of_le hm) hm0)

/-- The root count (proof §2, S9c, with multiplicities): order-`J` vanishing at the points of `Z` forces
`natDegree ≥ #Z * J`. -/
theorem card_mul_le_natDegree_of_iterate_derivative {c p : ℕ} (hp : p.Prime) (hi : ELEM.IsInert c p)
    {G : (ELEM.Fp2 c p)[X]} (hG : G ≠ 0) (Z : Finset (ELEM.Fp2 c p)) {J : ℕ}
    (hJ : ∀ m, m < J → m ≠ 0 → (m : ELEM.Fp2 c p) ≠ 0)
    (hvan : ∀ z ∈ Z, ∀ k < J, (derivative^[k] G).eval z = 0) :
    Z.card * J ≤ G.natDegree :=
  HIST1.Route.card_mul_le_natDegree hp hi hG Z J fun z hz =>
    (le_rootMultiplicity_iff hG).mp (le_rootMultiplicity_of_iterate_derivative hp hi hG hJ (hvan z hz))

/-- In characteristic `p ≥ J`, a polynomial of degree `< #Z * J` vanishing to order `J` at every point of `Z` is `0`. -/
theorem eq_zero_of_iterate_derivative_charP {c p : ℕ} (hp : p.Prime) (hi : ELEM.IsInert c p)
    {G : (ELEM.Fp2 c p)[X]} (Z : Finset (ELEM.Fp2 c p)) {J : ℕ} (hJp : J ≤ p) (hdeg : G.natDegree < Z.card * J)
    (hvan : ∀ z ∈ Z, ∀ k < J, (derivative^[k] G).eval z = 0) : G = 0 := by
  have := HIST1.Route.charP_Fp2 c p
  by_contra hG
  refine absurd (card_mul_le_natDegree_of_iterate_derivative hp hi hG Z ?_ hvan) (not_le.mpr hdeg)
  intro m hm hm0 h
  rw [CharP.cast_eq_zero_iff (ELEM.Fp2 c p) p] at h
  have := Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) h
  omega

/-- `(r + p s)_j = (r)_j` in characteristic `p` (proof §5: the `j` factors agree mod `p`). -/
theorem descFactorial_add_mul_cast {K : Type*} [CommRing K] (p : ℕ) [CharP K p]
    (r s k : ℕ) : (((r + p * s).descFactorial k : ℕ) : K) = ((r.descFactorial k : ℕ) : K) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_mul, ih]
    by_cases hk : k ≤ r
    · rw [show r + p * s - k = (r - k) + p * s by omega, Nat.cast_add, Nat.cast_mul,
        CharP.cast_eq_zero K p, zero_mul, add_zero]
    · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega), Nat.cast_zero, mul_zero, mul_zero]

/-- The `j`-th derivative of `X^(r + p s)` at `x` is the reduced entry `(r)_j x^(r-j) (x^p)^s`, in characteristic `p`. -/
theorem eval_iterate_derivative_X_pow_add_mul {K : Type*} [CommRing K] (p : ℕ) [CharP K p]
    (r s k : ℕ) (x : K) :
    (derivative^[k] (X ^ (r + p * s) : K[X])).eval x
      = ((r.descFactorial k : ℕ) : K) * x ^ (r - k) * (x ^ p) ^ s := by
  rw [iterate_derivative_X_pow_eq_natCast_mul, eval_mul, eval_natCast, eval_pow, eval_X,
    descFactorial_add_mul_cast p]
  by_cases hk : k ≤ r
  · rw [show r + p * s - k = (r - k) + p * s by omega, pow_add, pow_mul, mul_assoc]
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)]
    simp

/-- The square derivative matrix over a ring `K` with points `x` and second coordinates `w`: rows `(r, s)`,
columns `(i, j)`, entry `(r)_j x_i^(r-j) w_i^s`. With `w = star ∘ z` over `OK c` this is `vdMatrix`; mod an inert `p`,
`w_i = x_i^p`. -/
def sqDerivMatrix {K : Type*} [CommRing K] (p S : ℕ) (x w : Fin p → K) :
    Matrix (Fin p × Fin S) (Fin p × Fin S) K :=
  fun rs ij => (((rs.1 : ℕ).descFactorial ij.2 : ℕ) : K) * x ij.1 ^ ((rs.1 : ℕ) - ij.2)
    * w ij.1 ^ (rs.2 : ℕ)

/-- `(r, s) ↦ r + p s` is injective on `Fin p × Fin S` (base-`p` digits). -/
theorem add_mul_injective {p S : ℕ} {a b : Fin p × Fin S}
    (h : (a.1 : ℕ) + p * a.2 = b.1 + p * b.2) : a = b := by
  have hp : 0 < p := a.1.pos
  have h1 : (a.1 : ℕ) = b.1 := by
    have := congrArg (· % p) h
    simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt a.1.isLt, Nat.mod_eq_of_lt b.1.isLt]
      using this
  have h2 : (a.2 : ℕ) = b.2 := by
    have := congrArg (· / p) h
    simpa [Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt a.1.isLt, Nat.div_eq_of_lt b.1.isLt]
      using this
  exact Prod.ext (Fin.ext h1) (Fin.ext h2)

/-- **Proof §5, Nonvanishing, after reduction mod `p`.** Over `(ℤ/p)[ω]` at an inert prime `p`, with `S ≤ p` and `p`
distinct points `x_i`, the square derivative matrix with `w_i = x_i^p` has linearly independent rows. -/
theorem sqDerivMatrix_rows_linearIndependent {c p : ℕ} (hp : p.Prime) (hi : ELEM.IsInert c p)
    {S : ℕ} (hSp : S ≤ p) (x : Fin p → ELEM.Fp2 c p) (hx : Function.Injective x) :
    LinearIndependent (ELEM.Fp2 c p) (sqDerivMatrix p S x (fun i => x i ^ p)).row := by
  have := HIST1.Route.charP_Fp2 c p
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg a
  let G : (ELEM.Fp2 c p)[X] := ∑ b : Fin p × Fin S, C (g b) * X ^ ((b.1 : ℕ) + p * b.2)
  have hval : ∀ i : Fin p, ∀ k : Fin S, (derivative^[k] G).eval (x i) = 0 := by
    intro i k
    have h1 := congrFun hg (i, k)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h1
    rw [← h1, iterate_derivative_sum, eval_finsetSum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [iterate_derivative_C_mul, eval_mul, eval_C, eval_iterate_derivative_X_pow_add_mul p]
    simp only [Matrix.row, sqDerivMatrix, mul_assoc]
  have hdeg : G.natDegree < (Finset.univ.image x).card * S := by
    rw [Finset.card_image_of_injective _ hx, Finset.card_univ, Fintype.card_fin]
    have hpS0 : 0 < p * S := Nat.mul_pos a.1.pos a.2.pos
    refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ (n := p * S - 1) ?_)
      (by omega)
    intro b _
    refine (natDegree_C_mul_X_pow_le _ _).trans ?_
    have hb1 := b.1.isLt
    have hb2 := b.2.isLt
    have : p * (b.2 : ℕ) + p ≤ p * S := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hb2
    omega
  have hG : G = 0 := by
    refine eq_zero_of_iterate_derivative_charP hp hi _ hSp hdeg ?_
    intro z hz k hk
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hz
    exact hval i ⟨k, hk⟩
  have hcoeff := congrArg (fun P : (ELEM.Fp2 c p)[X] => P.coeff ((a.1 : ℕ) + p * a.2)) hG
  simp only [G, finsetSum_coeff, coeff_C_mul, coeff_X_pow, coeff_zero] at hcoeff
  rw [Finset.sum_eq_single a] at hcoeff
  · simpa using hcoeff
  · intro b _ hba
    split_ifs with h
    · exact absurd (add_mul_injective h).symm hba
    · exact mul_zero _
  · intro ha; exact absurd (Finset.mem_univ a) ha

end HIST1.VD
