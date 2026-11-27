import ELEM.Defs
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.BigOperators

/-!
# HIST1.Route.Frobenius: H2, `z^p ≡ z̄ (mod p)` at an inert prime, with no field (proof §2, S4b; S9a, S9b, S9c)

For a prime `p` with `ELEM.IsInert c p` (`X² - X + c` has no root mod `p`; `p = 2` included) and every `z ∈ OK c = ℤ[ω]`,

  `p ∣ z^p - z̄` in `OK c`        (`frobenius_dvd`, ledger S4b).

Route (proof §2). Reduce mod `p` into the ring `ELEM.Fp2 c p = (ℤ/p)[ω]` of pairs of residues mod `p`. No field
structure on `ℤ/p` or on `(ℤ/p)[ω]` is used, and no `Fact` is put in scope:
* S4a: Fermat `x^p = x` in `ℤ/p` and the binomial step `(x + y)^p = x^p + y^p` (Mathlib's `ZMod.pow_card` and
  `add_pow_char`, each given its `Fact p.Prime` as an explicit argument); Euclid VII.30 in `ℤ/p`; the inverse `x^(p-2)`;
* S9a: a nonzero `w = x + y ω` has `N(w) = x² + x y + c y² ≠ 0` (for `y ≠ 0`, `r = -x y^(p-2)` would be a root of
  `X² - X + c` mod `p`), and `z' = N(z)^(p-2) z̄` inverts `z`; so `(ℤ/p)[ω]` has no zero divisors (`noZeroDivisors`,
  installed locally where it is used);
* S9b: the factor theorem, `X - z ∣ G` when `G(z) = 0` (division by the monic `X - z`, Mathlib's `dvd_iff_isRoot`);
* S9c: the root bound by induction on the points: `(X - z)^k ∣ G` at the points of `Z` gives `∏ (X - z)^k ∣ G`, hence
  `#Z · k ≤ deg G` for `G ≠ 0`; the degree facts for `X^p - X` are proved here over any nonzero commutative ring;
* S4b: `(ω^p)² - ω^p + c = 0`, so `(ω^p - ω)(ω^p - ω̄) = 0` and `ω^p = ω` or `ω^p = ω̄` (S9a); `ω^p = ω` would give
  `X^p - X` the `p + 1` distinct roots `ℤ/p ∪ {ω}` (S9b, S9c); so `ω^p = ω̄`, and `(x + y ω)^p = x + y ω̄`.
In the `ELEM.IsInert` shape S9a holds at every inert prime, so the case `p = 2` runs through the same steps.

Credits. The statement is ELEM's `ELEM.frobenius_dvd` (ELEM/Frobenius.lean). ELEM's reduction map, its kernel lemma and
its characteristic fact are re-proved here under `HIST1.Route` names; ELEM's field-based proof is replaced, and
`ELEM.Frobenius` is not imported. The congruence is van Dijk's (hexagon 2610.00568v1, p. 1, (2)); proof §2 proves it
without Euler's criterion.
-/

set_option autoImplicit false

open QuadraticAlgebra Polynomial

namespace HIST1.Route

variable {c p : ℕ}

/-! ## Reduction mod `p` (ELEM/Frobenius, re-proved) -/

/-- Reduction `ℤ[ω] → (ℤ/p)[ω]`, coordinatewise (ELEM's `ELEM.redHom`, re-proved). -/
def redHom (c p : ℕ) : ELEM.OK c →+* ELEM.Fp2 c p where
  toFun z := ⟨(z.re : ZMod p), (z.im : ZMod p)⟩
  map_one' := by ext <;> simp
  map_mul' z w := by ext <;> simp
  map_zero' := by ext <;> simp
  map_add' z w := by ext <;> simp

/-- ELEM's `ELEM.redHom_re` (ELEM/Frobenius), re-proved. -/
@[simp] theorem redHom_re (z : ELEM.OK c) : (redHom c p z).re = (z.re : ZMod p) := rfl

/-- ELEM's `ELEM.redHom_im` (ELEM/Frobenius), re-proved. -/
@[simp] theorem redHom_im (z : ELEM.OK c) : (redHom c p z).im = (z.im : ZMod p) := rfl

/-- The reduction commutes with conjugation (ELEM's `ELEM.redHom_star`, ELEM/Frobenius, re-proved). -/
theorem redHom_star (z : ELEM.OK c) : redHom c p (star z) = star (redHom c p z) := by
  ext <;> simp

/-- The kernel of the reduction is `p · OK c` (ELEM's `ELEM.natCast_dvd_of_redHom_eq_zero`, re-proved). -/
theorem natCast_dvd_of_redHom_eq_zero {w : ELEM.OK c} (h : redHom c p w = 0) : (p : ELEM.OK c) ∣ w := by
  have hre : (w.re : ZMod p) = 0 := by simpa using congrArg QuadraticAlgebra.re h
  have him : (w.im : ZMod p) = 0 := by simpa using congrArg QuadraticAlgebra.im h
  rw [show (p : ELEM.OK c) = algebraMap ℤ (ELEM.OK c) (p : ℤ) by simp, algebraMap_dvd_iff]
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hre,
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp him⟩

/-- `(ℤ/p)[ω]` has characteristic `p` (as in ELEM/Frobenius, with no `Fact` argument). -/
theorem charP_Fp2 (c p : ℕ) : CharP (ELEM.Fp2 c p) p :=
  charP_of_injective_algebraMap algebraMap_injective p

/-! ## `ℤ/p`: Fermat (S4a) and Euclid VII.30 -/

/-- Fermat (S4a): `x^p = x` in `ℤ/p` (Mathlib's `ZMod.pow_card`; its `Fact p.Prime` is passed as an explicit argument
and never put in scope). -/
theorem zmod_pow_prime (hp : p.Prime) (x : ZMod p) : x ^ p = x :=
  @ZMod.pow_card p ⟨hp⟩ x

/-- Euclid VII.30 in `ℤ/p`: `x y = 0` gives `x = 0` or `y = 0`. -/
theorem zmod_eq_zero_or_eq_zero (hp : p.Prime) {x y : ZMod p} (h : x * y = 0) : x = 0 ∨ y = 0 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  rw [← ZMod.natCast_zmod_val x, ← ZMod.natCast_zmod_val y, ← Nat.cast_mul,
    ZMod.natCast_eq_zero_iff] at h
  rcases hp.dvd_mul.mp h with h | h
  · left
    rw [← ZMod.natCast_zmod_val x, ZMod.natCast_eq_zero_iff]
    exact h
  · right
    rw [← ZMod.natCast_zmod_val y, ZMod.natCast_eq_zero_iff]
    exact h

/-- `1 ≠ 0` in `ℤ/p` for a prime `p`. -/
theorem zmod_one_ne_zero (hp : p.Prime) : (1 : ZMod p) ≠ 0 := by
  rw [← Nat.cast_one, Ne, ZMod.natCast_eq_zero_iff]
  exact fun h => hp.one_lt.ne' (Nat.dvd_one.mp h)

/-- The inverse `x^(p-2)` of a nonzero `x` mod `p` (S4a with VII.30; proof §2, S9a). -/
theorem zmod_mul_pow_sub_two (hp : p.Prime) {x : ZMod p} (hx : x ≠ 0) : x * x ^ (p - 2) = 1 := by
  have h2 := hp.two_le
  have h : x * (x ^ (p - 1) - 1) = 0 := by
    rw [mul_sub, mul_one, ← pow_succ', Nat.sub_add_cancel hp.one_lt.le, zmod_pow_prime hp, sub_self]
  rcases zmod_eq_zero_or_eq_zero hp h with h | h
  · exact absurd h hx
  · rw [← pow_succ', show p - 2 + 1 = p - 1 by omega]
    exact sub_eq_zero.mp h

/-! ## S9a: inverses in `(ℤ/p)[ω]` at an inert prime -/

/-- **S9a**, `p ∤ N(z)`: at an inert prime `p`, a nonzero `w = x + y ω` mod `p` has `N(w) = x² + x y + c y² ≠ 0`. If
`y = 0` this is VII.30; otherwise `r = -x y^(p-2)` would be a root of `X² - X + c` mod `p`. -/
theorem norm_ne_zero (hp : p.Prime) (hi : ELEM.IsInert c p) {w : ELEM.Fp2 c p} (hw : w ≠ 0) :
    QuadraticAlgebra.norm w ≠ 0 := by
  intro hN
  rw [QuadraticAlgebra.norm_def] at hN
  by_cases hy : w.im = 0
  · have hx : w.re * w.re = 0 := by
      rw [hy] at hN
      linear_combination hN
    apply hw
    rcases zmod_eq_zero_or_eq_zero hp hx with h | h <;> exact QuadraticAlgebra.ext h hy
  · obtain ⟨y', hy'⟩ : ∃ y', w.im * y' = 1 := ⟨_, zmod_mul_pow_sub_two hp hy⟩
    apply hi (-(w.re * y'))
    linear_combination y' ^ 2 * hN - (w.re * y' + (c : ZMod p) * (w.im * y' + 1)) * hy'

/-- **S9a** (proof §2): at an inert prime `p`, `z' = N(z)^(p-2) z̄` inverts a nonzero `z` mod `p`
(`z z' = N(z)^(p-1) = 1`). -/
theorem mul_norm_pow_mul_star (hp : p.Prime) (hi : ELEM.IsInert c p) {w : ELEM.Fp2 c p} (hw : w ≠ 0) :
    w * (algebraMap (ZMod p) (ELEM.Fp2 c p) (QuadraticAlgebra.norm w ^ (p - 2)) * star w) = 1 := by
  rw [mul_left_comm, ← algebraMap_norm_eq_mul_star, ← map_mul, mul_comm,
    zmod_mul_pow_sub_two hp (norm_ne_zero hp hi hw), map_one]

/-- S9a: at an inert prime, every nonzero element of `(ℤ/p)[ω]` has an inverse. -/
theorem exists_mul_eq_one (hp : p.Prime) (hi : ELEM.IsInert c p) {w : ELEM.Fp2 c p} (hw : w ≠ 0) :
    ∃ w' : ELEM.Fp2 c p, w * w' = 1 :=
  ⟨_, mul_norm_pow_mul_star hp hi hw⟩

/-- S9a: at an inert prime, `(ℤ/p)[ω]` has no zero divisors (multiply by the inverse `z'`). -/
theorem noZeroDivisors (hp : p.Prime) (hi : ELEM.IsInert c p) : NoZeroDivisors (ELEM.Fp2 c p) where
  eq_zero_or_eq_zero_of_mul_eq_zero {a b} h := by
    by_cases ha : a = 0
    · exact Or.inl ha
    · obtain ⟨a', ha'⟩ := exists_mul_eq_one hp hi ha
      right
      calc b = a' * a * b := by rw [mul_comm a', ha', one_mul]
        _ = 0 := by rw [mul_assoc, h, mul_zero]

/-- `(ℤ/p)[ω]` is not the zero ring. -/
theorem nontrivial_Fp2 (hp : p.Prime) : Nontrivial (ELEM.Fp2 c p) :=
  ⟨⟨0, 1, fun h => zmod_one_ne_zero hp (congrArg QuadraticAlgebra.re h).symm⟩⟩

/-! ## S9b and S9c over `(ℤ/p)[ω]` at an inert prime (no zero divisors by S9a) -/

/-- S9c, one step (proof §2): if `P(z) ≠ 0` and `(X - z)^k ∣ P H`, then `(X - z)^k ∣ H`. From `(X - z) ∣ P H`, the value
`P(z) H(z)` vanishes, so `H(z) = 0` and `H = (X - z) H'` (S9b, division by the monic `X - z`); the monic factor `X - z`
then cancels. -/
theorem X_sub_C_pow_dvd_of_dvd_mul (hp : p.Prime) (hi : ELEM.IsInert c p) {z : ELEM.Fp2 c p}
    {P : (ELEM.Fp2 c p)[X]} (hP : P.eval z ≠ 0) (k : ℕ) {H : (ELEM.Fp2 c p)[X]} (hk : (X - C z) ^ k ∣ P * H) :
    (X - C z) ^ k ∣ H := by
  have := noZeroDivisors hp hi
  induction k generalizing H with
  | zero => rw [pow_zero]; exact one_dvd _
  | succ k ih =>
    have h1 : X - C z ∣ P * H := (dvd_pow_self _ k.succ_ne_zero).trans hk
    rw [dvd_iff_isRoot, IsRoot.def, eval_mul] at h1
    obtain ⟨H', rfl⟩ := dvd_iff_isRoot.mpr ((mul_eq_zero.mp h1).resolve_left hP)
    obtain ⟨Q, hQ⟩ := hk
    have hc : (X - C z) ^ k ∣ P * H' := by
      refine ⟨Q, sub_eq_zero.mp ((monic_X_sub_C z).mul_right_eq_zero_iff.mp ?_)⟩
      linear_combination hQ
    rw [pow_succ']
    exact mul_dvd_mul_left _ (ih hc)

/-- **S9c** (proof §2, the root bound by induction on the points): if `(X - z)^k ∣ G` at every point `z` of `Z`, then
`∏_{z ∈ Z} (X - z)^k ∣ G`. -/
theorem prod_X_sub_C_pow_dvd (hp : p.Prime) (hi : ELEM.IsInert c p) (Z : Finset (ELEM.Fp2 c p)) (k : ℕ)
    {G : (ELEM.Fp2 c p)[X]} (h : ∀ z ∈ Z, (X - C z) ^ k ∣ G) : (∏ z ∈ Z, (X - C z) ^ k) ∣ G := by
  have := noZeroDivisors hp hi
  have := nontrivial_Fp2 (c := c) hp
  classical
  induction Z using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact one_dvd _
  | insert a s ha ih =>
    obtain ⟨H, hH⟩ := ih fun z hz => h z (Finset.mem_insert_of_mem hz)
    have hP : (∏ z ∈ s, (X - C z) ^ k).eval a ≠ 0 := by
      rw [eval_prod, Finset.prod_ne_zero_iff]
      intro z hz
      rw [eval_pow, eval_sub, eval_X, eval_C]
      have hne : a - z ≠ 0 := sub_ne_zero.mpr fun e => ha (e ▸ hz)
      clear ih h hH
      induction k with
      | zero => rw [pow_zero]; exact one_ne_zero
      | succ k ihk => rw [pow_succ]; exact mul_ne_zero ihk hne
    have ha' := h a (Finset.mem_insert_self a s)
    rw [hH] at ha'
    rw [Finset.prod_insert ha, hH, mul_comm ((X - C a) ^ k)]
    exact mul_dvd_mul_left _ (X_sub_C_pow_dvd_of_dvd_mul hp hi hP k ha')

/-- **S9c**, degree count: if `G ≠ 0` and `(X - z)^k ∣ G` at every point of `Z`, then `#Z · k ≤ deg G` (a monic
polynomial times a nonzero one has degree the sum of the degrees). -/
theorem card_mul_le_natDegree (hp : p.Prime) (hi : ELEM.IsInert c p) {G : (ELEM.Fp2 c p)[X]} (hG : G ≠ 0)
    (Z : Finset (ELEM.Fp2 c p)) (k : ℕ) (h : ∀ z ∈ Z, (X - C z) ^ k ∣ G) : Z.card * k ≤ G.natDegree := by
  have := nontrivial_Fp2 (c := c) hp
  obtain ⟨H, hH⟩ := prod_X_sub_C_pow_dvd hp hi Z k h
  have hmon : ∀ z ∈ Z, ((X - C z) ^ k).Monic := fun z _ => (monic_X_sub_C z).pow k
  have hH0 : H ≠ 0 := by
    rintro rfl
    exact hG (by rw [hH, mul_zero])
  have hdeg : ∀ z ∈ Z, ((X - C z) ^ k).natDegree = k := fun z _ => by
    rw [(monic_X_sub_C z).natDegree_pow, natDegree_X_sub_C, mul_one]
  rw [hH, (monic_prod_of_monic _ _ hmon).natDegree_mul' hH0, natDegree_prod_of_monic _ _ hmon,
    Finset.sum_congr rfl hdeg, Finset.sum_const, smul_eq_mul]
  exact Nat.le_add_right _ _

/-- `deg (X^n - X) = n` for `n ≥ 2`, over a nonzero commutative ring. -/
theorem natDegree_X_pow_sub_X {R : Type*} [CommRing R] [Nontrivial R] {n : ℕ} (hn : 1 < n) :
    (X ^ n - X : R[X]).natDegree = n := by
  rw [natDegree_sub_eq_left_of_natDegree_lt (by rw [natDegree_X, natDegree_X_pow]; exact hn), natDegree_X_pow]

/-- `X^n - X ≠ 0` for `n ≥ 2`, over a nonzero commutative ring. -/
theorem X_pow_sub_X_ne_zero {R : Type*} [CommRing R] [Nontrivial R] {n : ℕ} (hn : 1 < n) :
    (X ^ n - X : R[X]) ≠ 0 := by
  intro h
  have := natDegree_X_pow_sub_X (R := R) hn
  rw [h, natDegree_zero] at this
  omega

/-! ## S4b: Frobenius is conjugation mod an inert prime -/

/-- `ω̄ = 1 - ω` in `(ℤ/p)[ω]` (ELEM's `ELEM.star_omega_eq`, ELEM/Frobenius, re-proved without its section's `Fact`
arguments). -/
theorem star_omega (c p : ℕ) : star (ω : ELEM.Fp2 c p) = 1 - ω := by
  ext <;> simp

/-- `ω² = -c + ω` in `(ℤ/p)[ω]` (ELEM's `ELEM.omega_sq_eq`, ELEM/Frobenius, re-proved without its section's `Fact`
arguments). -/
theorem omega_sq (c p : ℕ) :
    (ω : ELEM.Fp2 c p) ^ 2 = algebraMap (ZMod p) (ELEM.Fp2 c p) (-(c : ZMod p)) + ω := by
  ext <;> simp [pow_two]

/-- The binomial step (S4a, S4b (1)): `(x + y)^p = x^p + y^p` in `(ℤ/p)[ω]` (Mathlib's `add_pow_char`; its
`Fact p.Prime` is passed as an explicit argument and never put in scope). -/
theorem add_pow_prime (hp : p.Prime) (x y : ELEM.Fp2 c p) : (x + y) ^ p = x ^ p + y ^ p :=
  @add_pow_char (ELEM.Fp2 c p) _ x y p ⟨hp⟩ (charP_Fp2 c p)

/-- S4b (2): `ω^p` is again a root of `X² - X + c` mod `p` (the calculation in ELEM's `ELEM.omega_pow_eq_star`,
ELEM/Frobenius). -/
theorem omega_pow_sq (hp : p.Prime) :
    ((ω : ELEM.Fp2 c p) ^ p) ^ 2 = algebraMap (ZMod p) (ELEM.Fp2 c p) (-(c : ZMod p)) + ω ^ p :=
  calc ((ω : ELEM.Fp2 c p) ^ p) ^ 2 = ((ω : ELEM.Fp2 c p) ^ 2) ^ p := by
        rw [← pow_mul, ← pow_mul, mul_comm]
    _ = (algebraMap (ZMod p) (ELEM.Fp2 c p) (-(c : ZMod p)) + ω) ^ p := by rw [omega_sq]
    _ = algebraMap (ZMod p) (ELEM.Fp2 c p) (-(c : ZMod p)) ^ p + (ω : ELEM.Fp2 c p) ^ p :=
        add_pow_prime hp _ _
    _ = _ := by rw [← map_pow, zmod_pow_prime hp]

/-- S4b (4): `ω^p ≠ ω`, else `X^p - X` would have the `p + 1` distinct roots `ℤ/p ∪ {ω}` (S9b, S9c). The argument is
ELEM's `ELEM.omega_pow_ne_omega` (ELEM/Frobenius), with S9b, S9c and the degree facts above in place of Mathlib's roots
multiset and its `FiniteField` degree lemmas. -/
theorem omega_pow_ne_omega (hp : p.Prime) (hi : ELEM.IsInert c p) : (ω : ELEM.Fp2 c p) ^ p ≠ ω := by
  intro h
  have := nontrivial_Fp2 (c := c) hp
  have : NeZero p := ⟨hp.ne_zero⟩
  classical
  set ι := algebraMap (ZMod p) (ELEM.Fp2 c p)
  have hnot : (ω : ELEM.Fp2 c p) ∉ Finset.univ.image ι := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro x hx
    have := congrArg QuadraticAlgebra.im hx
    rw [show (ι x).im = 0 from rfl, im_omega] at this
    exact zmod_one_ne_zero hp this.symm
  set Z : Finset (ELEM.Fp2 c p) := insert ω (Finset.univ.image ι)
  have hcard : Z.card = p + 1 := by
    rw [Finset.card_insert_of_notMem hnot, Finset.card_image_of_injective _ algebraMap_injective,
      Finset.card_univ, ZMod.card]
  have hroot : ∀ z ∈ Z, (X - C z) ^ 1 ∣ (X ^ p - X : (ELEM.Fp2 c p)[X]) := by
    intro z hz
    rw [pow_one, dvd_iff_isRoot, IsRoot.def, eval_sub, eval_pow, eval_X, sub_eq_zero]
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact h
    · obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hz
      rw [← map_pow, zmod_pow_prime hp]
  have := card_mul_le_natDegree hp hi (X_pow_sub_X_ne_zero hp.one_lt) Z 1 hroot
  rw [hcard, mul_one, natDegree_X_pow_sub_X hp.one_lt] at this
  omega

/-- S4b (3)-(5): `ω^p = ω̄` in `(ℤ/p)[ω]`: `(ω^p - ω)(ω^p - ω̄) = 0`, S9a, and `ω^p ≠ ω`. The argument is ELEM's
`ELEM.omega_pow_eq_star` (ELEM/Frobenius), with S9a's `noZeroDivisors` in place of the field. -/
theorem omega_pow_eq_star (hp : p.Prime) (hi : ELEM.IsInert c p) : (ω : ELEM.Fp2 c p) ^ p = star ω := by
  have := noZeroDivisors hp hi
  have hprod : ((ω : ELEM.Fp2 c p) ^ p - ω) * (ω ^ p - star ω) = 0 := by
    rw [star_omega]
    linear_combination omega_pow_sq (c := c) hp - omega_sq c p
  rcases mul_eq_zero.mp hprod with h | h
  · exact absurd (sub_eq_zero.mp h) (omega_pow_ne_omega hp hi)
  · exact sub_eq_zero.mp h

/-- Frobenius is conjugation on `(ℤ/p)[ω]` at an inert prime: `w^p = w̄` (S4b (5), with Fermat S4a). The argument is
ELEM's `ELEM.pow_char_eq_star` (ELEM/Frobenius). -/
theorem pow_eq_star (hp : p.Prime) (hi : ELEM.IsInert c p) (w : ELEM.Fp2 c p) : w ^ p = star w := by
  have hw : w = algebraMap (ZMod p) (ELEM.Fp2 c p) w.re + algebraMap (ZMod p) (ELEM.Fp2 c p) w.im * ω := by
    ext <;> simp
  rw [hw, add_pow_prime hp, mul_pow, ← map_pow, ← map_pow, zmod_pow_prime hp, zmod_pow_prime hp,
    omega_pow_eq_star hp hi]
  ext <;> simp

/-- **H2, S4b (proof §2)**: Frobenius at an inert prime is conjugation. For a prime `p` with `ELEM.IsInert c p`
(including `p = 2`) and every `z ∈ ℤ[ω]`, `p ∣ z^p - z̄`. The statement is ELEM's `ELEM.frobenius_dvd`; the congruence is
van Dijk's (hexagon 2610.00568v1, p. 1, (2)); the proof is proof §2's route through S9a-S9c, with no field. -/
theorem frobenius_dvd (hp : p.Prime) (hi : ELEM.IsInert c p) (z : ELEM.OK c) :
    (p : ELEM.OK c) ∣ z ^ p - star z := by
  apply natCast_dvd_of_redHom_eq_zero
  rw [map_sub, map_pow, redHom_star, pow_eq_star hp hi, sub_self]

end HIST1.Route
