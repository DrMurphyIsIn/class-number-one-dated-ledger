import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# HIST1.Forms.Basic: binary quadratic forms as integer triples

Transcribes proof v3.2 (proof.md eeb7fdaf) §0 (the statement) and the Setting and Step 2 of §1 (H1). Our own
expression of the classical argument; Step 2 is van Dijk's (hexagon:2610.00568v1, p. 1, (1)), credited there.

A form is a triple `(a, b, c)`, standing for `a x² + b x y + c y²`. `PEquiv a b c a' b' c'` says that the substitution
`(x, y) ↦ (α x + β y, γ x + δ y)` of determinant one carries `(a, b, c)` to `(a', b', c')`, written as an identity of
values; `pequiv_iff_coeffs` turns it into the three coefficient equations of the challenge statement.

`OneClass q` is the left side of `HIST1.forms_classNumber_eq_one_iff`, word for word.

Main facts:
* `PEquiv.exists_value`: a form properly equivalent to `(a', b', c')` has its first coefficient among the values of
  `(a', b', c')` (Step 2: the inverse substitution evaluated at `(1, 0)`);
* `le_four_mul_of_prime_eq`: a prime value of the principal form is at least `q / 4` (the Setting);
* `exists_principal_value_of_oneClass`, `le_four_mul_of_oneClass`: under `OneClass q`, a prime `p` that is the first
  coefficient of a primitive form of discriminant `-q` is a value of the principal form, hence `q ≤ 4 p`.
-/

set_option autoImplicit false

namespace HIST1.Forms

/-- The left side of `HIST1.forms_classNumber_eq_one_iff`, as a predicate on `q`: every primitive positive definite
triple of discriminant `-q` is carried to the principal triple `(1, q % 2, (q % 2 + q) / 4)` by a substitution of
determinant one. -/
def OneClass (q : ℕ) : Prop :=
  ∀ a b c : ℤ, b ^ 2 - 4 * a * c = -(q : ℤ) → 0 < a → Int.gcd a (Int.gcd b c) = 1 →
    ∃ α β γ δ : ℤ, α * δ - β * γ = 1 ∧
      a * α ^ 2 + b * α * γ + c * γ ^ 2 = 1 ∧
      2 * a * α * β + b * (α * δ + β * γ) + 2 * c * γ * δ = (q : ℤ) % 2 ∧
      a * β ^ 2 + b * β * δ + c * δ ^ 2 = ((q : ℤ) % 2 + q) / 4

/-- `(a, b, c)` is carried to `(a', b', c')` by the substitution `(x, y) ↦ (α x + β y, γ x + δ y)` of determinant
one. -/
def PEquiv (a b c a' b' c' : ℤ) : Prop :=
  ∃ α β γ δ : ℤ, α * δ - β * γ = 1 ∧ ∀ x y : ℤ,
    a * (α * x + β * y) ^ 2 + b * (α * x + β * y) * (γ * x + δ * y) + c * (γ * x + δ * y) ^ 2 =
      a' * x ^ 2 + b' * x * y + c' * y ^ 2

theorem PEquiv.refl (a b c : ℤ) : PEquiv a b c a b c :=
  ⟨1, 0, 0, 1, by ring, fun x y => by ring⟩

/-- Composition of substitutions. -/
theorem PEquiv.trans {a b c a' b' c' a'' b'' c'' : ℤ} (h : PEquiv a b c a' b' c')
    (h' : PEquiv a' b' c' a'' b'' c'') : PEquiv a b c a'' b'' c'' := by
  obtain ⟨α, β, γ, δ, hd, hf⟩ := h
  obtain ⟨α', β', γ', δ', hd', hf'⟩ := h'
  refine ⟨α * α' + β * γ', α * β' + β * δ', γ * α' + δ * γ', γ * β' + δ * δ', ?_, fun x y => ?_⟩
  · linear_combination (α' * δ' - β' * γ') * hd + hd'
  · linear_combination hf (α' * x + β' * y) (γ' * x + δ' * y) + hf' x y

/-- Rewriting the target triple along equalities. -/
theorem PEquiv.of_eq {a b c a' b' c' a'' b'' c'' : ℤ} (h : PEquiv a b c a' b' c') (h1 : a' = a'')
    (h2 : b' = b'') (h3 : c' = c'') : PEquiv a b c a'' b'' c'' := by
  subst h1 h2 h3
  exact h

/-- The translation `(x, y) ↦ (x + k y, y)`. -/
theorem PEquiv.translate (a b c k : ℤ) : PEquiv a b c a (b + 2 * a * k) (a * k ^ 2 + b * k + c) :=
  ⟨1, k, 0, 1, by ring, fun x y => by ring⟩

/-- The rotation `(x, y) ↦ (-y, x)`. -/
theorem PEquiv.swap (a b c : ℤ) : PEquiv a b c c (-b) a :=
  ⟨0, -1, 1, 0, by ring, fun x y => by ring⟩

/-- The identity of values is equivalent to the three coefficient equations of the challenge statement. -/
theorem pequiv_iff_coeffs (a b c a' b' c' : ℤ) :
    PEquiv a b c a' b' c' ↔ ∃ α β γ δ : ℤ, α * δ - β * γ = 1 ∧
      a * α ^ 2 + b * α * γ + c * γ ^ 2 = a' ∧
      2 * a * α * β + b * (α * δ + β * γ) + 2 * c * γ * δ = b' ∧
      a * β ^ 2 + b * β * δ + c * δ ^ 2 = c' := by
  constructor
  · rintro ⟨α, β, γ, δ, hd, hf⟩
    refine ⟨α, β, γ, δ, hd, ?_, ?_, ?_⟩
    · linear_combination hf 1 0
    · linear_combination hf 1 1 - hf 1 0 - hf 0 1
    · linear_combination hf 0 1
  · rintro ⟨α, β, γ, δ, hd, h1, h2, h3⟩
    exact ⟨α, β, γ, δ, hd, fun x y => by linear_combination x ^ 2 * h1 + x * y * h2 + y ^ 2 * h3⟩

/-- `OneClass q` in terms of `PEquiv`. -/
theorem oneClass_iff (q : ℕ) :
    OneClass q ↔ ∀ a b c : ℤ, b ^ 2 - 4 * a * c = -(q : ℤ) → 0 < a → Int.gcd a (Int.gcd b c) = 1 →
      PEquiv a b c 1 ((q : ℤ) % 2) (((q : ℤ) % 2 + q) / 4) := by
  simp only [OneClass, pequiv_iff_coeffs]

/-- **H1 Step 2 (S1a).** If `(a, b, c)` is carried to `(a', b', c')` by `M` of determinant one, then `a` is the value
of `(a', b', c')` at `(δ, -γ)`, the first column of `M⁻¹`. -/
theorem PEquiv.exists_value {a b c a' b' c' : ℤ} (h : PEquiv a b c a' b' c') :
    ∃ u v : ℤ, a = a' * u ^ 2 + b' * u * v + c' * v ^ 2 := by
  obtain ⟨α, β, γ, δ, hd, hf⟩ := h
  exact ⟨δ, -γ, by linear_combination hf δ (-γ) - a * (α * δ - β * γ + 1) * hd⟩

/-- A prime is not the square of an integer. -/
theorem prime_ne_sq {p : ℕ} (hp : p.Prime) (u : ℤ) : (p : ℤ) ≠ u ^ 2 := by
  intro h
  have h' : p = u.natAbs * u.natAbs := by
    have : ((u.natAbs * u.natAbs : ℕ) : ℤ) = u ^ 2 := by
      rw [Nat.cast_mul, Int.natAbs_mul_self', sq]
    exact_mod_cast h.trans this.symm
  have h2 := hp.two_le
  rcases hp.eq_one_or_self_of_dvd u.natAbs (Dvd.intro _ h'.symm) with h1 | h1
  · rw [h1] at h'
    omega
  · rw [h1] at h'
    nlinarith

/-- **H1 Setting.** For `q ≡ 0, 3 (mod 4)`, a prime value of the principal triple `(1, q % 2, (q % 2 + q) / 4)` is at
least `q / 4`: `4 f(u, v) = (2 u + (q % 2) v)² + q v²`, and `v ≠ 0` because a prime is not a square. -/
theorem le_four_mul_of_prime_eq {q p : ℕ} (hq : q % 4 = 0 ∨ q % 4 = 3) (hp : p.Prime) {u v : ℤ}
    (h : (p : ℤ) = 1 * u ^ 2 + (q : ℤ) % 2 * u * v + ((q : ℤ) % 2 + q) / 4 * v ^ 2) : (q : ℤ) ≤ 4 * p := by
  have ht : (q : ℤ) % 2 * ((q : ℤ) % 2) = (q : ℤ) % 2 := by
    rcases hq with hq | hq
    · have : (q : ℤ) % 2 = 0 := by omega
      rw [this]; norm_num
    · have : (q : ℤ) % 2 = 1 := by omega
      rw [this]; norm_num
  have hc : 4 * (((q : ℤ) % 2 + q) / 4) = (q : ℤ) % 2 + q := by omega
  have key : 4 * (p : ℤ) = (2 * u + (q : ℤ) % 2 * v) ^ 2 + q * v ^ 2 := by
    linear_combination 4 * h + v ^ 2 * hc - v ^ 2 * ht
  by_cases hv : v = 0
  · subst hv
    exact absurd (by linear_combination h) (prime_ne_sq hp u)
  · have hv2 : 0 < v ^ 2 := lt_of_le_of_ne (sq_nonneg v) (Ne.symm (pow_ne_zero 2 hv))
    have hv1 : 1 ≤ v ^ 2 := by linarith
    have hq0 : (0 : ℤ) ≤ q := by positivity
    nlinarith [sq_nonneg (2 * u + (q : ℤ) % 2 * v), mul_le_mul_of_nonneg_left hv1 hq0]

/-- **H1 Step 2.** Under `OneClass q`: if a prime `p` is the first coefficient of a primitive triple `(p, b, c)` of
discriminant `-q`, then `p` is a value of the principal triple. -/
theorem exists_principal_value_of_oneClass {q : ℕ} (h : OneClass q) {p : ℕ} (hp : p.Prime) {b c : ℤ}
    (hd : b ^ 2 - 4 * p * c = -(q : ℤ)) (hg : Int.gcd p (Int.gcd b c) = 1) :
    ∃ u v : ℤ, (p : ℤ) = 1 * u ^ 2 + (q : ℤ) % 2 * u * v + ((q : ℤ) % 2 + q) / 4 * v ^ 2 :=
  ((oneClass_iff q).1 h p b c hd (by exact_mod_cast hp.pos) hg).exists_value

/-- **H1 Step 2, contrapositive form.** Under `OneClass q` with `q ≡ 0, 3 (mod 4)`: a prime `p` that is the first
coefficient of a primitive triple of discriminant `-q` satisfies `q ≤ 4 p`. -/
theorem le_four_mul_of_oneClass {q : ℕ} (hq : q % 4 = 0 ∨ q % 4 = 3) (h : OneClass q) {p : ℕ} (hp : p.Prime)
    {b c : ℤ} (hd : b ^ 2 - 4 * p * c = -(q : ℤ)) (hg : Int.gcd p (Int.gcd b c) = 1) : (q : ℤ) ≤ 4 * p := by
  obtain ⟨u, v, huv⟩ := exists_principal_value_of_oneClass h hp hd hg
  exact le_four_mul_of_prime_eq hq hp huv

/-- A triple `(p, b, c)` with `p` prime is primitive unless `p` divides both `b` and `c`. -/
theorem gcd_eq_one_of_prime {p : ℕ} (hp : p.Prime) {b c : ℤ} (h : ¬ ((p : ℤ) ∣ b ∧ (p : ℤ) ∣ c)) :
    Int.gcd (p : ℤ) (Int.gcd b c) = 1 := by
  have hd : Int.gcd (p : ℤ) (Int.gcd b c) ∣ p :=
    Int.natCast_dvd_natCast.mp (Int.gcd_dvd_left (p : ℤ) (Int.gcd b c : ℤ))
  rcases hp.eq_one_or_self_of_dvd _ hd with h1 | h1
  · exact h1
  · exfalso
    apply h
    have h2 : (p : ℤ) ∣ (Int.gcd b c : ℤ) := by
      have := Int.gcd_dvd_right (p : ℤ) (Int.gcd b c : ℤ)
      rwa [h1] at this
    exact ⟨h2.trans (Int.gcd_dvd_left b c), h2.trans (Int.gcd_dvd_right b c)⟩

end HIST1.Forms
