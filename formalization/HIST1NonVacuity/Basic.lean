import Mathlib
import ELEM.Defs
import HIST1.Hyp

/-!
# HIST-1 non-vacuity checks, part 1 (KT-HIST1 v1 item (0); REVIEW Part 10 O5(a))

TEXT DRAFT v2 (proofs filled; statements unchanged from 814c2236) for bb's F0 review. Not yet compiled. Imports Mathlib, the vendored `ELEM.Defs` and the
definition-only module `HIST1.Hyp` (which itself imports Mathlib and `ELEM.Defs` only); never a challenge module, never
HIST1.Main, never a control. Outside the Comparator surface. Every proof below is to be
kernel-checked at the bb-OKed F0 compile; KT (0) is met only by the compiled file with the standard three axioms (READING R-F0-NV).

(N1) `Int.IsFundamentalDiscr (-q)` holds at each of the nine and at 15, 20, 23, 24, and fails at 12, 16, 27, 28 and at
     q ≡ 1, 2 (mod 4). Route per READING R-F0-DEC: rewrite with `Int.isFundamentalDiscr_iff_squarefree` (or the
     `_four_mul` forms), move `Squarefree` to ℕ by `Int.squarefree_natAbs`, then kernel `decide`; the mod-4 item from
     `IsFundamentalDiscr.emod_four_eq_zero_or_one` and `omega`.
(N2) The Main left side fails at q = 23: 8 (2 x^2 + x y + 3 y^2) = (4 x + y)^2 + 23 y^2 never equals 8.
(N3) The `0 < a` clause matters: at q = 3 the form (-1, 1, -1) takes no positive value.
(N4) `HIST1.Hyp 59` fails: 3 is not inert for q = 59 (X^2 - X + 15 ≡ X (X - 1) mod 3), and 4 * 3 < 59.
-/

set_option autoImplicit false

namespace HIST1NonVacuity

/-- The Main left-hand side, as a predicate on q (copied from the challenge statement fcab862a; `Solution.oneClass_iff`
kernel-checks that it is the solution's left side). -/
def OneClass (q : ℕ) : Prop :=
  ∀ a b c : ℤ, b ^ 2 - 4 * a * c = -(q : ℤ) → 0 < a → Int.gcd a (Int.gcd b c) = 1 →
    ∃ α β γ δ : ℤ, α * δ - β * γ = 1 ∧
      a * α ^ 2 + b * α * γ + c * γ ^ 2 = 1 ∧
      2 * a * α * β + b * (α * δ + β * γ) + 2 * c * γ * δ = (q : ℤ) % 2 ∧
      a * β ^ 2 + b * β * δ + c * δ ^ 2 = ((q : ℤ) % 2 + q) / 4

/-! ## Helpers (proof-only; statements below are unchanged from 814c2236) -/

private theorem fund_of_one {D : ℤ} {k : ℕ} (h4 : D % 4 = 1) (hk : D.natAbs = k) (hs : Squarefree k) :
    Int.IsFundamentalDiscr D :=
  Int.isFundamentalDiscr_iff_squarefree.2 (Or.inl ⟨h4, Int.squarefree_natAbs.mp (hk ▸ hs)⟩)

private theorem fund_of_zero {D : ℤ} {k : ℕ} (h4 : D % 4 = 0) (hk : (D / 4).natAbs = k) (hs : Squarefree k)
    (hm : D / 4 % 4 = 2 ∨ D / 4 % 4 = 3) : Int.IsFundamentalDiscr D :=
  Int.isFundamentalDiscr_iff_squarefree.2 (Or.inr ⟨h4, Int.squarefree_natAbs.mp (hk ▸ hs), hm⟩)

/-- Squarefree for a small numeral, via the `Nat.primeFactorsList` simproc and `decide` on the list. -/
macro "sqf_tac" : tactic =>
  `(tactic| exact (Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)).2
      (by simp only [Nat.primeFactorsList_ofNat]; decide))

/-! ## (N1) fundamental discriminants -/

theorem fund_nine : ∀ q ∈ ({3, 4, 7, 8, 11, 19, 43, 67, 163} : Finset ℕ), Int.IsFundamentalDiscr (-(q : ℤ)) := by
  intro q hq
  simp only [Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact fund_of_one (k := 3) (by decide) (by decide) (by sqf_tac)
  · exact fund_of_zero (k := 1) (by decide) (by decide) squarefree_one (by decide)
  · exact fund_of_one (k := 7) (by decide) (by decide) (by sqf_tac)
  · exact fund_of_zero (k := 2) (by decide) (by decide) (by sqf_tac) (by decide)
  · exact fund_of_one (k := 11) (by decide) (by decide) (by sqf_tac)
  · exact fund_of_one (k := 19) (by decide) (by decide) (by sqf_tac)
  · exact fund_of_one (k := 43) (by decide) (by decide) (by sqf_tac)
  · exact fund_of_one (k := 67) (by decide) (by decide) (by sqf_tac)
  · exact fund_of_one (k := 163) (by decide) (by decide) (by sqf_tac)

theorem fund_others : ∀ q ∈ ({15, 20, 23, 24} : Finset ℕ), Int.IsFundamentalDiscr (-(q : ℤ)) := by
  intro q hq
  simp only [Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact fund_of_one (k := 15) (by decide) (by decide) (by sqf_tac)
  · exact fund_of_zero (k := 5) (by decide) (by decide) (by sqf_tac) (by decide)
  · exact fund_of_one (k := 23) (by decide) (by decide) (by sqf_tac)
  · exact fund_of_zero (k := 6) (by decide) (by decide) (by sqf_tac) (by decide)

theorem not_fund_examples : ∀ q ∈ ({12, 16, 27, 28} : Finset ℕ), ¬ Int.IsFundamentalDiscr (-(q : ℤ)) := by
  intro q hq
  simp only [Finset.mem_insert, Finset.mem_singleton] at hq
  rw [Int.isFundamentalDiscr_iff_squarefree]
  rcases hq with rfl | rfl | rfl | rfl
  · rintro (⟨h, -⟩ | ⟨-, -, h⟩) <;> revert h <;> decide
  · rintro (⟨h, -⟩ | ⟨-, -, h⟩) <;> revert h <;> decide
  · rintro (⟨-, h⟩ | ⟨h, -⟩)
    · have h' : Squarefree (27 : ℕ) := by simpa using Int.squarefree_natAbs.mpr h
      rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)] at h'
      simp only [Nat.primeFactorsList_ofNat] at h'
      exact absurd h' (by decide)
    · revert h; decide
  · rintro (⟨h, -⟩ | ⟨-, -, h⟩) <;> revert h <;> decide

theorem not_fund_mod4 (q : ℕ) (h : q % 4 = 1 ∨ q % 4 = 2) : ¬ Int.IsFundamentalDiscr (-(q : ℤ)) := by
  intro hf
  have := hf.emod_four_eq_zero_or_one
  omega

/-! ## (N2) the left side is not always true -/

/-- At q = 23 the form (2, 1, 3) is primitive, positive definite, of discriminant -23, and not properly equivalent to
the principal form: it never represents 1. -/
theorem not_oneClass_23 : ¬ OneClass 23 := by
  intro h
  obtain ⟨α, β, γ, δ, -, h1, -, -⟩ := h 2 1 3 (by norm_num) (by norm_num) (by decide)
  have h8 : (4 * α + γ) ^ 2 + 23 * γ ^ 2 = 8 := by linear_combination 8 * h1
  have hlt : γ ^ 2 < 1 := by nlinarith [sq_nonneg (4 * α + γ)]
  have hz : γ ^ 2 = 0 := by nlinarith [sq_nonneg γ]
  have hγ : γ = 0 := pow_eq_zero_iff (two_ne_zero) |>.mp hz
  subst hγ
  have h2 : 2 * α ^ 2 = 1 := by linarith
  have h3 := congrArg (· % 2) h2
  simp [Int.mul_emod_right] at h3

/-! ## (N3) the positive-definiteness clause is needed -/

/-- The challenge comment "Without 0 < a the left side is false for every q" reads: for every q with
Int.IsFundamentalDiscr (-q), indeed for every q ≡ 0, 3 (mod 4). For q ≡ 1, 2 (mod 4) no triple has discriminant -q, so
the left side holds vacuously (READING R-F0-C2). The witness at q = 3: the form (-1, 1, -1) takes no positive value. -/
theorem neg_form_not_principal_3 :
    ¬ ∃ α β γ δ : ℤ, α * δ - β * γ = 1 ∧
      (-1) * α ^ 2 + 1 * α * γ + (-1) * γ ^ 2 = 1 ∧
      2 * (-1) * α * β + 1 * (α * δ + β * γ) + 2 * (-1) * γ * δ = (3 : ℤ) % 2 ∧
      (-1) * β ^ 2 + 1 * β * δ + (-1) * δ ^ 2 = ((3 : ℤ) % 2 + 3) / 4 := by
  rintro ⟨α, β, γ, δ, -, h, -, -⟩
  nlinarith [sq_nonneg (α - γ), sq_nonneg α, sq_nonneg γ]

/-! ## (N4) HIST1.Hyp is not always true -/

theorem not_hyp_59 : ¬ HIST1.Hyp 59 := by
  intro h
  have hi := h.inert_of_lt 3 Nat.prime_three (by norm_num)
  exact hi 0 (by unfold ELEM.cq; decide)

end HIST1NonVacuity
