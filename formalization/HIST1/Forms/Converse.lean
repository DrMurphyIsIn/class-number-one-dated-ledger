import HIST1.Forms.Basic
import Mathlib.Data.Finset.Insert

/-!
# HIST1.Forms.Converse: each of the nine has one proper class (Lagrange reduction)

Transcribes proof v3.2 (proof.md eeb7fdaf) §9.3 (H9, converse; ledger S1b). Our own expression of Lagrange's
reduction:

* `exists_reduced`: every positive definite triple is properly equivalent to a triple with `|b| ≤ a ≤ c` and the same
  discriminant (translate `b` into `[-a, a)`, and rotate `(a, b, c) ↦ (c, -b, a)` while `c < a`; `a` decreases);
* for a reduced triple of discriminant `-q`, `3 a² ≤ q`, so `a ≤ 7` and `|b| ≤ 7` for `q ≤ 163`;
* `reduced_table` (one `decide`, KT (4) allowed site "the Lagrange-reduction converse for the nine"): for each of the
  nine, the only reduced triples have `a = 1` and `|b| = q % 2`;
* `(1, -1, c)` goes to `(1, 1, c)` by `(x, y) ↦ (x + y, y)` (the weak normalisation of §9.3).

The decide table is §9.3's hand list read as a statement; the weak normalisation `|b| ≤ a ≤ c` is used, and the case
`b = -1` is closed by the translation, as §9.3 says.
-/

set_option autoImplicit false

namespace HIST1.Forms

/-- **Lagrange reduction (S1b).** Every positive definite triple is properly equivalent to a reduced triple
(`-a ≤ b ≤ a ≤ c`, `0 < a`) of the same discriminant. By induction on a bound `n` for `a`. -/
theorem exists_reduced (n : ℕ) : ∀ a b c : ℤ, a.toNat ≤ n → 0 < a → b ^ 2 - 4 * a * c < 0 →
    ∃ a' b' c' : ℤ, PEquiv a b c a' b' c' ∧ b' ^ 2 - 4 * a' * c' = b ^ 2 - 4 * a * c ∧
      0 < a' ∧ -a' ≤ b' ∧ b' ≤ a' ∧ a' ≤ c' := by
  induction n with
  | zero =>
    intro a b c hn ha _
    omega
  | succ n ih =>
    intro a b c hn ha hdisc
    -- translate: b₁ = b - 2 a t with t = (b + a) / (2 a), so that b₁ = (b + a) % (2 a) - a ∈ [-a, a)
    obtain ⟨t, ht⟩ : ∃ t : ℤ, t = (b + a) / (2 * a) := ⟨_, rfl⟩
    have h2a : 0 < 2 * a := by omega
    have hr0 := Int.emod_nonneg (b + a) (ne_of_gt h2a)
    have hr1 := Int.emod_lt_of_pos (b + a) h2a
    have hdm := Int.mul_ediv_add_emod (b + a) (2 * a)
    rw [← ht] at hdm
    have hT := PEquiv.translate a b c (-t)
    have hb₁ : -a ≤ b + 2 * a * -t ∧ b + 2 * a * -t ≤ a := by
      constructor <;> nlinarith
    have hd₁ : (b + 2 * a * -t) ^ 2 - 4 * a * (a * (-t) ^ 2 + b * (-t) + c) = b ^ 2 - 4 * a * c := by ring
    by_cases hac : a ≤ a * (-t) ^ 2 + b * (-t) + c
    · exact ⟨_, _, _, hT, hd₁, ha, hb₁.1, hb₁.2, hac⟩
    · -- rotate (a, b₁, c₁) ↦ (c₁, -b₁, a), with 0 < c₁ < a
      push Not at hac
      have hc₁ : 0 < a * (-t) ^ 2 + b * (-t) + c := by
        by_contra hc
        push Not at hc
        nlinarith [sq_nonneg (b + 2 * a * -t), mul_nonpos_iff.2 (Or.inl ⟨ha.le, hc⟩)]
      obtain ⟨a', b', c', he, hd', hrest⟩ :=
        ih (a * (-t) ^ 2 + b * (-t) + c) (-(b + 2 * a * -t)) a (by omega) hc₁ (by nlinarith)
      refine ⟨a', b', c', hT.trans ((PEquiv.swap _ _ _).trans he), ?_, hrest⟩
      rw [hd', ← hd₁]
      ring

/-- **§9.3 table** (KT (4) decide site F-D1). For each of the nine, a reduced triple `(A, ±B, c)` of discriminant `-q`
(`B ≤ A`, `3 A² ≤ q`, `4 A ∣ B² + q`; `A < 8` and `B < 8` follow from `q ≤ 163`) has `A = 1` and `B = q % 2`. -/
theorem reduced_table : ∀ q ∈ ([3, 4, 7, 8, 11, 19, 43, 67, 163] : List ℕ), ∀ A < 8, ∀ B < 8,
    (B ≤ A ∧ 0 < A ∧ 3 * A * A ≤ q ∧ 4 * A ∣ B * B + q) → A = 1 ∧ B = q % 2 := by
  decide

/-- **Converse (§9.3).** For each of the nine, every positive definite triple of discriminant `-q` is properly
equivalent to the principal triple (primitivity is not needed). -/
theorem oneClass_of_mem_nine {q : ℕ} (hq : q ∈ ({3, 4, 7, 8, 11, 19, 43, 67, 163} : Finset ℕ)) :
    OneClass q := by
  rw [oneClass_iff]
  intro a b c hd ha _
  have hq' : 3 ≤ q ∧ q ≤ 163 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    omega
  obtain ⟨a', b', c', he, hd', ha', hb1, hb2, hac⟩ :=
    exists_reduced a.toNat a b c le_rfl ha (by rw [hd]; omega)
  rw [hd] at hd'
  -- 3 a'² ≤ q, so a' ≤ 7
  have h3 : 3 * a' * a' ≤ q := by nlinarith
  have ha7 : a' < 8 := by nlinarith
  -- move to ℕ and read the table
  have hA : ((a'.toNat : ℕ) : ℤ) = a' := Int.toNat_of_nonneg ha'.le
  have hB : ((b'.natAbs * b'.natAbs : ℕ) : ℤ) = b' * b' := by
    rw [Nat.cast_mul, Int.natAbs_mul_self']
  have hdvd : 4 * a'.toNat ∣ b'.natAbs * b'.natAbs + q := by
    have : ((4 * a'.toNat : ℕ) : ℤ) ∣ ((b'.natAbs * b'.natAbs + q : ℕ) : ℤ) := by
      rw [Nat.cast_add, hB, Nat.cast_mul, hA]
      exact ⟨c', by linear_combination hd'⟩
    exact_mod_cast this
  have h3' : 3 * a'.toNat * a'.toNat ≤ q := by
    have : ((3 * a'.toNat * a'.toNat : ℕ) : ℤ) ≤ q := by
      push_cast
      rw [hA]
      exact h3
    exact_mod_cast this
  have hqL : q ∈ ([3, 4, 7, 8, 11, 19, 43, 67, 163] : List ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false]
    omega
  obtain ⟨hA1, hB1⟩ :=
    reduced_table q hqL a'.toNat (by omega) b'.natAbs (by omega) ⟨by omega, by omega, h3', hdvd⟩
  have ha1 : a' = 1 := by omega
  subst ha1
  have hb' : b' = (q : ℤ) % 2 ∨ (b' = -1 ∧ (q : ℤ) % 2 = 1) := by omega
  rcases hb' with hb' | ⟨hb', hq2⟩
  · subst hb'
    refine he.of_eq rfl rfl ?_
    have hsq : ((q : ℤ) % 2) ^ 2 = (q : ℤ) % 2 := by
      rcases Int.emod_two_eq_zero_or_one (q : ℤ) with h | h <;> rw [h] <;> norm_num
    rw [hsq] at hd'
    omega
  · subst hb'
    refine he.trans ((PEquiv.translate 1 (-1) c' 1).of_eq rfl ?_ ?_)
    · rw [hq2]
      norm_num
    · norm_num at hd'
      rw [hq2]
      omega

end HIST1.Forms
