import ELEM.Defs
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# HIST1.Matrix.Embedding: `|z|² = N(z)` (proof §2 "Arithmetic of O" and §6)

For `c ≥ 1`, `ψ = (1 + i √(4c - 1))/2` satisfies `ψ² = ψ - c`, so `QuadraticAlgebra.lift` gives a ring map
`emb : OK c → ℂ`, `x + y ω ↦ x + y ψ`, with `|emb z|² = x² + x y + c y² = N(z)` and `|emb z̄| = |emb z|`. This is the
modulus `|z|` of proof §6 (for `c = cq q`, `ψ = (1 + √-q)/2`). Also `N(z) > 0` for `z ≠ 0` (proof §2: `N(z) = 0` iff
`z = 0`; `4N = (2a + b)² + (4c - 1) b²`).

The embedding and the modulus identity are ELEM's (ELEM/Size/Embedding.lean), re-proved here under `HIST1.VD` and
credited; ELEM's module is not vendored.
-/

set_option autoImplicit false

open QuadraticAlgebra

namespace HIST1.VD

/-- `ψ = (1 + i √(4c - 1))/2`, a root of `X² - X + c`. -/
noncomputable def psi (c : ℕ) : ℂ := ⟨1 / 2, Real.sqrt (4 * c - 1) / 2⟩

theorem psi_mul_psi {c : ℕ} (hc : 1 ≤ c) :
    psi c * psi c = (-(c : ℤ)) • (1 : ℂ) + (1 : ℤ) • psi c := by
  have hc' : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have hs : Real.sqrt (4 * c - 1) * Real.sqrt (4 * c - 1) = 4 * c - 1 :=
    Real.mul_self_sqrt (by linarith)
  apply Complex.ext
  · simp [psi, zsmul_eq_mul]
    linarith
  · simp [psi, zsmul_eq_mul]
    ring

/-- The complex embedding `OK c → ℂ`, `ω ↦ ψ`. -/
noncomputable def emb (c : ℕ) (hc : 1 ≤ c) : ELEM.OK c →ₐ[ℤ] ℂ :=
  QuadraticAlgebra.lift ⟨psi c, psi_mul_psi hc⟩

theorem emb_apply {c : ℕ} (hc : 1 ≤ c) (z : ELEM.OK c) :
    emb c hc z = (z.re : ℂ) + (z.im : ℂ) * psi c := by
  simp [emb, zsmul_eq_mul]

/-- `|emb z|² = N(z)`. -/
theorem norm_emb_sq {c : ℕ} (hc : 1 ≤ c) (z : ELEM.OK c) :
    ‖emb c hc z‖ ^ 2 = ((QuadraticAlgebra.norm z : ℤ) : ℝ) := by
  have hc' : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have hs : Real.sqrt (4 * c - 1) * Real.sqrt (4 * c - 1) = 4 * c - 1 :=
    Real.mul_self_sqrt (by linarith)
  rw [← Complex.normSq_eq_norm_sq, emb_apply, Complex.normSq_apply, QuadraticAlgebra.norm_def]
  simp only [psi, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.intCast_re, Complex.intCast_im]
  push_cast
  linear_combination ((z.im : ℝ) ^ 2 / 4) * hs

theorem norm_emb_star {c : ℕ} (hc : 1 ≤ c) (z : ELEM.OK c) :
    ‖emb c hc (star z)‖ = ‖emb c hc z‖ := by
  have h : ‖emb c hc (star z)‖ ^ 2 = ‖emb c hc z‖ ^ 2 := by
    rw [norm_emb_sq, norm_emb_sq, QuadraticAlgebra.norm_star]
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h

/-- `N(x + y ω) = x² + x y + c y²`. -/
theorem norm_eq {c : ℕ} (z : ELEM.OK c) :
    QuadraticAlgebra.norm z = z.re ^ 2 + z.re * z.im + (c : ℤ) * z.im ^ 2 := by
  rw [QuadraticAlgebra.norm_def]; ring

/-- `N(z) > 0` for `z ≠ 0` (proof §2), when `c ≥ 1`. -/
theorem norm_pos {c : ℕ} (hc : 1 ≤ c) {z : ELEM.OK c} (hz : z ≠ 0) :
    0 < QuadraticAlgebra.norm z := by
  rw [norm_eq]
  have hc' : (1 : ℤ) ≤ c := by exact_mod_cast hc
  rcases eq_or_ne z.im 0 with h | h
  · have hre : z.re ≠ 0 := fun h' => hz (QuadraticAlgebra.ext h' h)
    rw [h]; have : 0 < z.re ^ 2 := by positivity
    simpa using this
  · have h2 : 0 < z.im ^ 2 := by positivity
    nlinarith [sq_nonneg (2 * z.re + z.im)]

end HIST1.VD
