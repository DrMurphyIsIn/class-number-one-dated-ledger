import HIST1.Matrix.Defs
import HIST1.Matrix.Hermite
import HIST1.Route.Frobenius
import Mathlib.Algebra.CharP.Algebra
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# HIST1.Matrix.Nonvanishing: H5, `Δ ≢ 0 (mod p OK)` (proof §5, "Nonvanishing")

For a prime `p` with `ELEM.IsInert c p`, `S ≤ p`, and `p` points of `OK c` pairwise distinct mod `p OK c`, van Dijk's
square matrix has `p ∤ Δ` (van Dijk, hexagon 2610.00568v1, p. 2).

Route (proof §5). Reduce mod `p` into the ring `ELEM.Fp2 c p = (ℤ/p)[ω]`. By proof §2's S9a it has no zero divisors and
every nonzero element is invertible (`HIST1.Route.noZeroDivisors`, `HIST1.Route.exists_mul_eq_one`; no field structure
is used). By H2 at `p` (`z̄ ≡ z^p mod p`, the hypothesis `hfrob`, discharged by `HIST1.Route.frobenius_dvd`) the reduced
matrix is `sqDerivMatrix p S x (x^p)`, whose rows are independent (`HIST1.Matrix.Hermite`). If `p ∣ Δ`, the reduced
determinant is `0` (the determinant commutes with the reduction, S2a), and Lemma E (proof §5, S2c) gives a nonzero row
relation: a contradiction. Lemma E is proved here as in proof §5, by induction on the number of columns: a zero first
column is dropped; otherwise a nonzero pivot clears the first column by row additions (S2b), and in the square case the
expansion along the first column (S2a) gives `det M = ± M_(i,0) det N`.

The row additions of S2b are made one at a time with `Matrix.det_updateRow_add_smul_self` (`det_updateRow_add_sum`,
`det_eq_of_add_lower_rows`); proof §7.1's row operation uses the same lemma (`HIST1.Matrix.Divisibility`).
-/

set_option autoImplicit false

open QuadraticAlgebra

namespace HIST1.VD

variable {c p : ℕ}

/-- Reduction `OK c → Fp2 c p`, coordinatewise (as `ELEM.redHom`). -/
def red (c p : ℕ) : ELEM.OK c →+* ELEM.Fp2 c p where
  toFun z := ⟨(z.re : ZMod p), (z.im : ZMod p)⟩
  map_one' := by ext <;> simp
  map_mul' z w := by ext <;> simp
  map_zero' := by ext <;> simp
  map_add' z w := by ext <;> simp

theorem red_eq_zero_of_dvd {w : ELEM.OK c} (h : (p : ELEM.OK c) ∣ w) : red c p w = 0 := by
  obtain ⟨u, rfl⟩ := h
  have hp : red c p (p : ELEM.OK c) = 0 := by
    rw [map_natCast]; ext <;> simp
  rw [map_mul, hp, zero_mul]

theorem dvd_of_red_eq_zero {w : ELEM.OK c} (h : red c p w = 0) : (p : ELEM.OK c) ∣ w := by
  have hre : (w.re : ZMod p) = 0 := by simpa [red] using congrArg QuadraticAlgebra.re h
  have him : (w.im : ZMod p) = 0 := by simpa [red] using congrArg QuadraticAlgebra.im h
  rw [show (p : ELEM.OK c) = algebraMap ℤ (ELEM.OK c) (p : ℤ) by simp, algebraMap_dvd_iff]
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hre,
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp him⟩

/-! ## S2b: row additions, one at a time -/

section rowAdd

variable {R : Type*} [CommRing R] {n : Type*} [Fintype n] [DecidableEq n]

/-- S2b, one row: adding to row `a` multiples of the rows in a set `s` not containing `a` leaves the determinant
unchanged (`Matrix.det_updateRow_add_smul_self`, once for each added row). -/
theorem det_updateRow_add_sum (A : Matrix n n R) (a : n) (U : n → R) (s : Finset n) (ha : a ∉ s) :
    (A.updateRow a (A a + ∑ y ∈ s, U y • A y)).det = A.det := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, add_zero, Matrix.updateRow_eq_self]
  | insert b s hb ih =>
    have hab : a ≠ b := fun h => ha (h ▸ Finset.mem_insert_self b s)
    have e3 : ∀ v w : n → R, (A.updateRow a v).updateRow a w = A.updateRow a w := fun v w => by
      ext j l
      by_cases hj : j = a
      · subst hj; simp
      · simp [Matrix.updateRow_ne hj]
    rw [← ih fun h => ha (Finset.mem_insert_of_mem h),
      ← Matrix.det_updateRow_add_smul_self (A.updateRow a (A a + ∑ y ∈ s, U y • A y)) hab (U b),
      Matrix.updateRow_self, Matrix.updateRow_ne hab.symm, e3, Finset.sum_insert hb]
    congr 2
    abel

/-- **S2b, sequentially** (proof §7.1; Lemma E): if each row `x` of `B` is row `x` of `A` plus multiples of rows `y` of
`A` with `f y < f x`, then `det B = det A`. The rows are replaced one at a time in decreasing `f`; when row `x` is
replaced, the rows it adds have not been modified yet. -/
theorem det_eq_of_add_lower_rows (A B : Matrix n n R) (f : n → ℕ) (U : n → n → R)
    (hB : ∀ x, B x = A x + ∑ y ∈ Finset.univ.filter (fun y => f y < f x), U x y • A y) :
    B.det = A.det := by
  let M : Finset n → Matrix n n R := fun s => Matrix.of fun x => if x ∈ s then B x else A x
  have key : ∀ s : Finset n, (M s).det = A.det := by
    intro s
    induction s using Finset.induction_on_min_value f with
    | empty =>
      congr 1
    | insert a s ha hmin ih =>
      have hA : ∀ y ∈ Finset.univ.filter (fun y => f y < f a), M s y = A y := by
        intro y hy
        have hys : y ∉ s := fun hys => absurd (hmin y hys) (not_le.mpr (Finset.mem_filter.mp hy).2)
        ext l
        simp [M, hys]
      have hMa : M s a = A a := by
        ext l
        simp [M, ha]
      have hrow : B a = M s a + ∑ y ∈ Finset.univ.filter (fun y => f y < f a), U a y • M s y := by
        rw [hB a, hMa]
        congr 1
        exact Finset.sum_congr rfl fun y hy => by rw [hA y hy]
      have e : M (insert a s) = (M s).updateRow a (B a) := by
        ext j l
        by_cases hj : j = a
        · subst hj
          simp [M]
        · simp [M, hj]
      rw [e, hrow, det_updateRow_add_sum (M s) a (U a) (Finset.univ.filter fun y => f y < f a) (by simp), ih]
  have hMu : M Finset.univ = B := by
    ext x l
    simp [M]
  rw [← hMu, key]

/-- S2b for Lemma E: subtracting multiples of the pivot row `i` from the other rows leaves the determinant unchanged. -/
theorem det_sub_smul_pivot (A : Matrix n n R) (i : n) (a : n → R) :
    (Matrix.of fun j => if j = i then A i else A j - a j • A i).det = A.det := by
  refine det_eq_of_add_lower_rows A _ (fun j => if j = i then 0 else 1) (fun j _ => -a j) fun j => ?_
  by_cases hj : j = i
  · subst hj
    ext l
    simp
  · rw [show Finset.univ.filter (fun y => (if y = i then 0 else 1) < (if j = i then 0 else 1)) = {i} by
        ext y
        by_cases hy : y = i <;> simp [hy, hj]]
    ext l
    simp [hj, sub_eq_add_neg]

end rowAdd

/-! ## Lemma E (proof §5, S2c) -/

section lemmaE

variable {R : Type*} [CommRing R]

/-- The elimination minor of Lemma E, for the pivot `M_(i,0)` with `M_(i,0) u = 1`: rows `j ≠ i` (as `i.succAbove j`),
columns `1, …, k`, entries `M_(j,l+1) - M_(j,0) u M_(i,l+1)` (row `j` minus `M_(j,0) u` times row `i`). -/
def elimMinor {m k : ℕ} (M : Matrix (Fin (m + 1)) (Fin (k + 1)) R) (i : Fin (m + 1)) (u : R) :
    Matrix (Fin m) (Fin k) R :=
  fun j l => M (i.succAbove j) l.succ - M (i.succAbove j) 0 * u * M i l.succ

/-- Lemma E, lifting step: a nonzero relation `d` among the rows of the elimination minor gives a nonzero relation `c`
among the rows of `M`, with `c_(i.succAbove j) = d_j` and `c_i = -∑_j d_j M_(j,0) u`. -/
theorem exists_vecMul_eq_zero_of_elimMinor {m k : ℕ} (M : Matrix (Fin (m + 1)) (Fin (k + 1)) R)
    (i : Fin (m + 1)) {u : R} (hu : M i 0 * u = 1) {d : Fin m → R} (hd : d ≠ 0)
    (hdN : Matrix.vecMul d (elimMinor M i u) = 0) :
    ∃ c : Fin (m + 1) → R, c ≠ 0 ∧ Matrix.vecMul c M = 0 := by
  refine ⟨Fin.insertNth (α := fun _ => R) i (-∑ j, d j * (M (i.succAbove j) 0 * u)) d, fun hc => hd ?_, ?_⟩
  · funext j
    simpa using congrFun hc (i.succAbove j)
  · funext l
    have key : ∑ j, d j * (M (i.succAbove j) l - M (i.succAbove j) 0 * u * M i l) = 0 := by
      refine Fin.cases ?_ (fun l' => ?_) l
      · refine Finset.sum_eq_zero fun j _ => ?_
        rw [mul_assoc (M (i.succAbove j) 0) u, mul_comm u, hu, mul_one, sub_self, mul_zero]
      · simpa [Matrix.vecMul, dotProduct, elimMinor] using congrFun hdN l'
    change ∑ j, Fin.insertNth (α := fun _ => R) i (-∑ j, d j * (M (i.succAbove j) 0 * u)) d j * M j l = 0
    rw [Fin.sum_univ_succAbove _ i, Fin.insertNth_apply_same]
    simp only [Fin.insertNth_apply_succAbove]
    refine Eq.trans ?_ key
    rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring

/-- **Lemma E, `m > k`** (proof §5, S2c): over a commutative ring in which every nonzero element is invertible, an
`m × k` matrix with `m > k` has a nonzero `c` with `c M = 0`. Induction on `k`: drop a zero first column, or eliminate
with a nonzero pivot in it. -/
theorem exists_vecMul_eq_zero_of_lt [Nontrivial R] (hinv : ∀ a : R, a ≠ 0 → ∃ b, a * b = 1) :
    ∀ (k : ℕ) {m : ℕ} (M : Matrix (Fin m) (Fin k) R), k < m →
      ∃ c : Fin m → R, c ≠ 0 ∧ Matrix.vecMul c M = 0 := by
  intro k
  induction k with
  | zero =>
    intro m M hm
    exact ⟨fun _ => 1, fun h => one_ne_zero (congrFun h ⟨0, hm⟩), funext fun l => l.elim0⟩
  | succ k ih =>
    intro m M hm
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    by_cases h0 : ∀ j, M j 0 = 0
    · obtain ⟨c, hc, hcM⟩ := ih (M.submatrix id Fin.succ) (by omega)
      refine ⟨c, hc, funext fun l => ?_⟩
      refine Fin.cases ?_ (fun l' => ?_) l
      · simp [Matrix.vecMul, dotProduct, h0]
      · simpa [Matrix.vecMul, dotProduct] using congrFun hcM l'
    · obtain ⟨i, hi⟩ := not_forall.mp h0
      obtain ⟨u, hu⟩ := hinv _ hi
      obtain ⟨d, hd, hdN⟩ := ih (elimMinor M i u) (by omega)
      exact exists_vecMul_eq_zero_of_elimMinor M i hu hd hdN

/-- **Lemma E, `m = k`** (proof §5, S2c): over a commutative ring in which every nonzero element is invertible, a
square matrix with `det M = 0` has a nonzero `c` with `c M = 0`. Induction on `k`: with a nonzero pivot `M_(i,0)`, the row
additions (S2b) and the expansion along the first column (S2a) give `det M = ± M_(i,0) det N` for the elimination minor
`N`, so `det N = 0`. -/
theorem exists_vecMul_eq_zero_of_det_eq_zero [Nontrivial R] (hinv : ∀ a : R, a ≠ 0 → ∃ b, a * b = 1) :
    ∀ (k : ℕ) (M : Matrix (Fin k) (Fin k) R), M.det = 0 →
      ∃ c : Fin k → R, c ≠ 0 ∧ Matrix.vecMul c M = 0 := by
  intro k
  induction k with
  | zero =>
    intro M hM
    rw [Matrix.det_isEmpty] at hM
    exact absurd hM one_ne_zero
  | succ k ih =>
    intro M hM
    by_cases h0 : ∀ j, M j 0 = 0
    · obtain ⟨c, hc, hcM⟩ := exists_vecMul_eq_zero_of_lt hinv k (M.submatrix id Fin.succ) (by omega)
      refine ⟨c, hc, funext fun l => ?_⟩
      refine Fin.cases ?_ (fun l' => ?_) l
      · simp [Matrix.vecMul, dotProduct, h0]
      · simpa [Matrix.vecMul, dotProduct] using congrFun hcM l'
    · obtain ⟨i, hi⟩ := not_forall.mp h0
      obtain ⟨u, hu⟩ := hinv _ hi
      have hN : (elimMinor M i u).det = 0 := by
        have h1 := det_sub_smul_pivot M i (fun j => M j 0 * u)
        rw [hM, Matrix.det_succ_column_zero, Finset.sum_eq_single i] at h1
        · have hsub : (Matrix.of fun j => if j = i then M i else M j - (M j 0 * u) • M i).submatrix
              i.succAbove Fin.succ = elimMinor M i u := by
            ext j l
            simp [elimMinor, Fin.succAbove_ne]
          have hMi : (Matrix.of fun j => if j = i then M i else M j - (M j 0 * u) • M i) i 0 = M i 0 := by
            simp
          rw [hsub, hMi] at h1
          have hs : (-1 : R) ^ (i : ℕ) * (-1) ^ (i : ℕ) = 1 := by
            rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
          linear_combination ((-1) ^ (i : ℕ) * u) * h1 - (-1) ^ (i : ℕ) * (-1) ^ (i : ℕ) *
            (elimMinor M i u).det * hu - (elimMinor M i u).det * hs
        · intro j _ hj
          have h0j : M j 0 - M j 0 * u * M i 0 = 0 := by linear_combination (-(M j 0)) * hu
          simp [hj, h0j]
        · simp
      obtain ⟨d, hd, hdN⟩ := ih (elimMinor M i u) hN
      exact exists_vecMul_eq_zero_of_elimMinor M i hu hd hdN

/-- **Lemma E** (proof §5, S2c) for a square matrix on a finite index type: reindex to `Fin k` (the same permutation of
rows and columns keeps the determinant, S2b). -/
theorem exists_vecMul_eq_zero_of_det_eq_zero' [Nontrivial R] (hinv : ∀ a : R, a ≠ 0 → ∃ b, a * b = 1)
    {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n R) (hM : M.det = 0) :
    ∃ c : n → R, c ≠ 0 ∧ Matrix.vecMul c M = 0 := by
  let e := Fintype.equivFin n
  obtain ⟨d, hd, hdM⟩ := exists_vecMul_eq_zero_of_det_eq_zero hinv _ (Matrix.reindex e e M)
    (by rw [Matrix.det_reindex_self]; exact hM)
  refine ⟨fun j => d (e j), fun h => hd (funext fun a => ?_), funext fun l => ?_⟩
  · simpa using congrFun h (e.symm a)
  · have := congrFun hdM (e l)
    simp only [Matrix.vecMul, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply, Pi.zero_apply,
      Equiv.symm_apply_apply] at this
    change ∑ j, d (e j) * M j l = 0
    rw [← this, ← Equiv.sum_comp e]
    simp

end lemmaE

/-- **H5 (proof §5).** For a prime `p` inert in `OK c`, `S ≤ p`, Frobenius `z^p ≡ z̄ (mod p)` (H2 at `p`) and `p` points
pairwise distinct mod `p`, the determinant `Δ` of van Dijk's square matrix is not divisible by `p`. -/
theorem not_dvd_vdDelta (hp : p.Prime) (hi : ELEM.IsInert c p) {S : ℕ} (hS : S ≤ p)
    (hfrob : ∀ w : ELEM.OK c, (p : ELEM.OK c) ∣ w ^ p - star w)
    (z : Fin p → ELEM.OK c) (hz : ∀ i j, (p : ELEM.OK c) ∣ z i - z j → i = j) :
    ¬ (p : ELEM.OK c) ∣ vdDelta p S z := by
  have := HIST1.Route.nontrivial_Fp2 (c := c) hp
  have hstar : ∀ i, red c p (star (z i)) = red c p (z i) ^ p := by
    intro i
    have h := red_eq_zero_of_dvd (hfrob (z i))
    rw [map_sub, map_pow, sub_eq_zero] at h
    exact h.symm
  have hmap : (vdMatrix p S z).map (red c p) =
      sqDerivMatrix p S (fun i => red c p (z i)) (fun i => red c p (z i) ^ p) := by
    refine Matrix.ext fun rs ij => ?_
    simp only [Matrix.map_apply, vdMatrix, sqDerivMatrix, map_mul, map_pow, map_natCast, hstar]
  have hinj : Function.Injective (fun i => red c p (z i)) := by
    intro i j h
    exact hz i j (dvd_of_red_eq_zero (by simp only at h; rw [map_sub, h, sub_self]))
  have hLI := sqDerivMatrix_rows_linearIndependent hp hi hS _ hinj
  rw [← hmap] at hLI
  intro hd
  have h0 := red_eq_zero_of_dvd hd
  rw [vdDelta, RingHom.map_det, RingHom.mapMatrix_apply] at h0
  obtain ⟨g, hg, hgM⟩ := exists_vecMul_eq_zero_of_det_eq_zero'
    (fun a ha => HIST1.Route.exists_mul_eq_one hp hi ha) _ h0
  refine hg (funext fun a => Fintype.linearIndependent_iff.mp hLI g ?_ a)
  funext ij
  simpa [Matrix.vecMul, dotProduct, Matrix.row, Finset.sum_apply] using congrFun hgM ij

end HIST1.VD
