import HIST1.H3

/-!
# HIST1.H4H3: H4 at n(q) with H3's (y, n] bound discharged (proof v3.2, 4.3 with 3)

`HIST1.H4.exists_inert_prime_nOf` takes (H3.3) at `n(q)` as a hypothesis. Here it is supplied by
`HIST1.H3.nonInertSum_le_H3ynBound` at `n = n(q)`, whose input `y < n(q)` is `HIST1.H4.lt_nOf`. This is a separate
module because `HIST1.H3` imports `HIST1.H4`.
-/

set_option autoImplicit false

namespace HIST1

namespace H4

/-- **H4 at n(q), with H3 discharged.** Assume `Hyp(q)`, `q ≥ 10^4`, `y ≥ q/4`, `log y ≥ 6` and
`1 - 4AK ≥ 0.02`. Then `n(q) > y`, `log n(q) ≤ L- + 1.01`, and some inert prime `p` satisfies `y < p ≤ n(q)`. -/
theorem exists_inert_prime_nOf' (q : ℕ) (hq : Hyp q) (hq4 : 10 ^ 4 ≤ q) (y : ℝ) (hy : (q : ℝ) / 4 ≤ y)
    (hLy : 6 ≤ Real.log y) (hC2 : 0.02 ≤ 1 - 4 * A q y * K q y) :
    y < nOf q y ∧ Real.log (nOf q y) ≤ Lminus q y + 1.01 ∧
      ∃ p : ℕ, p.Prime ∧ ELEM.IsInert (ELEM.cq q) p ∧ y < p ∧ p ≤ nOf q y :=
  exists_inert_prime_nOf q hq hq4 y hy hLy hC2
    (H3.nonInertSum_le_H3ynBound q hq (le_trans (by norm_num) hq4) y hy (nOf q y)
      (lt_nOf q hq4 y hy hLy hC2))

end H4

end HIST1
