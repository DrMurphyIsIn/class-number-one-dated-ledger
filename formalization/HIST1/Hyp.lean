import Mathlib
import ELEM.Defs

/-!
# HIST-1 standing hypotheses of the analytic part

TEXT-ONLY DRAFT, frozen at F0 (REVIEW Part 10 O5(b); PLAN §4 lean L4). Not compiled.

`HIST1.Hyp q` is ELEM's `AnalyticSetting q` (ELEM/Hypotheses.lean, credited) without the field `large`, re-stated here
over the vendored `ELEM.Defs` so that no module of lean_lib HIST1 imports `ELEM.Hypotheses` (a D3 module). This module
imports Mathlib and the vendored `ELEM.Defs` only, and declares nothing but the structure.
-/

set_option autoImplicit false

namespace HIST1

/-- The standing hypotheses of the analytic part, for `q` and `c = ELEM.cq q = (q + 1) / 4`: `q` is a prime
`≡ 3 (mod 8)`, every prime `p` with `4 p < q` is inert, and every non-inert prime is a value of `a² + ab + c b²`.
The core analytic theorem is `∀ q, HIST1.Hyp q → q < Q0`. -/
structure Hyp (q : ℕ) : Prop where
  /-- `q` is prime -/
  prime : q.Prime
  /-- `q ≡ 3 (mod 8)` (so `2` is inert) -/
  mod_eight : q % 8 = 3
  /-- every prime `p` with `4 p < q` is inert -/
  inert_of_lt : ∀ p : ℕ, p.Prime → 4 * p < q → ELEM.IsInert (ELEM.cq q) p
  /-- every non-inert prime is a norm `a² + ab + c b²` -/
  rep : ∀ p : ℕ, p.Prime → ¬ ELEM.IsInert (ELEM.cq q) p →
    ∃ a b : ℤ, a ^ 2 + a * b + (ELEM.cq q : ℤ) * b ^ 2 = p

end HIST1
