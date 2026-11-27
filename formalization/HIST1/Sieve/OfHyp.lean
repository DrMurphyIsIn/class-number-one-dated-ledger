import HIST1.Hyp
import HIST1.Sieve.Main

/-!
# HIST1.Sieve.OfHyp: H9 read off `HIST1.Hyp` (proof v2 §10, the `q < Q0` branch)

`HIST1.Hyp q` (field `inert_of_lt`) makes every prime `l` with `4 l < q` inert, in particular every odd one, so
`HIST1.Sieve.mem_survivors_of_inert` applies. Kept in its own module because `HIST1.Hyp` imports all of Mathlib.
-/

set_option autoImplicit false

namespace HIST1.Sieve

/-- **H9 from `HIST1.Hyp`.** If `HIST1.Hyp q` and `11 ≤ q < 32381`, then `q ∈ {11, 19, 43, 67, 163}`. -/
theorem mem_survivors_of_hyp {q : ℕ} (h : HIST1.Hyp q) (h11 : 11 ≤ q) (hQ : q < 32381) :
    q ∈ ({11, 19, 43, 67, 163} : Finset ℕ) :=
  mem_survivors_of_inert q h.mod_eight h11 hQ (fun l hp _ hl => h.inert_of_lt l hp hl)

end HIST1.Sieve
