import HIST1.Main
import HIST1NonVacuity.Basic

/-!
# HIST-1 non-vacuity checks, part 2 (KT-HIST1 v1 item (0); REVIEW Part 10 O5(a))

TEXT-ONLY DRAFT for bb's F0 review of the statements. Compiled only at P4 (READING R-F0-NV), in an environment that
imports HIST1.Main and never a challenge or control module. Outside the Comparator surface.
-/

set_option autoImplicit false

namespace HIST1NonVacuity

/-- The copied `OneClass` is the solution's left side (which Comparator ties to the challenge fcab862a). -/
theorem oneClass_iff (q : ℕ) (hq : Int.IsFundamentalDiscr (-(q : ℤ))) :
    OneClass q ↔ q ∈ ({3, 4, 7, 8, 11, 19, 43, 67, 163} : Finset ℕ) :=
  HIST1.forms_classNumber_eq_one_iff q hq

/-- The left side is not vacuous: it holds at q = 3. -/
theorem oneClass_3 : OneClass 3 := by
  exact (oneClass_iff 3 (fund_nine 3 (by simp))).2 (by simp)

/-- `HIST1.Hyp` is satisfiable: it holds at q = 163 (from the converse direction). -/
theorem hyp_163 : HIST1.Hyp 163 := by
  exact HIST1.Forms.hyp_of_oneClass (fund_nine 163 (by simp)) (by norm_num)
    (HIST1.Forms.oneClass_of_mem_nine (by simp))

end HIST1NonVacuity
