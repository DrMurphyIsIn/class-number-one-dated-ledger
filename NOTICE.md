# Notices

- **Mathlib** (https://github.com/leanprover-community/mathlib4), Apache-2.0. It is the one direct dependency of
  `formalization/`, at revision `d13f23b723b8a846827a245b89c10fc7d3f11612`, fetched at build time with the eight
  packages it brings, each at the revision listed in `formalization/lake-manifest.json` and each under its own
  licence. None of them is included here.
- **Comparator** (https://github.com/leanprover/comparator), with its **lean4export**, and **nanoda**
  (https://github.com/ammkrn/nanoda_lib) were used to check the proof. They are not included here; the commits
  used are listed in the paper's appendix "Files of record", item (f).
- **Files from The Boundaries of Class.** The 15 files under `formalization/CN1/` and the three files
  `formalization/ELEM/Defs.lean`, `formalization/ELEM/Frobenius.lean` and `formalization/ELEM/Size/Leibniz.lean`
  come from `determinant/formalization/` of https://github.com/DrMurphyIsIn/boundaries-of-class (Apache-2.0, same
  author). Compared with that repository at commit `9078b2bbf205e494b659035465b73e3451738463`: the 15 `CN1` files
  and `ELEM/Frobenius.lean` are byte-identical to the files of the same path; `ELEM/Defs.lean` and
  `ELEM/Size/Leibniz.lean` differ from them in the wording of the opening module comment only (four lines and one
  line), and in no import, definition, instance, example or proof. Of these 18 files the proof imports
  `ELEM/Defs.lean` only.
- The mathematical routes are credited in the paper, at the place of use. The works it builds on are cited, not
  copied.
