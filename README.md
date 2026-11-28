# Class number one for positive definite binary quadratic forms: the Lean formalization

This repository holds the Lean project in `formalization/` (exactly the 77 files described below; all paths in
this file are relative to that folder unless they begin with `paper/` or `.github/`, and the commands are run
there) and the paper in `paper/` (`paper.pdf`, `paper.tex` and its section files). `LICENSING.md` says which
licence covers what, `NOTICE.md` names the software this depends on and the files copied from an earlier release,
and `MD5SUMS.txt` gives the md5 of every other file.

## What is proved

Let -q be a negative fundamental discriminant. The primitive positive definite binary quadratic forms
a x^2 + b x y + c y^2 (a > 0, gcd(a, b, c) = 1, b^2 - 4ac = -q) form a single proper equivalence class
if and only if q is one of 3, 4, 7, 8, 11, 19, 43, 67, 163.

In Lean 4 with Mathlib the three target theorems are

- `HIST1.forms_classNumber_eq_one_iff` (module `HIST1.Main`): the theorem above;
- `HIST1.forms_classNumber_eq_one_iff_lagrange` (module `HIST1.Forms.Lagrange`): the same statement for
  Lagrange equivalence (substitutions of determinant +1 or -1);
- `HIST1.Glue.lt_Q0_of_hyp` (module `HIST1.Glue`): the core theorem, Hyp(q) and q >= 11 imply q < 32381.

Each depends on exactly the three standard axioms `propext`, `Classical.choice` and `Quot.sound`. No `sorry`
and no `native_decide` occur in their closure. The mathematics, its sources and what is and is not new are in
the paper; this file describes the Lean tree and the checks made on it.

## The tree

Lean 4.34.1 (file `lean-toolchain`); Mathlib at commit d13f23b723b8a846827a245b89c10fc7d3f11612 with the eight
packages it brings, each pinned in `lake-manifest.json`. The tree has 74 Lean files and three configuration
files.

- The proof: 49 modules, `ELEM.Defs` and 48 modules under `HIST1/` (all of `HIST1/` except `HIST1/H4H3.lean`).
  These 49 are the whole import closure of the three targets inside this tree.
- `HIST1Challenges/FormsClassNumberOne.lean`: the statement of the main theorem alone, importing Mathlib only,
  with the proof left open. It is the statement given to Comparator (below).
- `HIST1NonVacuity/`: the ten statements of the non-vacuity check (paper, appendix "Files of record", item (e)).
- `HIST1NegControls/`: four files that are meant to be rejected (three changed statements and a proof from a
  postulated axiom). They are controls of the checking tools and prove nothing.
- `CN1/`, `ELEM/Frobenius.lean`, `ELEM/Size/Leibniz.lean` and `HIST1/H4H3.lean` are in the tree and are not
  imported by any of the 49 modules.

## Building

The tree was checked with a lakefile and a manifest that named the packages folder by an absolute path on the
machine of record. In this release those two files differ from the checked ones as follows and in nothing else:
`lakefile.lean` has no `packagesDir` line, no longer declares the library `CN1Challenges` (its module was never
in the tree), and has its comments rewritten; `lake-manifest.json` says `"packagesDir": ".lake/packages"`,
Lake's default. The other 75 files are the checked files, byte for byte.

The build of record compiled the 49 modules and the challenge file from source in 19 calls of the form
`lake build +Module ...`, every module after the modules it imports. On the machine of record the three such builds
took 25 to 30 minutes each, 22 to 26 minutes of that and about 8.2 GB of memory for `HIST1.H8.Cells`. Mathlib and the eight other
packages were not built in this project's record at all: they were copied, already built, from an earlier build
of the same pinned revisions, and every run with a Lean build or Comparator step first checked that Lake found
them up to date.

With these two release files the build was run once more, in a fresh copy with its own `.lake/packages` (item 6
below). There too the packages were a copy of the built ones: nothing was downloaded. So the commands a reader
of this repository needs were NOT run in the record:

    lake exe cache get            # Lake first clones the nine packages at the pinned revisions; then the compiled Mathlib is fetched
    lake build +HIST1.Main +HIST1.Forms.Lagrange

The workflow `.github/workflows/formalization.yml` checks the 77 files against `MD5SUMS.txt`, runs these two
commands from a clean checkout on a GitHub-hosted Linux runner and then checks the axioms of the three targets.
Its run of 27 November 2026 on the initial commit of this repository (555e3554; run 46035509007) passed every
step: the Mathlib cache was
fetched in about two minutes, the build took 69 minutes, and each of the three targets was reported to depend on
`propext`, `Classical.choice` and `Quot.sound` only. That run is not one of the checks described below: it used
neither Comparator nor a second kernel. Without the cache Lake compiles
Mathlib from source, which takes much longer (not measured by us). The second line names the two modules that hold the two forms of the
theorem; every other module of the proof is imported by one of them.

The lakefile's default target is the library `HIST1`: the 48 modules under `HIST1/` of the proof and the unused
`HIST1/H4H3.lean`; a bare `lake build` was not run in the record. The lakefile also declares libraries that are
not part of this proof; they were not built with the release files.

## What was checked, and how far each check goes

All checks but the last were run on one frozen copy of the tree, identified by a manifest of 771 entries with an md5 for
every file outside the Mathlib packages, and the copy was verified against the manifest before and after every run.

1. Axioms and closure. For each target the dependency walk meets no missing name, and the axioms it reaches
   are the three above, by the walk and by Lean's own `collectAxioms`.
2. The constant-name audit ("3c"). A deny list of constants of Chebyshev type, from Mathlib and from our
   earlier library ELEM, must not occur in the closure of the targets; none does. Seven controls were run on the audit itself: six proofs that do use a listed
   constant, each rejected at the expected entry, and one proof that uses near-by allowed constants, accepted.
   This audit checks names, not ideas.
3. Comparator. The tool Comparator was given the challenge file, the solution `HIST1.Main`, the one theorem
   name and the three permitted axioms. It accepted, with two kernels checking the exported proof: nanoda and
   Lean's own. Four controls (three changed statements, one postulated axiom) were each rejected with the
   expected message. Two limits: only `HIST1.forms_classNumber_eq_one_iff` was given to Comparator, not the
   Lagrange form and not the core theorem; and Comparator ran WITHOUT a sandbox on the machine of record,
   because the sandboxing tool it calls is not available on that system and was replaced by a pass-through.
4. Rebuild from source. In a copy holding the 77 source and configuration files and no compiled file, the 49
   modules and the challenge were compiled again, and Comparator again accepted with both kernels, again
   without a sandbox. The non-vacuity and control libraries were not rebuilt there. Two more
   controls were run there: a file that puts the false statement 4 = 5 into its environment with the kernel
   check switched off compiles without any message, and Comparator rejects it, by nanoda and, with nanoda
   disabled, by Lean's kernel. The rebuild is not independent of the first run in every part: the Mathlib
   build, the toolchain, the tool binaries and the configuration are the same files.
5. Reading. No single reader read all 49 modules. The auditor read in full the 17 files that fix what the
   theorem says and how it is assembled; helper agents of the auditing session read 25 files in full under a
   written rubric, each file by one reader; the remaining seven are generated sieve files, checked by script
   against the eighth. The reading found stale or too-strong comments in some files (for example the header of
   `HIST1/Hyp.lean` still calls the file an uncompiled draft, and states the core theorem without q >= 11);
   they are comments, the frozen files were not edited, and no statement is affected. For the same reason the
   comments of the Lean files keep this project's internal labels (such as proof version tags, review part
   numbers and md5 prefixes) and, in three docstring lines of two `HIST1NonVacuity` files, the role name `bb` of
   an internal reviewer: the released Lean files are byte for byte the files that were checked.

6. The released configuration. In a further fresh copy holding the 75 unchanged files, the two release files and
   its own copy of the nine packages in `.lake/packages`, the 49 modules and the challenge were compiled from
   source again, and Comparator again accepted with both kernels, again without a sandbox. The copy's packages
   were compared with the packages of the record by `diff -rq` at six points (when the copy was made, and before
   and after the rebuild and the Comparator run); they differed in nothing but the nine git index files. No Lake
   path led back to the checked tree. What this does not show: Lake's own download of the packages, `lake exe cache get`,
   or a build of Mathlib (none was run); and no control was repeated with the release files (the tools are the
   same). The same re-check had been made once before, with a lakefile that differed from the checked one in the
   `packagesDir` line and the comment on it only; both are in the paper's appendix, item (f).
What these checks do not cover: the compiled files of Mathlib, of the other packages and of the Lean toolchain
are not hashed by any check (the packages are pinned by revision and a clean working tree); and whether the
challenge file says what the paper's theorem says is a matter of reading that short file against the paper.

The files, md5s and run logs behind each item are listed in the paper's appendix "Files of record"; Comparator,
lean4export and nanoda were used at the commits listed there, item (f).

## Lean artefact

Kernel-checked proof; no listed Chebyshev-type constant in its closure. The Lean artefact certifies the mathematics and the 3c absence list, not any date. The dates rest on the §3 ledger alone.

Separately, we audited the statements the proof uses by name. Each library statement named in the 49 modules of the targets' import closure (HIST1.forms_classNumber_eq_one_iff, HIST1.forms_classNumber_eq_one_iff_lagrange and HIST1.Glue.lt_Q0_of_hyp), together with the instances and tactics those modules rely on, was classed by the date of what its statement says, not by how the library proves it (an internal period table). Apart from the two pieces of unused code named below, each such statement is either counted as language (below) or classed as stating something dated no later than N_lenient, the audit's threshold. The audit classes these statements on the lenient reading only; it gives them no cited or strict classification, and some of them have later cited or strict dates. The paper's dates are the ledger's (section 3) alone: N_lenient = 1776 under Readings A of H4 and H5; N_cited = 1864 (the earliest printed proof found of the vanishing-determinant converse covering vanishing minors; earlier, but not below 1808, if one printed before 1864 is found in a source not read as page images) and N_strict = 1874 (1864 if Chebyshev 1852 is collected and accepted); all three are conditional on S0, and under Reading B of H5 there is no date.

The audit counts the following as language rather than content, and does not date them: Lean's logic; Mathlib's construction of the real numbers, its construction of integrals and the integrability of the integrands used (statements about integrals, such as the fundamental theorem of calculus and the sum-integral comparison in H3's lattice-count bound, are dated), and the internal proofs of its lemmas; generic lemmas (the instance that powers a generic lemma is dated); abstract vocabulary (theorems about it are dated by their statements); and derivative and continuity plumbing.

Two pieces of code in modules the proof imports use Mathlib's field instance on ZMod p (the `example` also the field instance on F_p[w]). The audit does not count these instances among the statements dated no later than N_lenient. Neither piece is used by the three targets named above: the `example` at ELEM/Defs l.57, which adds no constant, and the theorem HIST1.Sieve.rejects_iff_not_isInert at HIST1/Sieve/Defs l.49-85, which the dependency walk of each target does not reach.

The audit is a reading of statements, which a reader may class differently; the kernel checks the mathematics, and the constant-name check (3c) checks names only.

The secondary target, CN1.classNumber_eq_one_iff (stated with number fields and the ideal class number), was dropped from the deliverable, whose main results are only the forms theorem and its Lagrange-equivalence corollary.

## Not claimed

- No date is certified by Lean. Every date in the paper comes from its ledger of collected page images.
- The four files under `HIST1NegControls/` and the control used in the rebuild are rejected on purpose.
- Nothing here is a statement about the secondary target named in the last paragraph above.

## Relation to The Boundaries of Class

This is a separate release beside [The Boundaries of Class](https://github.com/DrMurphyIsIn/boundaries-of-class)
(concept DOI [10.5281/zenodo.23550257](https://doi.org/10.5281/zenodo.23550257)); it is not an entry of that
repository. The second entry there, the determinant route, is the earlier paper this paper cites, and 18 Lean
files here come from that entry: 16 unchanged, 2 with different wording in their opening comment (`NOTICE.md`).

## How this was made

This work was produced with extensive use of Claude (Anthropic) under the direction of the author, who is
responsible for it. One step of the proof (H4, the factorial count over a mod-6 wheel) was proposed by an AI
session and is disclosed as such in the paper. The Lean checks were run on the author's approval from scripts written by one AI
session and reviewed by another, and their records were drafted by one session and checked by the other against
the logs; the statements of this file and of the paper's record of checks were compared with the logs before
release.
That review is not a substitute for a human referee, and none of this work has been refereed. The credits for
the mathematical route are in the paper.

## Licensing and citation

The Lean code is released under the Apache License, Version 2.0 (file `LICENSE`); the paper and the other
documents are released under CC-BY-4.0. See `LICENSING.md`.

To cite this work, cite the paper: Peter W. Murphy, "Class number one for positive definite binary quadratic forms by a derivative determinant, with a dated ledger of its ingredients", 2026 (`paper/paper.pdf`); `CITATION.cff` has the same in machine-readable form. The Zenodo record of this release (v1.0.0) has the DOI
[10.5281/zenodo.24617031](https://doi.org/10.5281/zenodo.24617031).
