# Qudit codes Q(p,2): the line bound d_min <= p+1, its Lean part checked in Lean 4

**Author:** Tyler Satchel Orden, independent researcher, Los Angeles; ORCID 0009-0004-9205-7422.

M. Kulhandjian and L. Hanzo (arXiv:2610.02392, version 1) construct qudit stabilizer codes Q(p,2) from a line and a conic of the projective plane over F_p, with check matrix H = (A | M_Q A), where A and M_Q are the circulant 0/1 matrices of two sets E and Q of Z_n, n = p^2 + p + 1. Their Conjecture 25 reads: "For prime p odd, d_min(Q(p,2)) <= p+1." The author's note (Zenodo, https://doi.org/10.5281/zenodo.25157582) proves this bound for every odd prime p: the operator whose Z part and X part are both the indicator of one line is a logical operator of weight p+1. The proof for general p is a written proof. This repository holds the Lean 4 files of the note: Lean checks the implication from four properties of E and Q to the bound, for every prime, and checks the four properties on explicit sets for p = 3, 5, 7, 11, 13. No `native_decide` is used, and no proof uses `sorry` (`Challenge.lean`, the registry's statement file, and the four `Statement.lean` files of the Zenodo record have `sorry` placeholders, by design). The proofs use only the axioms `propext`, `Classical.choice` and `Quot.sound`.

**Status.** The note is computer-assisted and not peer reviewed; it is public on Zenodo and on aiXiv (2612.04405). AI agents read the written proof and compared the Lean definitions with the source; no person has refereed the note or this repository.

## What is proved in Lean

In namespace `SingerLine`, file `QuditCodes/T1_instances/Proof.lean` (the general part is the same text as `QuditCodes/T1_general/Proof.lean`). The file defines, as in Section 2 of the note: the circulant matrix `circ p S` (entry (i, j) is 1 when i - j is in S), `Hz = circ E`, `Hx = circ Q * circ E`, a Pauli operator up to phase as a pair (Z part, X part) of vectors over ZMod p, the commutation form a.b' - b.a', the centralizer (operators whose form with every row of (Hz | Hx) is 0), the stabilizer (the row space), a logical operator (in the centralizer, not in the stabilizer), the weight (qudits where the operator is not the identity), `dmin` (the least weight of a logical operator), the count N(m) of pairs (e, q) in E x Q with e + q = m, and the line operator `lineOp`, whose Z part and X part are both the indicator of L = -E.

- `SingerLine.line_logical`: for every prime p, every n >= 1 and all finite sets E, Q of Z_n such that (1) |E| = p+1, (2) |Q| = p+1, (3) for every nonzero d in Z_n exactly one e in E has e + d in E, and (4) for every m not in E with N(m) > 0, p does not divide N(m): the line operator is a logical operator and has weight p+1.
- `SingerLine.dmin_le`: under the same hypotheses, d_min <= p+1.
- `SingerLine.Inst.line_logical_p` and `SingerLine.Inst.dmin_le_p` for p = 3, 5, 7, 11, 13: for the explicit sets `E3, Q3` in Z_13, `E5, Q5` in Z_31, `E7, Q7` in Z_57, `E11, Q11` in Z_133 and `E13, Q13` in Z_183, the four properties hold (checked by the kernel, `decide +kernel`), so the line operator is a logical operator of weight p+1 and d_min <= p+1 for these sets.

In Lean `dmin` is an infimum of a set of natural numbers, and the infimum of the empty set is 0, so an upper bound on `dmin` alone would hold trivially if no logical operator existed; here every upper bound comes with an explicit logical operator (`line_logical`).

Also in the repository, in separate files that are not part of the registry submission:

- `QuditCodes/T2_shift/Proof.lean`: a shift of a logical operator is a logical operator of the same weight (`shift_logical`, `weight_shift`), so it is enough to bound the operators with qudit 0 in their support (`rooted_suffices`); and, for the explicit sets of p = 7, if every logical operator with qudit 0 in its support has weight at least 8, then d_min = 8 (`SingerLine.Inst.dmin_Q72_eq_8_of_rooted`). That hypothesis is the computer search of the source, which the note's programs repeat; Lean does not check it.
- `QuditCodes/T3_theorem6/Proof.lean`: the operator Z_0 Z_1 Z_4 is a logical operator of weight 3 in Q(3,2), and Z_0^2 Z_20 is a logical operator of weight 2 in the 40-qudit code Q(3,3) (`SingerLine.Counter.Q32_counterexample`, `Q32_dmin_lt`, `Q33_counterexample`, `Q33_dmin_lt`). So the lower bound d_min >= q+1 that Theorem 6 of the source states for every prime power q does not hold for q = 3, as the source's own Table 7 shows.

## What is NOT proved in Lean

- That the four properties hold for every odd prime p. This is the written proof in Section 3 of the note (its lemmas on E, Q and N(m)), read line by line by AI agents. So Theorem A of the note, d_min(Q(p,2)) <= p+1 for every odd prime p, is not a Lean theorem; Lean checks its last step and the five cases above.
- That the explicit sets in the Lean files are the sets E and Q of the source's construction (for one fixed primitive cubic when p >= 5, and for the source's polynomials for Q(3,2) and Q(3,3) in T3_theorem6). Programs compute them from the field (three separately written ones for d = 2; for Q(3,3) a second program reproducing a first); programs, not Lean.
- That the Lean definitions mean what the source's definitions mean. AI agents compared them by reading.
- The lower bounds: d_min(Q(7,2)) >= 8 and d_min(Q(11,2)) >= 8 rest on computer searches (programs). The lower bound d_min >= p+1 (Conjecture 27 of the source) is open for p >= 11.

## Build

Lean 4.35.0 (`leanprover/lean4:v4.35.0`) and Mathlib v4.35.0 (commit 56a00585 in lake-manifest.json).

```
lake exe cache get
lake build
lake env lean Axioms.lean
lake env lean --run tools/CompareStatements.lean $(cat tools/compare_names.txt)
lake env lean --run tools/ModuleAxioms.lean QuditCodes.T1_general.Proof QuditCodes.T1_instances.Proof QuditCodes.T2_shift.Proof QuditCodes.T3_theorem6.Proof
```

`lake build` builds the library `QuditCodes` (the eight Lean files of the Zenodo record, each a module of its own) and the libraries `Challenge` and `Solution`. Each Proof file repeats the definitions of the namespace `SingerLine`, as in the record, where each file is checked on its own; so no module imports two of them. The `sorry` warnings come from `Challenge.lean` and the four `Statement.lean` files and are intended; the linter warnings (an unused simp argument, the deprecated `push_neg`, an unused section variable) are those of the record. The Proof files print the axioms of their main theorems while they build. On the author's machine the build took about two minutes and reused an already built Mathlib v4.35.0 (`.lake/packages` is a local link to it, not committed); nothing was downloaded (`logs/build.log`).

## Files

- `QuditCodes/T1_general/`, `QuditCodes/T1_instances/`, `QuditCodes/T2_shift/`, `QuditCodes/T3_theorem6/`: each holds `Statement.lean` (definitions and theorem statements, proofs left as `sorry`) and `Proof.lean` (the same definitions and statements with proofs), the files of the Zenodo record with one change each (below).
- Registry files: `Challenge.lean` (the definitions and the twelve compared statements with `sorry`, copied from `T1_general/Statement.lean` and `T1_instances/Statement.lean`; imports only Mathlib), `Solution.lean` (imports `QuditCodes.T1_instances.Proof`; adds no declaration), `comparator-qudit-codes.json` (the twelve compared theorems and the three permitted axioms), `formalization.yaml` (registry metadata, v0.4), `LICENSE` (MIT).
- `Axioms.lean` (prints the axioms of the twelve theorems); `tools/CompareStatements.lean` (a local stand-in for Comparator: checks that each compared theorem has the same type in the two modules, that every constant behind it is identical in both, and that its proof uses only the three permitted axioms; it does not replay proofs through a kernel; it also compares each `Statement.lean` of the record with its `Proof.lean`), `tools/compare_names.txt`; `tools/ModuleAxioms.lean` (prints, for every theorem declared in a module, the axioms that Lean's `collectAxioms` finds).
- `logs/`: the build log and the log of every check below.

## Changes from the files of the Zenodo record

The eight Lean files are those of version 1.1 of the Zenodo record (file `lean_programs_runs.zip`, folder `lean/`; the zip's MD5 checksum d50d81b8ab07532f4211ec994208e09c is the one Zenodo lists, and the files' SHA-256 checksums are those of the record's `SHA256SUMS.txt`). The registry requires Lean's module system, so in each file the line `import Mathlib` was replaced by the module header:

```
module

public import Mathlib

@[expose] public section
```

Nothing else changed: no definition, statement, proof, comment or `#print axioms` line. The changed line is line 5 of each `Statement.lean`, and line 14 of `T1_general/Proof.lean`, line 15 of `T1_instances/Proof.lean` and of `T2_shift/Proof.lean`, line 11 of `T3_theorem6/Proof.lean` (the lines before it are the files' opening comment). The SHA-256 checksums of the files as deposited:

```
de99771adac884c1f4038bbc546b413a9e9436be0dbbfb3660fada6bcd1ef22e  lean/T1_general/Statement.lean
d1f1bc922896041bbcdcfb1f6b0cf49c48d0536f51e4aa487fef51802153d2df  lean/T1_general/Proof.lean
9e6d4634bbae843e60b0cb1947a09d6cc5fa3ace88c49c195e12cb82c2f9f4de  lean/T1_instances/Statement.lean
4e7080108d37892ec7ab5ac668ed15a4b75104bc230087448718f3362f3fb918  lean/T1_instances/Proof.lean
80dec9b8853277af52f816cd385830574b306ca52755e7251c7de697f8a72e1e  lean/T2_shift/Statement.lean
c9243368fc25086a57aa690d7fd10dd54533f127e3f519fe7751a8174f80298e  lean/T2_shift/Proof.lean
94076b633ece802d6518ba1abbe037466f121a0297812822b36824a91c8a6b18  lean/T3_theorem6/Statement.lean
767fdfd318d4ef33edf3eb4bc2964f6e3c1faf53cf4c3825141489393c572928  lean/T3_theorem6/Proof.lean
```

## Checks run on the author's machine

See `logs/` for the commands and their output: `lake build`; the axioms of the twelve compared theorems (`Axioms.lean`) and of every theorem in the four Proof files (`tools/ModuleAxioms.lean`): only `propext`, `Classical.choice` and `Quot.sound`, or fewer; the statement comparison of `Challenge` with `Solution` (`RESULT: PASS`), and of each `Statement.lean` of the record with its `Proof.lean` (all identical except `SingerLine.Inst.dmin_Q72_eq_8_of_rooted`, whose type differs only in the path by which Lean finds the ring structure of ZMod 7, because `Proof.lean` declares a `Fact (Nat.Prime 7)` instance; `logs/extra_checks_followup.log` shows that Lean proves the `Statement.lean` form from the `Proof.lean` theorem); a search of all Lean sources for `native_decide`, `sorry`, `unsafe`, `implemented_by`, `extern`, `axiom` declarations and kernel options; and two outside proof checkers shipped with the Lean 4.35.0 toolchain on this machine, con-ron and nanoda, run on exports made by `leanexport` of the compared theorems and of the main theorems of every Proof file: both accepted every export. `lake comparator` (the registry's checker) needs Linux and was not run locally.

## How to cite

If you use these results or files, please cite both:

- T. S. Orden, "The line bound for the qudit codes Q(p,2): a proof of an upper bound, the distance of Q(7,2), and two corrections", Zenodo, 2026. https://doi.org/10.5281/zenodo.25157582 (this link always opens the newest version; the note is not peer reviewed).
- T. S. Orden, qudit-codes-lean (Lean 4 proofs), https://github.com/Tyorden/qudit-codes-lean .

A machine-readable form is in `CITATION.cff`.

## Use of AI

Claude (Anthropic), a large language model, assisted this work under my direction: Claude agents found the results, wrote the proofs, the Lean files and the programs, and separate Claude agents checked them; I take full responsibility for the result.

## License

MIT for everything in this repository.
