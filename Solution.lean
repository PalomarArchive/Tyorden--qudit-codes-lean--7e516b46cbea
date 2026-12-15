module

public import QuditCodes.T1_instances.Proof

/-!
# Solution: the line bound d_min <= p+1 for the codes Q(p,2)

This module imports the proofs. It adds no declaration of its own: every declaration of
`Challenge.lean` is already in `QuditCodes/T1_instances/Proof.lean` under the same name.

* The definitions of the namespace `SingerLine` (`circ`, `Hz`, `Hx`, `Pauli`, `symp`, `gen`,
  `centralizer`, `stabilizer`, `weight`, `IsLogical`, `dmin`, `N`, `indL`, `lineOp`) and the
  general theorems `SingerLine.line_logical` and `SingerLine.dmin_le` are in that file, word for
  word as in `Challenge.lean` (the same text as in `QuditCodes/T1_general/Proof.lean`).
* The explicit sets `SingerLine.Inst.E3`, `Q3`, ..., `E13`, `Q13` and the theorems
  `SingerLine.Inst.line_logical_p` and `SingerLine.Inst.dmin_le_p` for p = 3, 5, 7, 11, 13 are in
  that file; the four properties of each pair of sets are checked by the kernel
  (`decide +kernel`).

Comparator checks that each compared theorem here has the same statement as in
`Challenge.lean`, built on the same definitions, and that its proof uses only `propext`,
`Quot.sound` and `Classical.choice`.
-/
