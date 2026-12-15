module

public import Mathlib

@[expose] public section

/-!
Statements only (proofs are `sorry`). The definitions and the two general theorems are copied from
`QuditCodes/T1_general/Statement.lean`, and the block `SingerLine.Inst` from
`QuditCodes/T1_instances/Statement.lean`, the statement files of the Zenodo record
https://doi.org/10.5281/zenodo.25157582 (version 1.1: https://doi.org/10.5281/zenodo.25180163).
The proofs of all twelve theorems are in `QuditCodes/T1_instances/Proof.lean`.

Source of the codes: M. Kulhandjian and L. Hanzo, arXiv:2610.02392 (version 1), the codes Q(p,2)
with check matrix H = (A | M_Q A) over F_p, A = circ(E), M_Q = circ(Q), and Conjecture 25:
"For prime p odd, d_min(Q(p,2)) <= p+1."

What Lean checks here: (1) for every prime p, every n >= 1 and all sets E, Q of Z_n with four
properties (|E| = p+1; each nonzero difference occurs exactly once in E; |Q| = p+1; a positive
count N(m) is never a multiple of p for m outside E), the line operator is a logical operator of
weight p+1, so d_min <= p+1; (2) the four properties, and so the conclusion, for explicit sets
E, Q for p = 3, 5, 7, 11, 13. Lean does not check that the four properties hold for every odd
prime (a written proof in the note), nor that the explicit sets are the sets of the source's
construction (checked by programs). In these files d_min is an infimum of a set of natural
numbers (0 for the empty set); each upper bound comes with an explicit logical operator.
-/

open Finset Matrix

namespace SingerLine

variable {n : ℕ} [NeZero n]

/-- circulant 0/1 matrix over `ZMod p` of a set `S` of `ZMod n`: entry (i, j) is 1 iff i - j ∈ S -/
def circ (p : ℕ) (S : Finset (ZMod n)) : Matrix (ZMod n) (ZMod n) (ZMod p) :=
  fun i j => if i - j ∈ S then 1 else 0

/-- Z block of the check matrix -/
def Hz (p : ℕ) (E : Finset (ZMod n)) : Matrix (ZMod n) (ZMod n) (ZMod p) := circ p E

/-- X block of the check matrix -/
def Hx (p : ℕ) (E Q : Finset (ZMod n)) : Matrix (ZMod n) (ZMod n) (ZMod p) := circ p Q * circ p E

/-- a Pauli operator up to phase: (Z part, X part) -/
abbrev Pauli (n p : ℕ) := (ZMod n → ZMod p) × (ZMod n → ZMod p)

/-- the commutation (symplectic) form a.b' - b.a' -/
def symp {p : ℕ} (v w : Pauli n p) : ZMod p := v.1 ⬝ᵥ w.2 - v.2 ⬝ᵥ w.1

/-- stabilizer generator i: row i of (Hz | Hx) -/
def gen (p : ℕ) (E Q : Finset (ZMod n)) (i : ZMod n) : Pauli n p := (Hz p E i, Hx p E Q i)

def centralizer (p : ℕ) (E Q : Finset (ZMod n)) : Set (Pauli n p) :=
  {v | ∀ i, symp v (gen p E Q i) = 0}

/-- the stabilizer as the row space of (Hz | Hx) -/
def stabilizer (p : ℕ) (E Q : Finset (ZMod n)) : Set (Pauli n p) :=
  {v | ∃ u : ZMod n → ZMod p, v = (u ᵥ* Hz p E, u ᵥ* Hx p E Q)}

/-- Pauli weight: qudits where the operator is not the identity -/
def weight {p : ℕ} (v : Pauli n p) : ℕ := (univ.filter (fun i => v.1 i ≠ 0 ∨ v.2 i ≠ 0)).card

def IsLogical (p : ℕ) (E Q : Finset (ZMod n)) (v : Pauli n p) : Prop :=
  v ∈ centralizer p E Q ∧ v ∉ stabilizer p E Q

/-- minimum distance: least weight of a logical operator (sInf of the empty set is 0) -/
noncomputable def dmin (p : ℕ) (E Q : Finset (ZMod n)) : ℕ :=
  sInf {w | ∃ v : Pauli n p, IsLogical p E Q v ∧ weight v = w}

/-- sumset count N(m) = #{(e, q) ∈ E × Q : e + q = m} -/
def N (E Q : Finset (ZMod n)) (m : ZMod n) : ℕ := ((E ×ˢ Q).filter (fun x => x.1 + x.2 = m)).card

/-- indicator of the line L = -E (the support of row 0 of A) -/
def indL (p : ℕ) (E : Finset (ZMod n)) : ZMod n → ZMod p := fun x => if -x ∈ E then 1 else 0

/-- the line operator: (1_L, 1_L) -/
def lineOp (p : ℕ) (E : Finset (ZMod n)) : Pauli n p := (indL p E, indL p E)

theorem line_logical {p : ℕ} [Fact p.Prime] (E Q : Finset (ZMod n)) (hE : E.card = p + 1) (hQ : Q.card = p + 1)
    (hdiff : ∀ d : ZMod n, d ≠ 0 → (E.filter (fun e => e + d ∈ E)).card = 1)
    (hN : ∀ m, m ∉ E → 0 < N E Q m → ¬ p ∣ N E Q m) :
    IsLogical p E Q (lineOp p E) ∧ weight (lineOp p E) = p + 1 := sorry

theorem dmin_le {p : ℕ} [Fact p.Prime] (E Q : Finset (ZMod n)) (hE : E.card = p + 1) (hQ : Q.card = p + 1)
    (hdiff : ∀ d : ZMod n, d ≠ 0 → (E.filter (fun e => e + d ∈ E)).card = 1)
    (hN : ∀ m, m ∉ E → 0 < N E Q m → ¬ p ∣ N E Q m) :
    dmin p E Q ≤ p + 1 := sorry

end SingerLine

namespace SingerLine.Inst
def E3 : Finset (ZMod 13) := {0, 7, 8, 11}
def Q3 : Finset (ZMod 13) := {0, 4, 10, 12}
instance fact3 : Fact (Nat.Prime 3) := ⟨by norm_num⟩
theorem line_logical_3 : IsLogical 3 E3 Q3 (lineOp 3 E3) ∧ weight (lineOp 3 E3) = 3 + 1 := sorry
theorem dmin_le_3 : dmin 3 E3 Q3 ≤ 3 + 1 := sorry
def E5 : Finset (ZMod 31) := {6, 8, 9, 14, 26, 30}
def Q5 : Finset (ZMod 31) := {3, 4, 7, 13, 15, 20}
instance fact5 : Fact (Nat.Prime 5) := ⟨by norm_num⟩
theorem line_logical_5 : IsLogical 5 E5 Q5 (lineOp 5 E5) ∧ weight (lineOp 5 E5) = 5 + 1 := sorry
theorem dmin_le_5 : dmin 5 E5 Q5 ≤ 5 + 1 := sorry
def E7 : Finset (ZMod 57) := {4, 19, 24, 25, 28, 36, 38, 54}
def Q7 : Finset (ZMod 57) := {2, 12, 14, 18, 19, 27, 38, 41}
instance fact7 : Fact (Nat.Prime 7) := ⟨by norm_num⟩
theorem line_logical_7 : IsLogical 7 E7 Q7 (lineOp 7 E7) ∧ weight (lineOp 7 E7) = 7 + 1 := sorry
theorem dmin_le_7 : dmin 7 E7 Q7 ≤ 7 + 1 := sorry
def E11 : Finset (ZMod 133) := {12, 30, 34, 39, 45, 64, 96, 108, 122, 124, 125, 132}
def Q11 : Finset (ZMod 133) := {6, 15, 17, 32, 48, 54, 61, 62, 66, 86, 89, 129}
instance fact11 : Fact (Nat.Prime 11) := ⟨by norm_num⟩
theorem line_logical_11 : IsLogical 11 E11 Q11 (lineOp 11 E11) ∧ weight (lineOp 11 E11) = 11 + 1 := sorry
theorem dmin_le_11 : dmin 11 E11 Q11 ≤ 11 + 1 := sorry
def E13 : Finset (ZMod 183) := {8, 14, 19, 33, 61, 63, 64, 71, 87, 100, 104, 122, 170, 182}
def Q13 : Finset (ZMod 183) := {4, 7, 32, 50, 52, 61, 85, 91, 101, 108, 122, 123, 127, 135}
instance fact13 : Fact (Nat.Prime 13) := ⟨by norm_num⟩
theorem line_logical_13 : IsLogical 13 E13 Q13 (lineOp 13 E13) ∧ weight (lineOp 13 E13) = 13 + 1 := sorry
theorem dmin_le_13 : dmin 13 E13 Q13 ≤ 13 + 1 := sorry
end SingerLine.Inst
