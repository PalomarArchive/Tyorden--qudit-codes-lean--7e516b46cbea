/-
Shift lemma and the conditional statement d_min(Q(7,2)) = 8.
Statement only (proofs are sorry). Definitions identical to Proof.lean.
-/
module

public import Mathlib

@[expose] public section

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

def shiftV {p : ℕ} (t : ZMod n) (a : ZMod n → ZMod p) : ZMod n → ZMod p := fun i => a (i - t)
def shift {p : ℕ} (t : ZMod n) (v : Pauli n p) : Pauli n p := (shiftV t v.1, shiftV t v.2)
lemma shift_logical {p : ℕ} (E Q : Finset (ZMod n)) (t : ZMod n) (v : Pauli n p)
    (hv : IsLogical p E Q v) : IsLogical p E Q (shift t v) := sorry
lemma weight_shift {p : ℕ} (t : ZMod n) (v : Pauli n p) : weight (shift t v) = weight v := sorry
theorem rooted_suffices {p : ℕ} (E Q : Finset (ZMod n)) (w : ℕ)
    (hroot : ∀ v : Pauli n p, IsLogical p E Q v → (v.1 0 ≠ 0 ∨ v.2 0 ≠ 0) → w ≤ weight v) :
    ∀ v : Pauli n p, IsLogical p E Q v → w ≤ weight v := sorry
end SingerLine
namespace SingerLine.Inst
def E7 : Finset (ZMod 57) := {4, 19, 24, 25, 28, 36, 38, 54}
def Q7 : Finset (ZMod 57) := {2, 12, 14, 18, 19, 27, 38, 41}
theorem dmin_Q72_eq_8_of_rooted
    (hroot : ∀ v : Pauli 57 7, IsLogical 7 E7 Q7 v → (v.1 0 ≠ 0 ∨ v.2 0 ≠ 0) → 8 ≤ weight v) :
    dmin 7 E7 Q7 = 8 := sorry
end SingerLine.Inst
