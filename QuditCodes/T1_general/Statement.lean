/-
General implication: four properties of E and Q give a logical operator of weight p+1.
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

theorem line_logical {p : ℕ} [Fact p.Prime] (E Q : Finset (ZMod n)) (hE : E.card = p + 1) (hQ : Q.card = p + 1)
    (hdiff : ∀ d : ZMod n, d ≠ 0 → (E.filter (fun e => e + d ∈ E)).card = 1)
    (hN : ∀ m, m ∉ E → 0 < N E Q m → ¬ p ∣ N E Q m) :
    IsLogical p E Q (lineOp p E) ∧ weight (lineOp p E) = p + 1 := sorry

theorem dmin_le {p : ℕ} [Fact p.Prime] (E Q : Finset (ZMod n)) (hE : E.card = p + 1) (hQ : Q.card = p + 1)
    (hdiff : ∀ d : ZMod n, d ≠ 0 → (E.filter (fun e => e + d ∈ E)).card = 1)
    (hN : ∀ m, m ∉ E → 0 < N E Q m → ¬ p ∣ N E Q m) :
    dmin p E Q ≤ p + 1 := sorry

end SingerLine
