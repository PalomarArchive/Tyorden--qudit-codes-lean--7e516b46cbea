/-
Lean 4 proof file for the note (T3): Theorem 6 of Kulhandjian and Hanzo, arXiv:2610.02392v1, as printed,
claims d_min >= q + 1 for the code H = (A | M_Q A) for every prime power q and d >= 2. Counterexamples:
Q(3,2) (q = 3, d = 2, n = 13) has a logical operator of weight 3 < 4, and Q(3,3) (q = 3, d = 3, n = 40) one
of weight 2 < 4. Same definitions as the T1 files (circulants, check matrix, commutation form, centralizer,
stabilizer as row space, Pauli weight). Non-membership in the stabilizer is shown by a centralizer element w
with nonzero commutation form against v (the stabilizer commutes with the whole centralizer: lemma stab_orth).
E, Q below come from programs_1/field.py: Q(3,2) with alpha a root of x^3+2x^2+x+1 (the paper's worked-example
polynomial), Q(3,3) with alpha a root of x^4+x+2 (the paper's Section VII-A polynomial).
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

theorem stab_orth {p : ℕ} (E Q : Finset (ZMod n)) (v w : Pauli n p)
    (hv : v ∈ stabilizer p E Q) (hw : w ∈ centralizer p E Q) : symp v w = 0 := by
  obtain ⟨u, rfl⟩ := hv
  have hz : Hz p E *ᵥ w.2 - Hx p E Q *ᵥ w.1 = 0 := by
    funext i
    have := hw i
    simp only [symp, gen] at this
    simp only [Pi.sub_apply, Pi.zero_apply, Matrix.mulVec]
    rw [dotProduct_comm (Hz p E i), dotProduct_comm (Hx p E Q i)]
    rw [← neg_sub, this, neg_zero]
  simp only [symp]
  rw [← Matrix.dotProduct_mulVec, ← Matrix.dotProduct_mulVec, ← dotProduct_sub, hz, dotProduct_zero]

theorem logical_of_witness {p : ℕ} (E Q : Finset (ZMod n)) (v w : Pauli n p)
    (hv : v ∈ centralizer p E Q) (hw : w ∈ centralizer p E Q) (hvw : symp v w ≠ 0) :
    IsLogical p E Q v := ⟨hv, fun hs => hvw (stab_orth E Q v w hs hw)⟩

namespace Counter

/-- a vector given by its list of values -/
def vec {m p : ℕ} (l : List (ZMod p)) : ZMod m → ZMod p := fun i => l.getD i.val 0

def E32 : Finset (ZMod 13) := {0, 7, 8, 11}
def Q32 : Finset (ZMod 13) := {0, 4, 10, 12}
/-- v = Z_0 Z_1 Z_4 (Z part 1 on qudits 0, 1, 4; X part 0) -/
def v32 : Pauli 13 3 := (vec [1,1,0,0,1], vec [])
def w32 : Pauli 13 3 := (vec [2,0,2,1,0,0,0,0,0,0,0,0,0], vec [2,2,0,1,0,0,0,0,0,0,0,0,0])

theorem v32_cent : v32 ∈ centralizer 3 E32 Q32 := by
  unfold centralizer; decide +kernel
theorem w32_cent : w32 ∈ centralizer 3 E32 Q32 := by
  unfold centralizer; decide +kernel
theorem v32_w32 : symp v32 w32 ≠ 0 := by decide +kernel
theorem v32_weight : weight v32 = 3 := by decide +kernel

/-- Q(3,2): a logical operator of weight 3 < q + 1 = 4. -/
theorem Q32_counterexample : IsLogical 3 E32 Q32 v32 ∧ weight v32 = 3 ∧ weight v32 < 3 + 1 :=
  ⟨logical_of_witness E32 Q32 v32 w32 v32_cent w32_cent v32_w32, v32_weight, by rw [v32_weight]; norm_num⟩

theorem Q32_dmin_lt : dmin 3 E32 Q32 < 3 + 1 :=
  lt_of_le_of_lt (Nat.sInf_le ⟨v32, Q32_counterexample.1, rfl⟩) (by rw [v32_weight]; norm_num)

def E33 : Finset (ZMod 40) := {1, 2, 3, 5, 6, 9, 14, 15, 18, 20, 25, 27, 35}
def Q33 : Finset (ZMod 40) := {1, 3, 7, 9, 10, 21, 23, 27, 29, 30}
/-- v = Z_0^2 Z_20 -/
def v33 : Pauli 40 3 := (fun i => if i = 0 then 2 else if i = 20 then 1 else 0, fun _ => 0)
def w33 : Pauli 40 3 := (vec [1,1,1,2,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0], vec [2,2,0,0,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])

theorem v33_cent : v33 ∈ centralizer 3 E33 Q33 := by
  unfold centralizer; decide +kernel
theorem w33_cent : w33 ∈ centralizer 3 E33 Q33 := by
  unfold centralizer; decide +kernel
theorem v33_w33 : symp v33 w33 ≠ 0 := by decide +kernel
theorem v33_weight : weight v33 = 2 := by decide +kernel

/-- Q(3,3): a logical operator of weight 2 < q + 1 = 4. -/
theorem Q33_counterexample : IsLogical 3 E33 Q33 v33 ∧ weight v33 = 2 ∧ weight v33 < 3 + 1 :=
  ⟨logical_of_witness E33 Q33 v33 w33 v33_cent w33_cent v33_w33, v33_weight, by rw [v33_weight]; norm_num⟩

theorem Q33_dmin_lt : dmin 3 E33 Q33 < 3 + 1 :=
  lt_of_le_of_lt (Nat.sInf_le ⟨v33, Q33_counterexample.1, rfl⟩) (by rw [v33_weight]; norm_num)

end Counter
end SingerLine

#print axioms SingerLine.Counter.Q32_counterexample
#print axioms SingerLine.Counter.Q32_dmin_lt
#print axioms SingerLine.Counter.Q33_counterexample
#print axioms SingerLine.Counter.Q33_dmin_lt
