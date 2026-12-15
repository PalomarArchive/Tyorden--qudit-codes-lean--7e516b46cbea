/-
T1 instances p = 3, 5, 7, 11, 13 (general theorem repeated so the file is self-contained).
Lean 4 proof file for the note. The general implication (T1 general) is repeated here.
Code of Kulhandjian and Hanzo, arXiv:2610.02392v1, eq. (14): H = (Hz | Hx) = (A | M_Q A) over F_p,
A = circ(tau_E), M_Q = circ(tau_Q), circ(t)_{ij} = t_{(i-j) mod n} (paper, Appendix Step 4).
A Pauli operator is a pair (a, b) = (Z part, X part); commutation form <(a,b),(a',b')> = a.b' - b.a' (eq. (3)).
Centralizer: commutes with every row of H. Stabilizer: row space of H. Weight: number of qudits i with
(a_i, b_i) /= (0, 0). d_min = least weight of a centralizer element outside the stabilizer.

Theorem: for any E, Q in Z_n with |E| = |Q| = p + 1, E a planar difference set (each nonzero d is
e' - e for exactly one pair), and the sumset counts N(m) = #{(e,q) : e + q = m} not divisible by p
whenever m is not in E and N(m) > 0, the vector (1_L, 1_L) with L = -E is a logical operator of
weight p + 1. Hence d_min <= p + 1.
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

lemma circ_mul_comm {p : ℕ} (E Q : Finset (ZMod n)) : circ p Q * circ p E = circ p E * circ p Q := by
  ext i k
  simp only [Matrix.mul_apply, circ]
  refine Fintype.sum_equiv (Equiv.subLeft (i + k)) _ _ ?_
  intro j
  have h1 : i - (Equiv.subLeft (i + k)) j = j - k := by simp [Equiv.subLeft_apply]; ring
  have h2 : (Equiv.subLeft (i + k)) j - k = i - j := by simp [Equiv.subLeft_apply]; ring
  rw [h1, h2, mul_comm]

lemma card_row_line (E : Finset (ZMod n)) (i : ZMod n) :
    (univ.filter (fun j : ZMod n => i - j ∈ E ∧ -j ∈ E)).card
      = (E.filter (fun e => e + i ∈ E)).card := by
  refine Finset.card_nbij' (fun j => -j) (fun e => -e) ?_ ?_ ?_ ?_
  · intro j hj
    simp only [mem_coe, mem_filter, mem_univ, true_and] at hj ⊢
    refine ⟨hj.2, ?_⟩
    have : -j + i = i - j := by ring
    rw [this]; exact hj.1
  · intro e he
    simp only [mem_coe, mem_filter, mem_univ, true_and, neg_neg] at he ⊢
    refine ⟨?_, he.1⟩
    have : i - -e = e + i := by ring
    rw [this]; exact he.2
  · intro j _; simp
  · intro e _; simp

lemma A_mulVec_indL {p : ℕ} [Fact p.Prime] (E : Finset (ZMod n)) (hE : E.card = p + 1)
    (hdiff : ∀ d : ZMod n, d ≠ 0 → (E.filter (fun e => e + d ∈ E)).card = 1) (i : ZMod n) :
    (circ p E *ᵥ indL p E) i = 1 := by
  have hsum : (circ p E *ᵥ indL p E) i
      = ((univ.filter (fun j : ZMod n => i - j ∈ E ∧ -j ∈ E)).card : ZMod p) := by
    simp only [Matrix.mulVec, dotProduct, circ, indL, mul_ite, mul_one, mul_zero]
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl ?_
    intro j _
    by_cases h1 : -j ∈ E <;> by_cases h2 : i - j ∈ E <;> simp [h1, h2]
  rw [hsum, card_row_line]
  by_cases hi : i = 0
  · subst hi
    have : E.filter (fun e => e + 0 ∈ E) = E := by
      ext e; simp
    rw [this, hE]; simp
  · rw [hdiff i hi]; simp

lemma M_mulVec_one {p : ℕ} [Fact p.Prime] (Q : Finset (ZMod n)) (i : ZMod n) :
    (circ p Q *ᵥ (fun _ => (1 : ZMod p))) i = (Q.card : ZMod p) := by
  simp only [Matrix.mulVec, dotProduct, circ, mul_one]
  rw [Finset.sum_boole]
  congr 1
  refine Finset.card_nbij' (fun j => i - j) (fun q => i - q) ?_ ?_ ?_ ?_
  · intro j hj
    simp only [mem_coe, mem_filter, mem_univ, true_and] at hj ⊢
    exact hj
  · intro q hq
    simp only [mem_coe, mem_filter, mem_univ, true_and] at hq ⊢
    simpa using hq
  · intro j _; simp
  · intro q _; simp

theorem lineOp_mem_centralizer {p : ℕ} [Fact p.Prime] (E Q : Finset (ZMod n)) (hE : E.card = p + 1)
    (hQ : Q.card = p + 1)
    (hdiff : ∀ d : ZMod n, d ≠ 0 → (E.filter (fun e => e + d ∈ E)).card = 1) :
    lineOp p E ∈ centralizer p E Q := by
  intro i
  have hA : circ p E *ᵥ indL p E = fun _ => (1 : ZMod p) := by
    funext k; exact A_mulVec_indL E hE hdiff k
  have e1 : indL p E ⬝ᵥ (Hx p E Q i) = ((circ p Q * circ p E) *ᵥ indL p E) i := by
    simp only [Matrix.mulVec, Hx]; rw [dotProduct_comm]
  have e2 : indL p E ⬝ᵥ (Hz p E i) = (circ p E *ᵥ indL p E) i := by
    simp only [Matrix.mulVec, Hz]; rw [dotProduct_comm]
  simp only [symp, gen, lineOp]
  rw [e1, e2, ← Matrix.mulVec_mulVec, hA, M_mulVec_one, hQ]
  simp

lemma vecMul_indL_M {p : ℕ} [Fact p.Prime] (E Q : Finset (ZMod n)) (m : ZMod n) :
    (indL p E ᵥ* circ p Q) (-m) = (N E Q m : ZMod p) := by
  have hsum : (indL p E ᵥ* circ p Q) (-m)
      = ((univ.filter (fun x : ZMod n => -x ∈ E ∧ x - -m ∈ Q)).card : ZMod p) := by
    simp only [Matrix.vecMul, dotProduct, circ, indL, ite_mul, one_mul, zero_mul]
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl ?_
    intro j _
    by_cases h1 : -j ∈ E <;> by_cases h2 : j - -m ∈ Q <;> simp [h1, h2]
  rw [hsum]
  congr 1
  unfold N
  refine Finset.card_nbij' (fun x => (-x, x + m)) (fun y => -y.1) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hx
    simp only [coe_filter, mem_product, Set.mem_ofPred_eq]
    have : x - -m = x + m := by ring
    rw [this] at hx
    exact ⟨⟨hx.1, hx.2⟩, by ring⟩
  · intro y hy
    simp only [coe_filter, mem_product, Set.mem_ofPred_eq] at hy
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, neg_neg]
    refine ⟨hy.1.1, ?_⟩
    have : -y.1 - -m = y.2 := by rw [← hy.2]; ring
    rw [this]; exact hy.1.2
  · intro x _; simp
  · intro y hy
    simp only [coe_filter, mem_product, Set.mem_ofPred_eq] at hy
    ext
    · simp
    · simp only; rw [← hy.2]; ring

theorem lineOp_not_mem_stabilizer {p : ℕ} [Fact p.Prime] (E Q : Finset (ZMod n)) (hE : E.card = p + 1)
    (hQ : Q.card = p + 1)
    (hdiff : ∀ d : ZMod n, d ≠ 0 → (E.filter (fun e => e + d ∈ E)).card = 1)
    (hN : ∀ m, m ∉ E → 0 < N E Q m → ¬ p ∣ N E Q m) :
    lineOp p E ∉ stabilizer p E Q := by
  rintro ⟨u, hu⟩
  simp only [lineOp, Prod.mk.injEq] at hu
  obtain ⟨h1, h2⟩ := hu
  -- indL = u A and indL = u (M A) = u (A M) = (u A) M = indL M
  have hfix : indL p E ᵥ* circ p Q = indL p E := by
    calc indL p E ᵥ* circ p Q = (u ᵥ* Hz p E) ᵥ* circ p Q := by rw [← h1]
      _ = u ᵥ* (circ p E * circ p Q) := by rw [Matrix.vecMul_vecMul]; rfl
      _ = u ᵥ* Hx p E Q := by rw [Hx, circ_mul_comm]
      _ = indL p E := h2.symm
  -- a nonzero element of Q
  have hQ2 : 1 < Q.card := by rw [hQ]; have := (Fact.out : p.Prime).two_le; omega
  obtain ⟨q, hq, hq0⟩ : ∃ q ∈ Q, q ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    have : Q ⊆ {0} := fun x hx => by simp [hcon x hx]
    have := Finset.card_le_card this
    simp at this; omega
  -- some e ∈ E with e + q ∉ E
  obtain ⟨e, he, heq⟩ : ∃ e ∈ E, e + q ∉ E := by
    by_contra hcon
    push_neg at hcon
    have hf : E.filter (fun e => e + q ∈ E) = E := Finset.filter_true_of_mem hcon
    have := hdiff q hq0
    rw [hf, hE] at this
    have := (Fact.out : p.Prime).two_le; omega
  set m := e + q with hm
  have hpos : 0 < N E Q m := by
    unfold N
    apply Finset.card_pos.mpr
    exact ⟨(e, q), by simp [he, hq, hm]⟩
  have hval := congrFun hfix (-m)
  rw [vecMul_indL_M] at hval
  have hz : indL p E (-m) = 0 := by
    simp only [indL, neg_neg]; exact ite_eq_right_iff.mpr (fun h => absurd h heq)
  rw [hz] at hval
  exact hN m heq hpos ((ZMod.natCast_eq_zero_iff _ _).mp hval)

theorem weight_lineOp {p : ℕ} [Fact p.Prime] (E : Finset (ZMod n)) (hE : E.card = p + 1) :
    weight (lineOp p E) = p + 1 := by
  have hne : (1 : ZMod p) ≠ 0 := one_ne_zero
  unfold weight lineOp
  rw [← hE]
  refine Finset.card_nbij' (fun x => -x) (fun e => -e) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, indL, or_self] at hx
    simp only [mem_coe]
    by_contra h; simp [h] at hx
  · intro e he
    simp only [mem_coe] at he
    simp [indL, he, hne]
  · intro x _; simp
  · intro e _; simp

/-- Main theorem (T1, general form). -/
theorem line_logical {p : ℕ} [Fact p.Prime] (E Q : Finset (ZMod n)) (hE : E.card = p + 1) (hQ : Q.card = p + 1)
    (hdiff : ∀ d : ZMod n, d ≠ 0 → (E.filter (fun e => e + d ∈ E)).card = 1)
    (hN : ∀ m, m ∉ E → 0 < N E Q m → ¬ p ∣ N E Q m) :
    IsLogical p E Q (lineOp p E) ∧ weight (lineOp p E) = p + 1 :=
  ⟨⟨lineOp_mem_centralizer E Q hE hQ hdiff, lineOp_not_mem_stabilizer E Q hE hQ hdiff hN⟩,
    weight_lineOp E hE⟩

/-- Corollary: d_min <= p + 1. -/
theorem dmin_le {p : ℕ} [Fact p.Prime] (E Q : Finset (ZMod n)) (hE : E.card = p + 1) (hQ : Q.card = p + 1)
    (hdiff : ∀ d : ZMod n, d ≠ 0 → (E.filter (fun e => e + d ∈ E)).card = 1)
    (hN : ∀ m, m ∉ E → 0 < N E Q m → ¬ p ∣ N E Q m) :
    dmin p E Q ≤ p + 1 :=
  Nat.sInf_le ⟨lineOp p E, line_logical E Q hE hQ hdiff hN⟩

end SingerLine


namespace SingerLine.Inst

/-- p = 3: E = {i : Tr(alpha^i) = 0}, Q = {i : Tr(alpha^(2i)) = 0} in Z_13, alpha a root of x^3+2x^2+x+1 (the paper's worked-example polynomial).
    These lists come from programs/field.py (outside Lean). -/
def E3 : Finset (ZMod 13) := {0, 7, 8, 11}
def Q3 : Finset (ZMod 13) := {0, 4, 10, 12}
instance fact3 : Fact (Nat.Prime 3) := ⟨by norm_num⟩
theorem hE3 : E3.card = 3 + 1 := by decide +kernel
theorem hQ3 : Q3.card = 3 + 1 := by decide +kernel
theorem hdiff3 : ∀ d : ZMod 13, d ≠ 0 → (E3.filter (fun e => e + d ∈ E3)).card = 1 := by decide +kernel
theorem hN3 : ∀ m, m ∉ E3 → 0 < N E3 Q3 m → ¬ 3 ∣ N E3 Q3 m := by decide +kernel
theorem line_logical_3 : IsLogical 3 E3 Q3 (lineOp 3 E3) ∧ weight (lineOp 3 E3) = 3 + 1 :=
  line_logical E3 Q3 hE3 hQ3 hdiff3 hN3
theorem dmin_le_3 : dmin 3 E3 Q3 ≤ 3 + 1 := dmin_le E3 Q3 hE3 hQ3 hdiff3 hN3

/-- p = 5: E = {i : Tr(alpha^i) = 0}, Q = {i : Tr(alpha^(2i)) = 0} in Z_31, alpha a root of x^3+x^2+2 (reproduces the paper's printed Q(5,2) witness).
    These lists come from programs/field.py (outside Lean). -/
def E5 : Finset (ZMod 31) := {6, 8, 9, 14, 26, 30}
def Q5 : Finset (ZMod 31) := {3, 4, 7, 13, 15, 20}
instance fact5 : Fact (Nat.Prime 5) := ⟨by norm_num⟩
theorem hE5 : E5.card = 5 + 1 := by decide +kernel
theorem hQ5 : Q5.card = 5 + 1 := by decide +kernel
theorem hdiff5 : ∀ d : ZMod 31, d ≠ 0 → (E5.filter (fun e => e + d ∈ E5)).card = 1 := by decide +kernel
theorem hN5 : ∀ m, m ∉ E5 → 0 < N E5 Q5 m → ¬ 5 ∣ N E5 Q5 m := by decide +kernel
theorem line_logical_5 : IsLogical 5 E5 Q5 (lineOp 5 E5) ∧ weight (lineOp 5 E5) = 5 + 1 :=
  line_logical E5 Q5 hE5 hQ5 hdiff5 hN5
theorem dmin_le_5 : dmin 5 E5 Q5 ≤ 5 + 1 := dmin_le E5 Q5 hE5 hQ5 hdiff5 hN5

/-- p = 7: E = {i : Tr(alpha^i) = 0}, Q = {i : Tr(alpha^(2i)) = 0} in Z_57, alpha a root of x^3+x^2+x+2.
    These lists come from programs/field.py (outside Lean). -/
def E7 : Finset (ZMod 57) := {4, 19, 24, 25, 28, 36, 38, 54}
def Q7 : Finset (ZMod 57) := {2, 12, 14, 18, 19, 27, 38, 41}
instance fact7 : Fact (Nat.Prime 7) := ⟨by norm_num⟩
theorem hE7 : E7.card = 7 + 1 := by decide +kernel
theorem hQ7 : Q7.card = 7 + 1 := by decide +kernel
theorem hdiff7 : ∀ d : ZMod 57, d ≠ 0 → (E7.filter (fun e => e + d ∈ E7)).card = 1 := by decide +kernel
theorem hN7 : ∀ m, m ∉ E7 → 0 < N E7 Q7 m → ¬ 7 ∣ N E7 Q7 m := by decide +kernel
theorem line_logical_7 : IsLogical 7 E7 Q7 (lineOp 7 E7) ∧ weight (lineOp 7 E7) = 7 + 1 :=
  line_logical E7 Q7 hE7 hQ7 hdiff7 hN7
theorem dmin_le_7 : dmin 7 E7 Q7 ≤ 7 + 1 := dmin_le E7 Q7 hE7 hQ7 hdiff7 hN7

/-- p = 11: E = {i : Tr(alpha^i) = 0}, Q = {i : Tr(alpha^(2i)) = 0} in Z_133, alpha a root of x^3+x^2+3.
    These lists come from programs/field.py (outside Lean). -/
def E11 : Finset (ZMod 133) := {12, 30, 34, 39, 45, 64, 96, 108, 122, 124, 125, 132}
def Q11 : Finset (ZMod 133) := {6, 15, 17, 32, 48, 54, 61, 62, 66, 86, 89, 129}
instance fact11 : Fact (Nat.Prime 11) := ⟨by norm_num⟩
theorem hE11 : E11.card = 11 + 1 := by decide +kernel
theorem hQ11 : Q11.card = 11 + 1 := by decide +kernel
theorem hdiff11 : ∀ d : ZMod 133, d ≠ 0 → (E11.filter (fun e => e + d ∈ E11)).card = 1 := by decide +kernel
theorem hN11 : ∀ m, m ∉ E11 → 0 < N E11 Q11 m → ¬ 11 ∣ N E11 Q11 m := by decide +kernel
theorem line_logical_11 : IsLogical 11 E11 Q11 (lineOp 11 E11) ∧ weight (lineOp 11 E11) = 11 + 1 :=
  line_logical E11 Q11 hE11 hQ11 hdiff11 hN11
theorem dmin_le_11 : dmin 11 E11 Q11 ≤ 11 + 1 := dmin_le E11 Q11 hE11 hQ11 hdiff11 hN11

/-- p = 13: E = {i : Tr(alpha^i) = 0}, Q = {i : Tr(alpha^(2i)) = 0} in Z_183, alpha a root of x^3+x^2+2.
    These lists come from programs/field.py (outside Lean). -/
def E13 : Finset (ZMod 183) := {8, 14, 19, 33, 61, 63, 64, 71, 87, 100, 104, 122, 170, 182}
def Q13 : Finset (ZMod 183) := {4, 7, 32, 50, 52, 61, 85, 91, 101, 108, 122, 123, 127, 135}
instance fact13 : Fact (Nat.Prime 13) := ⟨by norm_num⟩
theorem hE13 : E13.card = 13 + 1 := by decide +kernel
theorem hQ13 : Q13.card = 13 + 1 := by decide +kernel
theorem hdiff13 : ∀ d : ZMod 183, d ≠ 0 → (E13.filter (fun e => e + d ∈ E13)).card = 1 := by decide +kernel
theorem hN13 : ∀ m, m ∉ E13 → 0 < N E13 Q13 m → ¬ 13 ∣ N E13 Q13 m := by decide +kernel
theorem line_logical_13 : IsLogical 13 E13 Q13 (lineOp 13 E13) ∧ weight (lineOp 13 E13) = 13 + 1 :=
  line_logical E13 Q13 hE13 hQ13 hdiff13 hN13
theorem dmin_le_13 : dmin 13 E13 Q13 ≤ 13 + 1 := dmin_le E13 Q13 hE13 hQ13 hdiff13 hN13

end SingerLine.Inst

#print axioms SingerLine.line_logical
#print axioms SingerLine.Inst.dmin_le_3
#print axioms SingerLine.Inst.line_logical_3
#print axioms SingerLine.Inst.dmin_le_5
#print axioms SingerLine.Inst.line_logical_5
#print axioms SingerLine.Inst.dmin_le_7
#print axioms SingerLine.Inst.line_logical_7
#print axioms SingerLine.Inst.dmin_le_11
#print axioms SingerLine.Inst.line_logical_11
#print axioms SingerLine.Inst.dmin_le_13
#print axioms SingerLine.Inst.line_logical_13
