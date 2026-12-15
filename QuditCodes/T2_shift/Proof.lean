/-
T2 (shift lemma and the reduction of d_min(Q(7,2)) = 8 to supports through qudit 0). T1 general part repeated so the file is self-contained.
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
    push Not at hcon
    have : Q ⊆ {0} := fun x hx => by simp [hcon x hx]
    have := Finset.card_le_card this
    simp at this; omega
  -- some e ∈ E with e + q ∉ E
  obtain ⟨e, he, heq⟩ : ∃ e ∈ E, e + q ∉ E := by
    by_contra hcon
    push Not at hcon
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


/-! ## Cyclic shifts -/

/-- shift a vector by t: (shiftV t a) i = a (i - t) -/
def shiftV {p : ℕ} (t : ZMod n) (a : ZMod n → ZMod p) : ZMod n → ZMod p := fun i => a (i - t)

def shift {p : ℕ} (t : ZMod n) (v : Pauli n p) : Pauli n p := (shiftV t v.1, shiftV t v.2)

lemma circ_shift {p : ℕ} (S : Finset (ZMod n)) (t i j : ZMod n) :
    circ p S i (j + t) = circ p S (i - t) j := by
  simp only [circ]; congr 2; ring

lemma Hx_shift {p : ℕ} (E Q : Finset (ZMod n)) (t i j : ZMod n) :
    Hx p E Q i (j + t) = Hx p E Q (i - t) j := by
  simp only [Hx, Matrix.mul_apply]
  refine Fintype.sum_equiv (Equiv.addRight (-t)) _ _ ?_
  intro k
  simp only [Equiv.coe_addRight, circ]
  have h1 : i - k = i - t - (k + -t) := by ring
  have h2 : k - (j + t) = k + -t - j := by ring
  rw [h1, h2]
  try rfl

lemma dot_shift {p : ℕ} (t : ZMod n) (a r : ZMod n → ZMod p) :
    shiftV t a ⬝ᵥ r = a ⬝ᵥ (fun j => r (j + t)) := by
  simp only [dotProduct, shiftV]
  refine Fintype.sum_equiv (Equiv.addRight (-t)) _ _ ?_
  intro j
  simp only [Equiv.coe_addRight]
  have : j - t = j + -t := by ring
  rw [this, neg_add_cancel_right]

lemma shift_centralizer {p : ℕ} (E Q : Finset (ZMod n)) (t : ZMod n) (v : Pauli n p)
    (hv : v ∈ centralizer p E Q) : shift t v ∈ centralizer p E Q := by
  intro i
  have := hv (i - t)
  simp only [symp, gen, shift] at this ⊢
  rw [dot_shift, dot_shift]
  have e1 : (fun j => Hx p E Q i (j + t)) = Hx p E Q (i - t) := by
    funext j; exact Hx_shift E Q t i j
  have e2 : (fun j => Hz p E i (j + t)) = Hz p E (i - t) := by
    funext j; exact circ_shift E t i j
  rw [e1, e2]; exact this

lemma shiftV_vecMul {p : ℕ} (S : Finset (ZMod n)) (t : ZMod n) (u : ZMod n → ZMod p) :
    shiftV t (u ᵥ* circ p S) = shiftV t u ᵥ* circ p S := by
  funext i
  simp only [shiftV, Matrix.vecMul, dotProduct]
  refine (Fintype.sum_equiv (Equiv.addRight t) _ _ ?_)
  intro k
  simp only [Equiv.coe_addRight, circ]
  have h1 : k - (i - t) = k + t - i := by ring
  have h2 : k + t - t = k := by ring
  rw [h1, h2]
  try rfl

lemma shiftV_vecMul_Hx {p : ℕ} (E Q : Finset (ZMod n)) (t : ZMod n) (u : ZMod n → ZMod p) :
    shiftV t (u ᵥ* Hx p E Q) = shiftV t u ᵥ* Hx p E Q := by
  simp only [Hx, ← Matrix.vecMul_vecMul, shiftV_vecMul]

lemma shift_stabilizer {p : ℕ} (E Q : Finset (ZMod n)) (t : ZMod n) (v : Pauli n p)
    (hv : shift t v ∈ stabilizer p E Q) : v ∈ stabilizer p E Q := by
  obtain ⟨u, hu⟩ := hv
  refine ⟨shiftV (-t) u, ?_⟩
  have key : ∀ a : ZMod n → ZMod p, shiftV (-t) (shiftV t a) = a := by
    intro a; funext i; simp [shiftV]
  have h1 : v.1 = shiftV (-t) (shift t v).1 := (key v.1).symm
  have h2 : v.2 = shiftV (-t) (shift t v).2 := (key v.2).symm
  rw [hu] at h1 h2
  simp only at h1 h2
  rw [Hz, shiftV_vecMul] at h1
  rw [shiftV_vecMul_Hx] at h2
  exact Prod.ext h1 h2

lemma weight_shift {p : ℕ} (t : ZMod n) (v : Pauli n p) : weight (shift t v) = weight v := by
  unfold weight shift shiftV
  refine Finset.card_nbij' (fun i => i - t) (fun i => i + t) ?_ ?_ ?_ ?_
  · intro i hi; simpa using hi
  · intro i hi; simpa using hi
  · intro i _; simp
  · intro i _; simp

lemma shift_logical {p : ℕ} (E Q : Finset (ZMod n)) (t : ZMod n) (v : Pauli n p)
    (hv : IsLogical p E Q v) : IsLogical p E Q (shift t v) :=
  ⟨shift_centralizer E Q t v hv.1, fun h => hv.2 (shift_stabilizer E Q t v h)⟩

/-- Reduction to supports through qudit 0: if every logical operator whose support contains qudit 0
    has weight at least w, then every logical operator has weight at least w. -/
theorem rooted_suffices {p : ℕ} (E Q : Finset (ZMod n)) (w : ℕ)
    (hroot : ∀ v : Pauli n p, IsLogical p E Q v → (v.1 0 ≠ 0 ∨ v.2 0 ≠ 0) → w ≤ weight v) :
    ∀ v : Pauli n p, IsLogical p E Q v → w ≤ weight v := by
  intro v hv
  -- a logical operator is nonzero (0 is in the stabilizer), so it has some qudit i in its support
  have hne : ∃ i, v.1 i ≠ 0 ∨ v.2 i ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hv.2
    refine ⟨0, ?_⟩
    have : v = (0, 0) := Prod.ext (funext fun i => (hcon i).1) (funext fun i => (hcon i).2)
    rw [this]; simp
  obtain ⟨i, hi⟩ := hne
  have h := hroot (shift (-i) v) (shift_logical E Q (-i) v hv) (by simpa [shift, shiftV] using hi)
  rwa [weight_shift] at h

end SingerLine

namespace SingerLine.Inst
def E7 : Finset (ZMod 57) := {4, 19, 24, 25, 28, 36, 38, 54}
def Q7 : Finset (ZMod 57) := {2, 12, 14, 18, 19, 27, 38, 41}
instance fact7 : Fact (Nat.Prime 7) := ⟨by norm_num⟩
theorem hE7 : E7.card = 7 + 1 := by decide +kernel
theorem hQ7 : Q7.card = 7 + 1 := by decide +kernel
theorem hdiff7 : ∀ d : ZMod 57, d ≠ 0 → (E7.filter (fun e => e + d ∈ E7)).card = 1 := by decide +kernel
theorem hN7 : ∀ m, m ∉ E7 → 0 < N E7 Q7 m → ¬ 7 ∣ N E7 Q7 m := by decide +kernel

/-- T2 in Lean, conditional on the finite search: if no logical operator of Q(7,2) whose support
    contains qudit 0 has weight at most 7, then d_min(Q(7,2)) = 8. The hypothesis is the part that is
    checked by programs only (grade P2). -/
theorem dmin_Q72_eq_8_of_rooted
    (hroot : ∀ v : Pauli 57 7, IsLogical 7 E7 Q7 v → (v.1 0 ≠ 0 ∨ v.2 0 ≠ 0) → 8 ≤ weight v) :
    dmin 7 E7 Q7 = 8 := by
  have hall := rooted_suffices E7 Q7 8 hroot
  have hlog := line_logical E7 Q7 hE7 hQ7 hdiff7 hN7
  apply le_antisymm
  · exact Nat.sInf_le ⟨lineOp 7 E7, hlog⟩
  · unfold dmin
    apply le_csInf
    · exact ⟨weight (lineOp 7 E7), lineOp 7 E7, hlog.1, rfl⟩
    · rintro w ⟨v, hv, rfl⟩
      exact hall v hv
end SingerLine.Inst

#print axioms SingerLine.rooted_suffices
#print axioms SingerLine.Inst.dmin_Q72_eq_8_of_rooted
