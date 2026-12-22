module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Budget.Segment
public import Mathlib.Basic.ENNReal.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity

/-! Looking back through the selected intervals in growth/stop.md.
Only the lengths of selected intervals enter the change of mass. The
distance between the outer radii can be arbitrarily larger. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.History

open Budget
open scoped ENNReal

/-- The base-two logarithm of the product of the selected ratios from
level j to level j + m, with no charge for gaps. -/
def span (L : List Segment) (j m : ℕ) : ℕ :=
  (((L.drop j).take m).map fun s => s.v - s.u).sum

variable {x : ℕ → ℝ} {η a : ℝ} {k₀ k J N i j m : ℕ} {L : List Segment}
  {M : ℕ → ℝ≥0∞}

@[simp] theorem span_zero (L : List Segment) (j : ℕ) : span L j 0 = 0 := by
  simp [span]

theorem span_succ (h : j + m < L.length) :
    span L j (m + 1) = span L j m + (L[j + m].v - L[j + m].u) := by
  have hm : m < (L.drop j).length := by rw [List.length_drop]; omega
  simp only [span, List.take_succ_eq_append_getElem hm, List.map_append, List.getElem_drop,
    List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, add_zero]

/-- For fixed m there are only finitely many exponents, uniformly in
the heights of the intervening gaps. -/
theorem span_bounds (hL : Admissible x η k₀ k J N L) (h : j + m ≤ L.length) :
    m * min k₀ k ≤ span L j m ∧ span L j m ≤ m * max k₀ k := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hi : j + m < L.length := h
    obtain ⟨hl, hu⟩ := ih hi.le
    have hv := hL.valid L[j + m] (List.getElem_mem hi)
    rw [span_succ hi, Nat.succ_mul, Nat.succ_mul]
    unfold Segment.Valid at hv
    split at hv <;> omega

/-- The ancestor has room for the multiplier 2^span even with unbounded
gaps. No upper bound on the actual ratio is used. -/
theorem span_add_le (hL : Admissible x η k₀ k J N L) (h : j + m < L.length) :
    span L j m + L[j + m].v ≤ L[j].v := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hi : j + m < L.length := Nat.lt_of_succ_lt h
    have ho := (List.pairwise_iff_getElem.mp hL.ordered (j + m) (j + (m + 1)) hi h
      (Nat.lt_succ_self _)).1
    have hv := hL.valid L[j + m] (List.getElem_mem hi)
    rw [span_succ hi]
    specialize ih hi
    unfold Segment.Valid at hv
    split at hv <;> omega

/-- A single reciprocal reserve comparison, including zero mass. -/
theorem undo_reserve {d : ℝ} {P Q : ℝ≥0∞}
    (h : ENNReal.ofReal ((2 : ℝ) ^ (-d)) * P ≤ Q) :
    P ≤ ENNReal.ofReal ((2 : ℝ) ^ d) * Q := by
  refine le_trans ?_ (mul_le_mul_right h _)
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add (by norm_num),
    add_neg_cancel, Real.rpow_zero, ENNReal.ofReal_one, one_mul]

/-- The original and comparison experiments may both have tiny response.
This estimate never divides by the response of an individual history. -/
theorem ancestor_mass (hL : Admissible x η k₀ k J N L)
    (hM : ∀ (t : ℕ) (ht : t < L.length),
      ENNReal.ofReal ((2 : ℝ) ^ (-a * ((L[t].v : ℝ) - L[t].u))) * M t ≤ M (t + 1))
    (h : j + m ≤ L.length) :
    M j ≤ ENNReal.ofReal ((2 : ℝ) ^ (a * span L j m)) * M (j + m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hi : j + m < L.length := h
    have hv := hL.valid L[j + m] (List.getElem_mem hi)
    have huv : L[j + m].u ≤ L[j + m].v := by
      unfold Segment.Valid at hv
      split at hv <;> omega
    have hs := hM (j + m) hi
    rw [neg_mul] at hs
    refine (ih hi.le).trans ((mul_le_mul_right (undo_reserve hs) _).trans_eq ?_)
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add (by norm_num),
      span_succ hi, Nat.cast_add, Nat.cast_sub huv, mul_add, Nat.add_assoc]

/-- All three estimates for the same m selected intervals in growth/stop.md.
The range of admissible exponents is fixed before the lattice limit. -/
theorem lookback (hL : Admissible x η k₀ k J N L)
    (hM : ∀ (t : ℕ) (ht : t < L.length),
      ENNReal.ofReal ((2 : ℝ) ^ (-a * ((L[t].v : ℝ) - L[t].u))) * M t ≤ M (t + 1))
    (hi : i < L.length) (hm : m ≤ i) :
    ∃ d ∈ Finset.Icc (m * min k₀ k) (m * max k₀ k),
      2 ^ d * 2 ^ L[i].v ≤ (2 : ℕ) ^ L[i - m].v ∧
      M (i - m) ≤ ENNReal.ofReal ((2 : ℝ) ^ (a * d)) * M i := by
  have he := Nat.sub_add_cancel hm
  have hj : i - m + m < L.length := he.symm ▸ hi
  refine ⟨span L (i - m) m, Finset.mem_Icc.mpr (span_bounds hL hj.le), ?_, ?_⟩
  · rw [← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    simpa only [he] using span_add_le hL hj
  · simpa only [he] using ancestor_mass hL hM hj.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.History
end
