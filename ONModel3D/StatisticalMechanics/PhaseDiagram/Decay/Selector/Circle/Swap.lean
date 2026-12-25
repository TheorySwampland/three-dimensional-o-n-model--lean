module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Circle.Match
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-! Removal of two points from a sum over perfect matchings, nullcone/diagram.md (7). An
edge `x y` of the smaller matching is exchanged for the edges `i x`, `j y`. Summing
the expansion of the smaller sum over all starting points counts every directed
edge once, so no map between matchings is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Circle

open Finset
open QuantumFieldTheory.SpinField.NonGaussian.Pairing (pairSum pairSum_step pairSum_empty
  pairSum_nonneg erase_pair_ssubset)

variable {ι : Type} [LinearOrder ι] {W : ι → ι → ℝ} {C c : ℝ} {m : ℕ}

/-- The elements of `s` whose weight with `i` is below `c`. -/
def bad (W : ι → ι → ℝ) (c : ℝ) (s : Finset ι) (i : ι) : Finset ι := s.filter fun x => W i x < c

/-- The exchange for a set `s` and two further points. -/
theorem exchange_le (hW : ∀ i j, W i j = W j i) (h0 : ∀ i j, 0 ≤ W i j) (hC : ∀ i j, W i j ≤ C)
    (hc : 0 < c) {s : Finset ι} {i j : ι} (hi : i ∉ s) (hj : j ∉ s) (hij : i ≠ j) :
    ((s.card : ℝ) - (bad W c s i).card - (bad W c s j).card) * pairSum W s ≤
      C / c ^ 2 * pairSum W (insert i (insert j s)) := by
  have hC0 : 0 ≤ C := (h0 i j).trans (hC i j)
  have hP := pairSum_nonneg h0
  let T (x y : ι) := W x y * pairSum W ((s.erase x).erase y)
  have hT (x y) : 0 ≤ T x y := mul_nonneg (h0 _ _) (hP _)
  have hT' (x y) : T x y = T y x := by simp only [T, hW x y, erase_right_comm (a := x)]
  have hrow (x) (hx : x ∈ s) : ∑ y ∈ s.erase x, T x y = pairSum W s :=
    (pairSum_expand hW s hx).symm
  have hterm (x y : ι) : T x y ≤ (if W i x < c then T x y else 0) +
      (if W j y < c then T x y else 0) +
      C / c ^ 2 * (W i x * (W j y * pairSum W ((s.erase x).erase y))) := by
    have hR : 0 ≤ C / c ^ 2 * (W i x * (W j y * pairSum W ((s.erase x).erase y))) :=
      mul_nonneg (by positivity) (mul_nonneg (h0 _ _) (mul_nonneg (h0 _ _) (hP _)))
    split_ifs with h1 h2 h2
    · linarith [hT x y]
    · linarith
    · linarith
    · rw [zero_add, zero_add]
      have h3 : W x y ≤ C / c ^ 2 * (W i x * W j y) := by
        refine (hC x y).trans ?_
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), sq]
        exact mul_le_mul_of_nonneg_left (mul_le_mul (not_lt.mp h1) (not_lt.mp h2) hc.le (h0 _ _)) hC0
      calc T x y ≤ C / c ^ 2 * (W i x * W j y) * pairSum W ((s.erase x).erase y) :=
            mul_le_mul_of_nonneg_right h3 (hP _)
        _ = _ := by ring
  have hsum := sum_le_sum fun x (_ : x ∈ s) => sum_le_sum fun y (_ : y ∈ s.erase x) => hterm x y
  have h1 : ∑ x ∈ s, ∑ y ∈ s.erase x, T x y = s.card * pairSum W s := by
    rw [sum_congr rfl hrow, sum_const, nsmul_eq_mul]
  have h2 : ∑ x ∈ s, ∑ y ∈ s.erase x, (if W i x < c then T x y else 0) =
      (bad W c s i).card * pairSum W s := by
    rw [bad, ← nsmul_eq_mul, ← sum_const, sum_filter]
    refine sum_congr rfl fun x hx => ?_
    split_ifs
    · exact hrow x hx
    · exact sum_const_zero
  have h3 : ∑ x ∈ s, ∑ y ∈ s.erase x, (if W j y < c then T x y else 0) =
      (bad W c s j).card * pairSum W s := by
    rw [sum_comm' (t' := s) (s' := fun y => s.erase y)
      (by intro x y; simp only [mem_erase]; tauto), bad, ← nsmul_eq_mul, ← sum_const, sum_filter]
    refine sum_congr rfl fun y hy => ?_
    split_ifs
    · exact (sum_congr rfl fun x _ => hT' x y).trans (hrow y hy)
    · exact sum_const_zero
  have h4 : ∑ x ∈ s, ∑ y ∈ s.erase x, C / c ^ 2 *
      (W i x * (W j y * pairSum W ((s.erase x).erase y))) ≤
      C / c ^ 2 * pairSum W (insert i (insert j s)) := by
    simp only [← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hi' : i ∉ insert j s := by simp [hij, hi]
    rw [pairSum_expand hW _ (mem_insert_self i _), erase_insert hi', sum_insert hj]
    refine le_add_of_nonneg_of_le (mul_nonneg (h0 _ _) (hP _)) (sum_le_sum fun x hx => ?_)
    have hxj : x ≠ j := fun h => hj (h ▸ hx)
    rw [erase_insert_of_ne hxj.symm, pairSum_expand hW _ (mem_insert_self j _),
      erase_insert fun h => hj (mem_of_mem_erase h)]
  simp only [sum_add_distrib, h1, h2, h3] at hsum
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Circle
end
