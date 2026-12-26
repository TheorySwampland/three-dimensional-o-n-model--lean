module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Output.Average
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Output.Close
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Constant.Leaf

/-! The covariance of one or two smoothed labels is a onefold or twofold
average of the ordinary covariance. All formulas allow overlapping windows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Output

open Finset MeasureTheory Filter
open Threshold (BoundaryState)
open Ratio (relative Steady Smooth)
open Far.Constant (leaf leaf_nonneg leaf_source leaf_le)
open Ratio.Trace (slide slide_apply)
open Ratio.Far (seed seed_support)
open Duration (two unit Window)
open scoped Classical ENNReal Topology


variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {i j : Fin N} {n k w : ℕ}

/-- Ordinary covariance with the second endpoint smoothed. -/
def one (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (n w : ℕ)
    (x : Site) : ℝ := 2 ^ n * two i j ν (unit 0) (leaf n w x)

/-- Ordinary covariance with both endpoints smoothed. -/
def both (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (n w : ℕ)
    (x : Site) : ℝ := 2 ^ n * two i j ν (leaf n w 0) (leaf n w x)

theorem sum_leaf (n w : ℕ) (x : Site) (f : Site → ℝ) :
    ∑ y ∈ (leaf n w x).support, leaf n w x y * f y =
      avg (2 ^ n / w) (fun y => f (x + y)) := by
  change (leaf n w x).sum (fun y a => a * f y) = _
  rw [leaf, slide, Finsupp.sum_mapDomain_index (by simp) (fun _ _ _ => add_mul _ _ _),
    Finsupp.sum_of_support_subset _ (seed_support _) _ (by simp)]
  exact sum_congr rfl fun y _ => by rw [add_comm y x]

theorem one_eq (h : BoundaryState β ν) (i j : Fin N) (n w : ℕ) (x : Site) :
    one i j ν n w x = avg (2 ^ n / w) (fun v => single i j ν n (x + v)) := by
  simp only [one, Combine.two_origin h.stationary (subset_rfl : (leaf n w x).support ⊆ _)]
  rw [sum_leaf]
  simp only [single, avg_mul]

theorem both_eq (h : BoundaryState β ν) (i j : Fin N) (n w : ℕ) (x : Site) :
    both i j ν n w x =
      avg (2 ^ n / w) (fun u => avg (2 ^ n / w) (fun v => single i j ν n (x + v - u))) := by
  rw [both, Ratio.two_sum h.stationary]
  have he (u : Site) : ∑ v ∈ (leaf n w x).support, leaf n w 0 u * leaf n w x v *
      charge i j 1 ν (v - u) = leaf n w 0 u * avg (2 ^ n / w)
        (fun v => charge i j 1 ν (x + v - u)) := by
    rw [← sum_leaf n w x (fun v => charge i j 1 ν (v - u)), mul_sum]
    exact sum_congr rfl fun _ _ => mul_assoc _ _ _
  simp only [he]
  rw [sum_leaf]
  simp only [zero_add, single, avg_mul]

theorem both_sum (hN : 2 ≤ N.val) (h : BoundaryState β ν) (hij : i ≠ j)
    (hq : Combine.Quadratic ν) :
    ∃ C : ℝ, 0 < C ∧ ∀ k n w : ℕ, k ≤ n → 2 ^ k ≤ w →
      ∑ x ∈ box (2 ^ (n - k)), both i j ν n w x ^ 2 ≤ C * (((2 : ℝ) ^ n) ^ 3 / 2 ^ k) := by
  obtain ⟨C, hC, h1⟩ := single_sum hN h hij hq
  refine ⟨C, hC, fun k n w hn hw => ?_⟩
  have hr : 2 ^ n / w ≤ 2 ^ (n - k) := (Nat.div_le_div_left hw (Nat.two_pow_pos k)).trans_eq
    (Nat.pow_div hn two_pos)
  simp only [both_eq h]
  refine (sum_smoothed hr _).trans ((h1 _ _ Nat.one_le_two_pow).trans_eq ?_)
  rw [Nat.cast_pow, Nat.cast_ofNat, radius_split hn]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Output
end
