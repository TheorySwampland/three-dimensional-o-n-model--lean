module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Pairing
import Mathlib.Algebra.BigOperators.Intervals

/-! Keep the initial degree, the number of insertions and the
explicit degree of the moving coefficients as separate indices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start

open Finset

theorem ordered_sum (n : ℕ) (F : ℕ → ℕ → ℕ → ℝ) :
    (∑ a ∈ range (n+1), ∑ l ∈ range (a+1), ∑ k ∈ range (a-l+1), F a l k) =
      ∑ l ∈ range (n+1), ∑ k ∈ range (n-l+1), ∑ i ∈ range (n-l-k+1), F (l+k+i) l k := by
  let Z := fun l j => ∑ k ∈ range (j+1), F (l+j) l k
  refine Eq.trans ?_ ((sum_range_diag_flip (n+1) Z).trans ?_)
  · refine sum_congr rfl fun a _ => sum_congr rfl fun l hl => ?_
    unfold Z
    rw [Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hl))]
  refine sum_congr rfl fun l hl => ?_
  rw [show n+1-l = n-l+1 by have := mem_range.mp hl; omega]
  let W := fun k i => F (l+k+i) l k
  refine Eq.trans ?_ ((sum_range_diag_flip (n-l+1) W).trans ?_)
  · refine sum_congr rfl fun a _ => sum_congr rfl fun k hk => ?_
    unfold W
    rw [Nat.add_assoc,Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hk))]
  refine sum_congr rfl fun k hk => ?_
  rw [show n-l+1-k = n-l-k+1 by have := mem_range.mp hk; omega]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
