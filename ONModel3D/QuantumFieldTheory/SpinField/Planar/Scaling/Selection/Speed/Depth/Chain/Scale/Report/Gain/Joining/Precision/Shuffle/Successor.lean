module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Shuffle.Diagonal
import Mathlib.Tactic.Abel

/-! Separate the two boundary terms of a component convolution before combining the interior. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Shuffle

open Finset
open Acceleration.Start (Operation)
variable {G : Type} [AddCommMonoid G]

theorem successor (n : ℕ) (F A B : ℕ → ℕ → G)
    (left : F (n+1) 0 = A n 0)
    (right : F 0 (n+1) = B 0 n)
    (mid : ∀ i j, i+j+1 = n → F (i+1) (j+1) = A i (j+1) + B (i+1) j) :
    splitAt (n+1) F = splitAt n (fun i j => A i j + B i j) := by
  unfold splitAt
  rw [sum_add_distrib,sum_range_succ _ (n+1)]
  rw [sum_range_succ' (fun i => F i (n+1-i)) n,
      sum_range_succ (fun i => A i (n-i)) n,
      sum_range_succ' (fun i => B i (n-i)) n]
  rw [Nat.sub_self,Nat.sub_self,Nat.sub_zero,Nat.sub_zero,left,right]
  have he : (∑ i ∈ range n, F (i+1) (n+1-(i+1))) =
      ∑ i ∈ range n, (A i (n-i) + B (i+1) (n-(i+1))) := by
    refine sum_congr rfl fun i hi => ?_
    have := mem_range.mp hi
    rw [show n+1-(i+1) = n-i by omega,show n-i = n-(i+1)+1 by omega]
    exact mid _ _ (by omega)
  rw [he,sum_add_distrib]
  abel

theorem derivative [Module ℝ G] (m : ℕ) (F : ℕ → ℕ → G) :
    ((m+1:ℕ):ℝ) • splitAt (m+1) F = splitAt m (fun i j =>
      ((i+1:ℕ):ℝ) • F (i+1) j + ((j+1:ℕ):ℝ) • F i (j+1)) := by
  unfold splitAt
  rw [smul_sum]
  refine successor m (fun i j => ((m+1:ℕ):ℝ) • F i j)
    (fun i j => ((i+1:ℕ):ℝ) • F (i+1) j)
    (fun i j => ((j+1:ℕ):ℝ) • F i (j+1)) rfl rfl ?_
  intro i j he
  rw [← add_smul,← Nat.cast_add,show i+1+(j+1) = m+1 by omega]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Shuffle
end
