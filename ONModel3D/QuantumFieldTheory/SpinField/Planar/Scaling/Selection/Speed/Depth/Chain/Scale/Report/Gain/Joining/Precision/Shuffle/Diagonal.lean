module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Collect

/-! Order-preserving reindexing of two component degrees and an explicit insertion coefficient. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Shuffle

open Finset
open Acceleration.Start (Operation)
variable {G : Type} [AddCommMonoid G]

def splitAt (n : ℕ) (F : ℕ → ℕ → G) :=
  ∑ i ∈ range (n+1), F i (n-i)

theorem congr {n : ℕ} {F H : ℕ → ℕ → G}
    (he : ∀ i j, i+j = n → F i j = H i j) : splitAt n F = splitAt n H :=
  sum_congr rfl fun i hi => he i _ (Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hi)))

theorem flip (n : ℕ) (F : ℕ → ℕ → G) :
    splitAt n (fun i j => F j i) = splitAt n F := by
  unfold splitAt
  rw [← sum_range_reflect (fun i => F (n-i) i)]
  refine sum_congr rfl fun i hi => ?_
  have := mem_range.mp hi
  rw [show n+1-1-i = n-i by omega,show n-(n-i) = i by omega]

theorem group (n : ℕ) (F : ℕ → ℕ → ℕ → G) :
    splitAt n (fun p j => splitAt p (fun i k => F i k j)) =
      splitAt n (fun i q => splitAt q (F i)) := by
  let h := fun i k => F i k (n-i-k)
  refine Eq.trans ?_ ((sum_range_diag_flip (n+1) h).trans ?_)
  · refine sum_congr rfl fun p _ => sum_congr rfl fun i hi => ?_
    have := mem_range.mp hi
    unfold h
    rw [show n-i-(p-i) = n-p by omega]
  refine sum_congr rfl fun i hi => ?_
  have := mem_range.mp hi
  rw [show n+1-i = n-i+1 by omega]
  rfl

theorem cross (n : ℕ) (F : ℕ → ℕ → ℕ → G) :
    splitAt n (fun i q => splitAt q (fun j k => F i j k)) =
      splitAt n (fun j q => splitAt q (fun i k => F i j k)) := by
  rw [← group n F,← group n (fun j i k => F i j k)]
  exact congr fun p k _ => (flip p (fun j i => F i j k))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Shuffle
end
