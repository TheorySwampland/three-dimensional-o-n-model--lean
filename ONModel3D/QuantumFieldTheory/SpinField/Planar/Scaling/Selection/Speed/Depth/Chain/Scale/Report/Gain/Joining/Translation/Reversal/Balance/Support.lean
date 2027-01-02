module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Balance.Kernel

/-! The new address has exactly the old visit register. Every permitted bare application therefore retains the certified support. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Bare

open Finset Network Network.Flow MeasureTheory
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (Fiber)
open Calibration.Parent.Seed
open scoped Classical
variable {κ : Type} {F : Frame κ} {u r B : ℝ} {X Y : Finset Site} {η θ : Wide}
    (D : Bare F u r X η θ B)

open Acceleration.Start (tag chart)

theorem balanced_located (hd : D.Located) : D.balanced.Located := by
  intro a j w f hf
  rw [balanced,spread_eval]
  refine mul_eq_zero_of_right _ (sum_eq_zero fun k hk => hd a j w _ ?_)
  intro p hp
  have ht : (redirect X k p).2 ∈ valid (track (tag w) (redirect X k p)).1 := by
    rw [redirected hk]
    exact hp
  rw [directed,N.pre_apply,hf _ ht]

theorem balanced_unmarked : D.balanced.unmarked = D.unmarked := by
  have he : D.balanced.unmarked.run = D.unmarked.run := by
    funext a i x
    simp only [unmarked,balanced_visit]
  generalize D.balanced.unmarked = E at he ⊢
  generalize D.unmarked = G at he ⊢
  cases E
  cases G
  congr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Bare
end
