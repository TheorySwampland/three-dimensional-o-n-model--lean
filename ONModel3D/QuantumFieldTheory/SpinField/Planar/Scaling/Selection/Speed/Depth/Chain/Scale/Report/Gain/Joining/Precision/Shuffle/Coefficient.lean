module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Shuffle.Terminal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Shuffle.Seed

/-! The final labelled activity coefficient is independent of the larger schedule used for a mixed product. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Bare

open MeasureTheory Network Network.Flow
open Letter.Period.Magnetic (N)
open Acceleration.Start (damp damp_bound measurable_damp width width_step width_lower
  width_upper width_zero drop Source Channel)
open Acceleration.Support (Fiber Space)
open scoped Classical
variable {κ : Type} {F : Frame κ} {u r B : ℝ} {X : Finset Site}
    {η θ a b : Wide} {l k m n : ℕ}
    (D : Bare F u r X η θ B)
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (S : Source F u r θ V)
    (I : Inputs V (N (Mark F u r X))) (v : V)

open Precision.Shuffle (coefficient terminal program)

theorem Natural.coefficient (h : D.Natural) (hm : m ≤ n) (t : ℝ) :
    coefficient t (terminal (D.recipe S) n) (program (D.operation n) I v) m =
      Seed.coeff (D.recipe S) I (t,v) m := by
  rw [← Shuffle.seed]
  refine Shuffle.congr fun l j h₀ => congrArg (t^j • ·) ?_
  refine Shuffle.congr fun k a h₁ => congrArg (Shuffle.sign k • ·) ?_
  exact Natural.read D S I v h hm (by omega : k ≤ m) l a

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Bare
end
