module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Placed.Lower
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Initial.Graph
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Seed.InitialActivation

/-! Changing the top width of the same repaired column commutes with its actual location and initial label. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record

open Finset Network Network.Flow MeasureTheory
open scoped Classical
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Start (drop)
open Route.Trace (State Kernels record tracked measurable_tracked)
open Shield.Zoom (Columns)
open Translation (Tilt)
variable {κ : Type} {F : Frame κ} {η θ χ b : Wide} {B C K : ℝ}
    {A I Z : Type} [Fintype A] [MeasurableSpace A] [Nonempty A]
    [Fintype I] [DecidableEq I] [Fintype Z]
    {u r : ℝ} {X Y : Finset Site}
    (b₀ : Columns A F u r χ) (b₁ : Columns A F u r θ)
    (z : Z) (hw : θ.val ≤ χ.val)
    (hl : ∀ w, b₁.column w = drop F (r/2) r {0} hw (b₀.column w))
set_option maxHeartbeats 800000

variable (P : Kernels I Z F u r X η χ B C K)
    (ha : η.val < b.val) (hb : b.val < χ.val)

include hl
omit [MeasurableSpace A] [Fintype A] [Nonempty A] in
theorem source_price (Y : Finset Site) (p : ↥Y → A) :
    ((record P).tighten ha hb).lower hw (b₀.source I z X Y p) = b₁.source I z X Y p := by
  by_cases h : Y ⊆ X
  · apply N.ext
    intro f
    rw [lower,N.eval_push,b₀.evaluate I z h,b₁.evaluate I z h,
      ← Shield.Spectator.Placed.lower b₀ b₁ hw hl,drop,N.eval_push]
    refine congrArg _ (Table.ext fun w => ?_)
    rw [N.pre_apply,N.pull_apply,N.pull_apply,N.pre_apply]
    rfl
  rw [Columns.source,Columns.source,dite_eq_right h,dite_eq_right h,map_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record
end
