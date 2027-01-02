module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Seed.OrderPrice

/-! For the ordinary sector it suffices to identify the bare generator on the common interval. The costs and the unused decision channels can differ. -/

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
variable (T : Tilt A)
    {B₁ C₁ K₁ : ℝ}
    (P : Kernels Empty Z F u r T.zone η χ B C K)
    (Q : Kernels Empty Z F u r T.zone η θ B₁ C₁ K₁)
    (ha : η.val < b.val) (hb : b.val < θ.val)
    (he : ∀ S (a : Wide), b.val ≤ a.val → a.val ≤ θ.val → ∀ j w,
      (Q.ordinary S).run a j w = (P.ordinary S).run a j w)

include hl he in
theorem unmarked_price (U : Finset Site) (t : ℝ) (X : Finset Site) :
    unmarkedGraph T b₀ z P ha (hb.trans_le hw) U t X =
      unmarkedGraph T b₁ z Q ha hb U t X := by
  refine graph_price b₀ b₁ z hw hl T P Q ha hb ?_ U t X
  intro a h₀ h₁
  funext j w
  have hs : w.1.seenᶜ = ∅ := eq_empty_of_forall_notMem fun i => Empty.elim i
  change Route.Trace.run Q a j w = Route.Trace.run P a j w
  simp only [Route.Trace.run,hs,sum_empty,add_zero,Precision.Seed.Bare.visit,
    he _ a h₀ h₁]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record
end
