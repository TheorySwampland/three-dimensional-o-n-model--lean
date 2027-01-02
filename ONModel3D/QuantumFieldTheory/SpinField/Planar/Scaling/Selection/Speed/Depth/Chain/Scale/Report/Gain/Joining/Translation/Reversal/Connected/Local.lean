module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Connected.Deposit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Connected.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Initial.Graph

/-! Erase the observed label after the true reverse evolution and reprice the result on the exact active chart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace

open Finset Network Network.Flow MeasureTheory
open scoped Classical
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (Fiber Space)
open Precision.Seed (Bare Mark)
open Activation.Record (marked marked_closed)
variable {κ I Z : Type} {F : Frame κ} {u r B C K : ℝ} {X Y V : Finset Site}
    {η θ a b : Wide}
set_option maxHeartbeats 500000
open Activation.Record (atoms spread localAtoms wordSlope nest_word transfer_atoms row reverse)
open Translation (Tilt)
open Shield.Zoom (Columns)
open Acceleration.Start (includeCell select)
open Translation.Reversal.Direct.Stack (erased)
variable {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [Fintype Z]
    (T : Tilt A) (b₀ : Columns A F u r θ) (z : Z) {U : Finset Site}
    (P : Kernels Empty Z F u r T.zone η θ B C K)
    (Q : Kernels Empty Z F u r X η θ B C K)
    {B₁ : ℝ} (D : Bare F u r X η θ B₁)
    (hx : X ⊆ T.zone)
    (s : Activation.Record.Scope (record P) (shrink Q (Subset.rfl : X ⊆ X)) tracked tracked
      (nest hx) X)
    (hu : U ⊆ T.zone) {v : ℝ} (hv : u ≤ v)
    (ha : η.val < b.val) (hb : b.val < θ.val)

include s hu in
theorem local_row (t : ℝ) (n : ℕ) :
    erased η ha.le hv
      (N.reindex forget measurable_forget (row T b₀ z P ha hb U t X n)) =
    includeCell F r le_rfl hx (includeCell F r hv Subset.rfl
      (graphs ((shrink Q (Subset.rfl : X ⊆ X)).activation
        (localAtoms b₀ Empty z X (wordSlope T t) U) tracked measurable_tracked X n))) := by
  rw [row,erased_price]
  have he := transfer_atoms T b₀ Empty z (measurable_nest hx) hx
    (fun _ hy w => nest_word Empty z hx hy w) P hu t
  rw [s.project he (closed P) (shrink_closed Q Subset.rfl) measurable_tracked measurable_tracked,
    graphs_nest]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace
end
