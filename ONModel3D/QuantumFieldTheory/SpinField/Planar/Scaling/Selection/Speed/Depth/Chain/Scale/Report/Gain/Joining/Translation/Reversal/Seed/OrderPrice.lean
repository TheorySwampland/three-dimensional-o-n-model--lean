module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Seed.AtomPrice

/-! The actual graph selected by a given support and a given total degree is independent of a reduction in the upper price. -/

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
    (P : Kernels I Z F u r T.zone η χ B C K)
    (Q : Kernels I Z F u r T.zone η θ B₁ C₁ K₁)
    (ha : η.val < b.val) (hb : b.val < θ.val)
    (he : ∀ a : Wide, b.val ≤ a.val → a.val ≤ θ.val →
      (record Q).run a = (record P).run a)

include hl he in
theorem row_price (U : Finset Site) (t : ℝ) (X : Finset Site) (n : ℕ) :
    row T b₀ z P ha (hb.trans_le hw) U t X n = row T b₁ z Q ha hb U t X n := by
  exact lower_activation ((record P).tighten ha (hb.trans_le hw))
    ((record Q).tighten ha hb) hw rfl he _ _
    (narrower (Route.Trace.closed P) ha (hb.trans_le hw))
    (atom_sum_price b₀ b₁ z hw hl T P ha (hb.trans_le hw) U t) tracked measurable_tracked X n

include hl he in
theorem graph_price (U : Finset Site) (t : ℝ) (X : Finset Site) :
    unmarkedGraph T b₀ z P ha (hb.trans_le hw) U t X =
      unmarkedGraph T b₁ z Q ha hb U t X := by
  simp only [unmarkedGraph,row_price b₀ b₁ z hw hl T P Q ha hb he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record
end
