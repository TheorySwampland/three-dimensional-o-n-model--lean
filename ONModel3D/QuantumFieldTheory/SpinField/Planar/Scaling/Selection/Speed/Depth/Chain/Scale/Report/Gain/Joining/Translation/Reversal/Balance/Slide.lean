module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Aligned.Visit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Return

/-! Pull the complete visit to the centered record and carry its two outputs back. No width restriction is needed for this identity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Bare

open Finset Network Network.Flow MeasureTheory
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (Fiber)

open scoped Classical
variable {κ : Type} {F : Frame κ} {u r B : ℝ} {X Y : Finset Site} {η θ : Wide}
    (D : Bare F u r X η θ B)
open Acceleration
open Acceleration.Start (carry carry_tag carry_chart Insertion Token)
variable {z : Site} (e : Register.shift z X = Y)

theorem relabel_back (w : Mark F u r Y) : relabel e (relabel (back e) w) = w := by
  refine Prod.ext ?_ (back_slide e w.2)
  change Register.shift z (Register.shift (-z) w.1) = w.1
  simpa only [neg_neg] using Register.shift_cancel (-z) w.1

theorem relocate_visit (a : Wide) (i : ℕ) (w : Mark F u r Y) :
    (D.relocate e).visit a i w = transmit e (D.visit a i (relabel (back e) w)) := by
  have h : Covariant e D (D.relocate e) := relocate_run D e
  rw [← h.visit_slide, relabel_back]

theorem relocate_token (a : Wide) (i : ℕ) (w : Token F u r Y) :
    (D.relocate e).visit a i (mark w) =
      transmit e (D.visit a i (mark (carry (back e) w))) := by
  rw [relocate_visit]
  simp only [mark,carry_tag,carry_chart,relabel]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Bare
end
