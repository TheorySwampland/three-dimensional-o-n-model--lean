module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Surface.Place
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Stitch.Protection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Interpret.Stamp
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Actual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Book.Common

/-! A common long-step contraction leaves the complete printed scalar unchanged. Weakening protection changes neither the cut code nor the state. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Chart

open Finset Network Network.Flow
open Spherical
open Spherical.Mixed (Graph)
open Spherical.Projection.Registration (Model)
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open Acceleration.Support (Fiber Carrier)
open scoped Classical

variable {κ : Type} {F G : Frame κ} {M : Model F}
    {z : Spherical.Atlas.Space} {hz : ‖z‖ = 1}
    {A B D u r : ℝ} {n : ℕ} {X V W : Finset Site} {ρ : Spacing}

open Activation.Record.Arc
open Real (exp)

variable {I Z : Type} {a θ : Wide} {c : ℝ}

open Network.Flow.Mark (Book moment)
open Calibration.High.Interpret (Stamp)
open Acceleration.Start
open Filter
open scoped Topology

variable {j : ℕ} {η : Wide} {γ : ℝ} {o : G.Tables} {x : Table.Map G.Tone}
    {hr : Slot.Room G u η γ} [Fintype κ]

namespace Room

omit [Fintype κ] in
theorem protect (h : Room M G u r X n ρ) (hf : Fit F) : F.protect ≤ G.protect := by
  have hp := le_mul_of_one_le_right hf.pos.le F.period_gt.le
  linarith only [M.spacing,h.guard,hf.pos,hp]

theorem read {J : Type} [CommRing J] [Algebra ℝ J] {e : J}
    (h : Room M G u r X n (Slot.scale F j)) (hf : Fit F)
    (b : Book κ) (L : Mark.Space J →ₗ[J] J) (D : Module.End J (κ → J))
    (hd : Mark.Dilates (Mark.moment L) G.ratio e)
    (z : Atlas.Space) (hz : ‖z‖ = 1) (w : Label.State I Z G u r X) :
    (h.place z hz w).2.val.value z b L D F = L (b.state L D G w.2.val) := by
  have hr' : F.ratio = G.ratio := Subtype.ext h.ratio.symm
  have hd' : Mark.Dilates (Mark.moment L) F.ratio e := hr'.symm ▸ hd
  have hl := Stitch.legal (h.protect hf) h.ratio.symm hf (O := w.2.val) w.2.property.1
  change (Graph.single z hz (Slot.shrinkBy (Slot.scale F j) w.2.val)).value z b L D F = _
  rw [Graph.on_chart,Stitch.state (h.protect hf) h.ratio.symm hf b L D w.2.property.1]
  refine (b.common D hf hd' hl (w := Slot.shrinkBy (Slot.scale F j) w.2.val)
    ((legal_scale _ _).mpr hl) j ?_).symm
  rw [← Mark.Book.scale_lens]

theorem stamp (h : Room M G u r X n (Slot.scale F j)) (hf : Fit F)
    (p : Stamp hr c o x) (z : Atlas.Space) (hz : ‖z‖ = 1) (w : Label.State I Z G u r X) :
    (h.place z hz w).2.val.value z p.b p.L p.D F = p.V w.2.val :=
  (h.read hf p.b p.L p.D p.dilation z hz w).trans
    (p.b.state_eq p.L p.D p.printed w.2.property.1 w.2.property.2.1).symm

end Room

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Chart
end
