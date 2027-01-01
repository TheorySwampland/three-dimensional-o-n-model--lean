module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Visit.Layout
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Trial.Private

/-! The affine chart in each active child coincides with the
field view used by the physical single-step channel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Visit

open Network Network.Flow Finset
open Critical (Spacing)
open QFTInfra.Foundation (Point)
open Letter.Period.Magnetic.Placement (Layout)
open Letter.Period.Magnetic.Initial (Separate Tested)
open Letter.Period.Magnetic.Recovery.Seed (frameAt slot_nodes act_compose)
open Network.Flow.Slot (Mass Local)
open scoped Classical

variable {κ : Type} {F : Frame κ} {q u v : ℝ} {n k : ℕ}
    (L : Layout F u v n) (H : Layout F q u k)
open MeasureTheory Critical Reference
open Letter.Period.Magnetic.Initial.Window (View)
open Letter.Period.Magnetic.Report (Step)
open Letter.Period.Magnetic.Recovery
open Letter.Packet.Field (child)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Report (Law)
open Stress.Multiple.Expansion.Window (placeTest_comp)
variable {m : ℕ} {A Θ : Type} [Fintype A] [Fintype Θ] {Δ σ : ℝ}
    (S : Step F u Δ σ m A Θ) {K : Channel (width m) A} {μ : FieldLaw 2}
    (hμ : Stress.ConformalLaw μ Δ)

open Letter.Period.Magnetic.Packing (Grid)
open Letter.Period.Magnetic.Report (center)
open Recovery.Letter.Bump (mesh)

include hμ in
theorem cell {a : Spacing} {z : Point 2} {w : Field 2 → Field 2}
    (hw : View μ Δ a z w) (i : Grid m) :
    View μ Δ (a * Recovery.Letter.Bump.mesh m) (z + a.val • Letter.Period.Magnetic.Report.center i)
      (fun ω => child Δ m (w ω) i.val) := by
  refine ⟨(Letter.Packet.Field.Mixture.preserving hμ m i.val).comp hw.preserves,?_⟩
  intro j f ω
  refine (Letter.Packet.Sensor.placed Δ m i f j _).trans ?_
  rw [hw.places,Recovery.Letter.Restart.tile,placeTest_comp,add_comm z]
  rfl

theorem active_center (j : Full.Child m S.r) :
    (Full.layout S).center j = Letter.Period.Magnetic.Report.center (Chart.Child.active m S.r j) := rfl

theorem active_scale (j : Full.Child m S.r) : (Full.layout S).scale j = Recovery.Letter.Bump.mesh m :=
  Letter.Period.Magnetic.Initial.Step.layout_scale S (Full.row m S.r) j

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Visit
end
