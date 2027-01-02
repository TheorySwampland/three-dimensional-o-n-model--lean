module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Arm.Current
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Contact.Limb
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Contact.Clear

/-! Evaluate the exterior at a measured current. The two readings
are the old graph joined to a physical limb and the product of the
two graphs. Each graph keeps its own positions and breadth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Limb

open Finset Network Network.Flow PowerSeries
open Network.Flow.Mark (Space Book)
open WordJet (Direction)
open Reconcile
open scoped Classical

variable {κ : Type} [Fintype κ] [DecidableEq κ] (b : Book κ) (F : Frame κ)
    (L : Space Direction →ₗ[Direction] Direction)

def observation (w : Flow.Family) := L (Dynamic.state b L (Dynamic.dual b L) F w)

def grow (Z : Flow.Family → Direction) (G : Sphere → Matrix κ κ Direction)
    (O : Flow.Family) (g : Sphere) (l : ℕ) (c : κ) :=
  C (F.ratio.val^(3*(l+1))) *
    ∑ a, (∑ w, C (F.ends.right a w) *
      (Z (join O (Flow.arm F.ratio F.ends.unit (F.ends.inner w) g l)) -
        Z O * Z (Flow.arm F.ratio F.ends.unit (F.ends.inner w) g l))) *
      G (F.sink (l+1) g) a c

variable {F} {O : Flow.Family} {g : Sphere} {N : Tuning κ}

theorem grow_eq (hf : Fit F) (hc : Room.ClearAt F O g) (hp : Flow.Slot.Placement F (1/3))
    (ha : Room.Ample F N F.bound) (l : ℕ) (c : κ) :
    Touch.reader b L (Dynamic.dual b L) hf hc (current b F L g l c) =
      grow F (observation b F L) (Dynamic.dual b L) O g l c := by
  rw [read_current,Touch.reader_one,grow]
  refine congrArg (C (F.ratio.val^(3*(l+1))) * ·) (sum_congr rfl fun a _ => ?_)
  refine congrArg (· * Dynamic.dual b L (F.sink (l+1) g) a c) (sum_congr rfl fun w _ => ?_)
  rw [observation,Touch.arm b L (Dynamic.dual b L) hf hc hp w l ha,observation,observation,
    Touch.bare b L (Dynamic.dual b L) hf hp hc.power]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Limb
end
