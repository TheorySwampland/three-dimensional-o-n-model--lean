module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Measured.Restrict.Wall
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Contact.Packet
import Mathlib.Tactic.Abel

/-! Every new wall subtracts a linear combination of single inner templates. In particular, the number of extra letters needed for testing never grows with the number of marked spheres. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Measured.Restrict

open Network Network.Flow Finset WordJet
open Flow.Mark (Space Book token)
open Flow.Mark.Book (sphere)
open Reconcile.Dynamic (state dual erase packet pairing)
open Reconcile
open Graph.Measure (Agrees Supported)
open scoped Classical Matrix

variable {κ : Type} {F : Frame κ} {b : Book κ}
    {L L' : Space Direction →ₗ[Direction] Direction} {P : ℕ}
    {O : Multiset Flow.Mark.Leg → Prop} {X Y : Space Direction}


variable [Fintype κ] [DecidableEq κ] (he : F.ends = b.ends)
    (h : Agrees L L' O (2*Endpoint.length F))
    (hx : Same (Endpoint.length F) L L' X)

include he h hx

theorem step (g : Sphere) :
    erase b L' (dual b L') g X = erase b L (dual b L) g X ∧
      Same (Endpoint.length F) L L' (erase b L (dual b L) g X) := by
  constructor
  · simp only [Reconcile.Dynamic.erase,inverse he h,hx.probe he]
  rw [Reconcile.Dynamic.erase]
  exact hx.sub (Same.sum fun i _ => (inner he h g i).smul _)

theorem pass (g : Sphere) (n : ℕ) :
    Touch.through F b L' (dual b L') g n X = Touch.through F b L (dual b L) g n X ∧
      Same (Endpoint.length F) L L' (Touch.through F b L (dual b L) g n X) := by
  simp only [Touch.through_apply]
  induction n with
  | zero => exact ⟨rfl,hx⟩
  | succ n ih =>
    rw [packet,ih.1,packet]
    exact step he h ih.2 _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Measured.Restrict
end
