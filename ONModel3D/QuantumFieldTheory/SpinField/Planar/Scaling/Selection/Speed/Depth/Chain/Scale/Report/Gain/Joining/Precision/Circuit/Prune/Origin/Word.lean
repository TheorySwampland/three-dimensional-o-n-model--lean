module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Display.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Region.Apart
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Surface.Price

/-! Restore the underlying diagram and the single true price of an arbitrary measured slot. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Origin

open Finset Network Network.Flow Acceleration Calibration
open Letter.Period.Magnetic
open Initial.Place (act compose Valid)
open Recovery.Seed (act_compose)
open Support (Fiber)
open Slot (Local)
open Mark.Tree (nodes mem_nodes)
open Critical (Spacing)
open Display (step spacing frame Window)
open Circuit.Action (Port)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Spherical
open Spherical.Mixed (Graph)
open scoped Classical

variable {κ ι : Type} {F G : Frame κ} {u r H δ w : ℝ} {m n : ℕ}
    (g : Cluster.Scheme F u r H δ m n)
    (l : Parent.Length F u r δ)
    (s : Spacing) (pole : Atlas.Space) (hz : ‖pole‖ = 1)
    (a : Route) (z : Atom F u (r*(1/2+δ)) r a)
    {B : Finset Site} {D : ι → Route}

local notation "v₀" => r*(1/2+δ)
set_option maxHeartbeats 1150000

def word {v : ℝ} : ∀ b : Route, Atom F u v r b → Family
  | ⟨.old,_⟩, x => (x : Fiber F v r ∅).val
  | ⟨.group X,_⟩, x => (x : Fiber F v r X).val
  | ⟨.letter _,_⟩, x => (x : Slot.Local F u).val

theorem charge_word (η : Wide) :
    Prune.charge η a z = Slot.price F η.val (word a z) := by
  rcases a with ⟨kind,k⟩
  cases kind <;> rfl

theorem valid : Valid F (word a z) := by
  rcases a with ⟨kind,k⟩
  cases kind with
  | old =>
    change Fiber F (v₀) r ∅ at z
    exact ⟨z.property.1,z.property.2.1⟩
  | group X =>
    change Fiber F (v₀) r X at z
    exact ⟨z.property.1,z.property.2.1⟩
  | letter _ =>
    change Slot.Local F u at z
    exact ⟨z.property.1,z.property.2.1⟩

def nativeFrame : Sphere :=
  match a.kind with
  | .letter i => Display.frame g i a.depth
  | _ => (0,Display.step m a.depth)

theorem raw :
    spot g a z = (nodes (word a z)).image (act (nativeFrame g a)) := by
  rcases a with ⟨kind,k⟩
  cases kind with
  | old =>
    rw [spot,Display.iterated]
    rfl
  | group X => exact Display.group g X k z
  | letter i => exact Display.letter g i k z

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Origin
end
