module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Joint.Collect
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Stack.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frozen.Separate

/-! Before the isolated lift, each exact marked product is the literal assembled graph on every point tuple. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Joint

open Finset Filter Network Network.Flow Acceleration
open Acceleration.Support (Fiber Space)
open Acceleration.Register (Packet Isolated anchor)
open Acceleration.Cluster (Scheme site castMap)
open Shield.Final.Frozen (Row points)
open Scaling.Selection.Letter.Period.Magnetic (N)
open Scaling.Selection.Letter.Period.Magnetic.Initial (Tested)
open Function (update_self update_of_ne)
open Slot (Mass)
open scoped Classical Topology

variable {κ : Type} {F : Frame κ} {u r H δ : ℝ} {a m n : ℕ}
    {X Y : Finset Site} {D S T : Finset (Finset Site)} {i : Site}
    (η : Wide) {f : Row F u r → ℝ}

set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 160000

open Scaling.Selection.Letter.Period.Magnetic.Placement (stack translate)
open Scaling.Selection.Letter.Period.Magnetic.Initial.Place (Valid stack_mem)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Shield.Final.Frozen (returnAt at_anchor adapt rows)
open Mark.Tree (nodes mem_nodes)
open Turn.Draw (Choice choices mem_choices assemble)

variable (g : Scheme F u r H δ m a) (w : ∀ X, Fiber F u r X)
    (h : Packet H D) (hT : Packet H T) (c : Choice m H S T)

local notation "Id₀" => (ContinuousLinearMap.id ℝ (Mass F u))

open Scaling.Selection.Letter.Period.Magnetic.Initial.Place (Invariant act)
open Shield.Final.Frozen (stable_id)

def raw (v : Stack.Tape) (x : Row F u r) :=
  Stack.read g η hT v (rows g η Id₀ c x)

theorem raw_test (v : Stack.Tape) :
    Shield.Final.Frozen.Test (assemble c) (raw η g hT c v) :=
  Shield.Final.Frozen.pull g η Id₀ stable_id hT c (Stack.realized g η hT v).test

theorem same_nodes {V : Flow.Family → ℝ} (hi : Scaling.Selection.Letter.Period.Magnetic.Initial.Place.Invariant F V)
    {w z : Flow.Family} (hw : Valid F w) (hz : Valid F z) (he : nodes w = nodes z) :
    V w = V z := by
  have ha : act Network.Flow.Frame.unit = id := by
    funext b
    rw [act,Network.Flow.Frame.unit,Flow.scale_one]
    cases b <;> simp [Scaling.Selection.Letter.Period.Magnetic.Placement.shift]
  apply hi Network.Flow.Frame.unit w z hw hz
  rw [ha,image_id,he]

theorem raw_points {v : Stack.Tape} {V : Flow.Family → ℝ}
    (hv : Stack.Matches F η v V) (hi : Scaling.Selection.Letter.Period.Magnetic.Initial.Place.Invariant F V) :
    raw η g hT c v (points η w) = V (placed w (Shield.Final.Fair.packet g.geometry hT c) a m) := by
  obtain ⟨y,hy,he⟩ := collect η g w hT c
  have hz := Stack.combined_carrier g hT y
  exact ((Stack.realized g η hT v).test.agree _ _ hy).trans
    ((Stack.matched_points g η hT hv y).trans
      (same_nodes hi ⟨hz.1,hz.2.1⟩ (valid g w _) he))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Joint
end
