module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Native.Collection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Native.Rescale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Optic.Room

/-! Insert the marked array into the measured sphere. The receiving graph is measurable and is exactly the original aggregate on sampled coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Frozen.Native

open Finset Network Network.Flow Acceleration
open Acceleration.Support (Space Fiber)
open Acceleration.Register (Packet fine width_real)
open Acceleration.Cluster (Scheme)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Stress.Fixed.Construction.Mesh.Root.Block (index width)
open Fair (SlotIndex append)
open Direct (Route Delivered parent)
open Translation.Packet (outside packets mem_packets)
open Precision.Circuit.Prune.Display (step)
open QFTInfra.Foundation (Point)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u r H δ : ℝ}
    {a m j k N₀ : ℕ} {L : Finset SlotIndex}
    {M₀ M B Z : Finset Site} {U : ℕ → Finset Site} {T : Finset (Finset Site)}
    (g : Scheme F u r H δ m a)

open Scaling.Selection.Letter.Period.Magnetic (N)
open Scaling.Selection.Letter.Period.Magnetic.Initial (Tested)
open Scaling.Selection.Letter.Period.Magnetic.Initial.Place (Valid act)
open Translation.Reversal.Direct
open Network.Flow.Mark.Tree (nodes mem_nodes)
open Function (update update_self update_of_ne)
open Turn.Draw (Choice assemble)
open Slot (Mass)
open Filter
open scoped Topology

variable {η : Wide} {v : Stack.Tape} {V : Flow.Family → ℝ}
    {S D : Finset (Finset Site)} {n : ℕ}
    {P : Slot.Mass F u →L[ℝ] Slot.Mass F u}

set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1200000

namespace Collection

open Spherical
open Spherical.Mixed (Graph)
open Spherical.Projection.Registration (Model)
open Precision.Circuit.Prune.Optic (Fits)
open Shield.Frontier.Letter.Activation (Label)
open Shield.Frontier.Letter.Activation.Record.Arc

variable {G : Frame κ} {I Z₀ : Type} {μ : Model G} {w : ℝ} {q : Sphere}
    (hl : Location m j u r (slots M₀ L) M)
    (hq : Anchor.Room F m j u r (slots M₀ L) q w) (e : Fin L.card ≃ ↥L)
    (hi : start M₀ ∉ L) (pole : Atlas.Space) (hz : ‖pole‖ = 1)
    (hμ : Fits μ F w n) (b : Label I Z₀)

def input (y : Pack F u r M₀ e) : Fiber F w 1 {0} :=
  Anchor.graph g hl hq (restore e y)

include hi in
theorem measurable_input :
    Measurable (input g hl hq e) := by
  exact (Anchor.layout g hl hq (slots M₀ L).equivFin.symm).measurable_assemble.comp
    (measurable_pi_iff.mpr fun k =>
      measurable_at e hi _ ((slots M₀ L).equivFin.symm k).property)

include hi in
theorem input_at (p : Sample F u r) :
    input g hl hq e (coordinates e M₀ p) = Anchor.graph g hl hq p := by
  exact congrArg (Anchor.layout g hl hq (slots M₀ L).equivFin.symm).assemble
    (funext fun k => projected e hi p _ ((slots M₀ L).equivFin.symm k).property)

def sphere (x : Fiber F w 1 {0}) : Surface.State I Z₀ μ n :=
  (b,⟨Graph.single pole hz x.val,Precision.Circuit.Prune.Optic.valid pole hz hμ (Support.slot x)⟩)

theorem measurable_sphere : Measurable (sphere pole hz hμ b) :=
  measurable_const.prodMk (((Graph.measurable_single pole hz).comp measurable_subtypeVal).subtype_mk)

def receiver (y : Pack F u r M₀ e) : Surface.State I Z₀ μ n :=
  sphere pole hz hμ b (input g hl hq e y)

include hi in
theorem measurable_receiver : Measurable (receiver g hl hq e pole hz hμ b) :=
  (measurable_sphere pole hz hμ b).comp (measurable_input g hl hq e hi)

include hi in
theorem receiver_at (p : Sample F u r) :
    receiver g hl hq e pole hz hμ b (coordinates e M₀ p) =
      sphere pole hz hμ b (Anchor.graph g hl hq p) :=
  congrArg (sphere pole hz hμ b) (input_at g hl hq e hi p)

end Collection

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Frozen.Native
end
