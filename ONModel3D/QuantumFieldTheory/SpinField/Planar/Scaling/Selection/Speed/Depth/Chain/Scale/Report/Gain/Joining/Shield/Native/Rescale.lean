module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Native.Move

/-! The actual sampled multilinear measurement is preserved on the contracted common chart. All slots retain their original masses and widths. -/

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
    {a m j k N₀ : ℕ} {L : Finset SlotIndex} {i h : SlotIndex}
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

open Critical (Spacing)
open Scaling.Selection.Letter.Period.Magnetic.Initial.Place (compose)
open Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed (act_compose)

namespace Anchor

variable {q : Sphere} {s : Spacing} {w d : ℝ} {o : Site}

open Shield.Frontier.Letter.Activation.Record.Arc (change change_value)
variable (hl : Location m j u r L M) (hq : Room F m j u r L q w) (hw : w ≤ 1)

def operation (η : Wide) (v : Stack.Tape) (e : Fin L.card ≃ ↥L) :
    ContinuousMultilinearMap ℝ (fun k => Space F u r (e k).val.2) ℝ :=
  ((N.eval _).flip (change g.protect hw 1 {0} η η v)).compContinuousMultilinearMap
    ((layout g hl hq e).product η g.protect g.small)

def read (η : Wide) (v : Stack.Tape) (x : View F u r) :=
  operation g hl hq hw η v L.equivFin.symm (fun k => x (L.equivFin.symm k).val)

theorem measured (η : Wide) (v : Stack.Tape) :
    Indexed L (read g hl hq hw η v) := by
  refine indexed L.equivFin.symm (operation g hl hq hw η v L.equivFin.symm) ?_
  intro x i
  have ht : Tested ((N.eval _).flip (change g.protect hw 1 {0} η η v)) := ⟨_,fun _ => rfl⟩
  exact Turn.tested_slot (layout g hl hq L.equivFin.symm) η g.protect g.small ht x i

theorem atomic (hv : Stack.Matches F η v V) (p : Sample F u r) :
    read g hl hq hw η v (atoms η p) = V (graph g hl hq p).val := by
  let y := fun i => p (L.equivFin.symm i).val
  change N.eval _ ((layout g hl hq L.equivFin.symm).product η g.protect g.small
    (fun i => Support.point η (y i))) (change g.protect hw 1 {0} η η v) = _
  rw [Support.Layout.product_point,Support.point,map_smul,_root_.smul_apply,smul_eq_mul,
    N.eval_dirac,change_value _ _ le_rfl]
  exact hv _

theorem rescale (hv : Stack.Matches F η v V)
    (hV : Scaling.Selection.Letter.Period.Magnetic.Initial.Place.Invariant F V) (hj : j ≤ N₀) :
    full g η N₀ v L = read g hl hq hw η v := by
  rw [full_eq g hv hV hl hj]
  refine Indexed.ext η (Native.measured g η hl v) (measured g hl hq hw η v) fun p => ?_
  rw [Native.atomic g hl hv,atomic g hl hq hw hv]
  exact literal g hl hq hV p

end Anchor

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Frozen.Native
end
