module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Native.Rescale

/-! A terminal reading may be recomputed after shifting the initial center and removing all unused upper layers. The hypothesis concerns only the original positions. -/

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
    {a m j k N : ℕ} {L : Finset SlotIndex} {i h : SlotIndex}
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

theorem refocus (hv : Stack.Matches F η v V)
    (hV : Scaling.Selection.Letter.Period.Magnetic.Initial.Place.Invariant F V)
    (h : Delivered m H U N M₀ L)
    (hd : 0 ≤ d) (he : ∀ i ∈ slots M₀ L, ∀ z ∈ i.2,
      ‖embed z - (step m (i.1-1)).val • embed o‖ ≤ d)
    (hs : s.val ≤ 1) (hp : ∃ k : ℤ, s.val = F.period^k)
    (hs' : s.val * (r*d+u) ≤ w) (hw : w ≤ 1) :
    ∃ M, ∃ hl : Location m (level L) u r (slots M₀ L) M,
      ∃ hq : Room F m (level L) u r (slots M₀ L) (focus m (level L) r s o) w,
      ∀ z : Space F u r M₀, ∀ x : View F u r,
        experiment g η N v z L x = read g hl hq hw η v (update x (start M₀) z) := by
  obtain ⟨M,hl⟩ := delivered g (Native.last h)
  have hq : Room F m (level L) u r (slots M₀ L) (focus m (level L) r s o) w :=
    ⟨hs,hp,fit g.geometry.step g.geometry.radius hd hl.level he hs'⟩
  exact ⟨M,hl,hq,fun z x => congrFun (rescale g hl hq hw hv hV (level_le h))
    (update x (start M₀) z)⟩

end Anchor

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Frozen.Native
end
