module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Native.Outside

/-! The same exterior test reads every replacement of an isolated singleton. The point mass is inserted only after the remaining graph has been fixed. -/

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
    {a m j k N : ℕ} {L : Finset SlotIndex}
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

open Network.Flow.Mark.Tree (nodes_join)

variable (c : Choice m H S T)
    (h : Location m j u r (append L j T) B)
    (p : Sample F u r)

theorem exposure (hv : Stack.Matches F η v V)
    (hV : Scaling.Selection.Letter.Period.Magnetic.Initial.Place.Invariant F V)
    (hp : Fit F) (hu : 1/3 ≤ u) (hl : Location m j u r L M)
    (hT : T ∈ packets H (outside H Z M)) (hf : Fresh L (j+1)) :
    Joint.Exposed F m H (assemble c) η V (branch g c h p η v) := by
  intro i hi he w
  obtain ⟨O,hO,hn⟩ := exterior g c h p w hu hl hT hi he hv hf
  refine ⟨O,hO,1,fun y => ?_⟩
  rw [one_mul,Joint.points_stamp]
  obtain ⟨z,hz,hm⟩ := branch_graph g c h p hv hf (mem_packets.mp hT).2
    (update w {i} (Joint.stamp r i y))
  have ho : Valid F (Flow.join O y.val) :=
    ⟨hO.join hp g.small y.property,Slot.tuned_join F hO.tuned y.property.2.1⟩
  refine hz.trans (hV (Joint.frame F r a m i) _ _ ho
    ⟨z.property.1,z.property.2.1⟩ ?_).symm
  rw [hm,Joint.stamp_nodes w _ hi he,nodes_join,image_union,hn,union_assoc]

open Network.Eliminate (low)
variable [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p₀ d : ℝ} [FiniteDimensional ℝ (low Q Δ p₀)]
    {X₀ : Calibration.High.Supply κ Q Δ p₀ d u η}
    (g₀ : Scheme X₀.F u r H δ m a)
    {x : Table.Map X₀.F.Tone} {y : Stack.Tape}

local notation "shrink" => Scaling.Selection.Letter.Period.Magnetic.Initial.Window.shrink

theorem replace (hs : Joint.Sockets X₀ x) (hv : Stack.Matches X₀.F η y (Flow.value X₀.F.cost X₀.F.period_pos (X₀.F.put X₀.o η.width x) η.width))
    (hV : Scaling.Selection.Letter.Period.Magnetic.Initial.Place.Invariant X₀.F (Flow.value X₀.F.cost X₀.F.period_pos (X₀.F.put X₀.o η.width x) η.width))
    (hl : Location m j u r L M) (hT : T ∈ packets H (outside H Z M))
    (hf : Fresh L (j+1)) (p : Sample X₀.F u r) (w : Samples X₀.F u r) (n : ℕ) :
    read g₀ η h y (put (atoms η p) (j+1) (rows g₀ η (X₀.arc n x) c (points η w))) =
      branch g₀ c h p η y (Joint.change m H (assemble c) (shrink X₀.h n) (points η w)) := by
  have ht := (mem_packets.mp hT).2
  rw [Joint.rows_change η g₀ ht c (X₀.arc n x)]
  exact hs.all (branch_test g₀ c h p η y hf ht)
    (exposure g₀ c h p hv hV X₀.h.fit X₀.h.lower hl hT hf) n _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Frozen.Native
end
