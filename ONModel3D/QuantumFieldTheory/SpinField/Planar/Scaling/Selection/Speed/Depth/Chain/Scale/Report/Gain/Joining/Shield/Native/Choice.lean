module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Native.Literal

/-! Every marked choice moves correctly in front of an arbitrary measured past. Point tests determine the entire past, including the initial graph. -/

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

open Network.Eliminate (low)
variable [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p₀ d : ℝ} [FiniteDimensional ℝ (low Q Δ p₀)]
    {X₀ : Calibration.High.Supply κ Q Δ p₀ d u η}
    (g₀ : Scheme X₀.F u r H δ m a)
    {x : Table.Map X₀.F.Tone} {y : Stack.Tape}
    (hw : (width m:ℝ) = X₀.F.ratio.val^(a+n))

variable (hs : Joint.Sockets X₀ x) (hv : Stack.Matches X₀.F η y (Flow.value X₀.F.cost X₀.F.period_pos (X₀.F.put X₀.o η.width x) η.width))
    (hV : Scaling.Selection.Letter.Period.Magnetic.Initial.Place.Invariant X₀.F (Flow.value X₀.F.cost X₀.F.period_pos (X₀.F.put X₀.o η.width x) η.width))

variable (c : Choice m H S T)
    (h₁ : Location m j u r (append L j D) M)
    (h₂ : Location m (j+1) u r (append (append L j D) (j+1) T) B)
    (h₃ : Location m j u r (append L j (D ∪ assemble c)) Z)
    {M' Y : Finset Site}
    (hp : Location m (j+1) u r (append L j D) M')
    (hf : Fresh L (j+1)) (hf' : Fresh L (j+2)) (hD : Packet H D)
    (hT : T ∈ packets H (outside H Y M')) (h : Packet H (D ∪ assemble c))

include hw hs hv hV h₁ hp hf hf' hD hT h

theorem on_points (p : Sample X₀.F u r) (w : Samples X₀.F u r) :
    read g₀ η h₂ y (put (put (atoms η p) (j+1) (points η w)) (j+2)
      (rows g₀ η (X₀.arc n x) c (points η w))) =
    read g₀ η h₃ y (put (atoms η p) (j+1) (points η w)) := by
  have he := replace c h₂ g₀ hs hv hV hp hT (hf'.append (by omega))
    (insertRow p (j+1) w) w n
  rw [← atom_put] at he
  exact he.trans (literal g₀ c h₁ h₂ h₃ X₀.h hw hv hV hf hf' hD (mem_packets.mp hT).2 h p w)

theorem on_record (z : View X₀.F u r) (w : Samples X₀.F u r) :
    read g₀ η h₂ y (put (put z (j+1) (points η w)) (j+2)
      (rows g₀ η (X₀.arc n x) c (points η w))) =
      read g₀ η h₃ y (put z (j+1) (points η w)) := by
  have hleft := ((measured g₀ η h₂ y).hold (hf'.append (by omega))
    (rows g₀ η (X₀.arc n x) c (points η w))).hold hf (points η w)
  have hright := (measured g₀ η h₃ y).hold hf (points η w)
  exact congrFun (Indexed.ext η hleft hright
    (fun p => on_points g₀ hw hs hv hV c h₁ h₂ h₃ hp hf hf' hD hT h p w)) z

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Frozen.Native
end
