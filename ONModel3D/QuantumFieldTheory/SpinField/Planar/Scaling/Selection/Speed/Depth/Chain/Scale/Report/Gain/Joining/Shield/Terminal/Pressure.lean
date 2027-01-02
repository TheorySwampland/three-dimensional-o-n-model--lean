module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Terminal.One
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Terminal.Remainder

/-! The last unnormalized pressure differs from one by at most a fixed multiple of the true terminal activity. The estimate is independent of the number of microscopic cells. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Board

open Network Network.Flow Finset Acceleration Calibration
open Slot (Mass Room)
open Letter.Period.Magnetic
open Initial.Place (Valid Invariant act)
open Initial (Tested)
open Placement (shift center_shift last_shift hole_shift)
open Mark.Tree (nodes mem_nodes nodes_join)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Support (Space Fiber Layout)
open Symmetry.Cube (Away Cover probe)
open Exterior (Reading Separation)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u v w r s γ : ℝ} {η : Wide} {o : F.Tables}
    {X Y Z : Finset Site} {O : Family}

set_option maxHeartbeats 900000
open Register (lattice Packet)
open Translation.Packet (packets mem_packets)
open Translation.Vacuum (distant)
open Parent (Length Entries)
open Cluster (Scheme)
variable {H δ : ℝ} {m n : ℕ} {A : Type} [Fintype A]
    {D : Finset (Finset Site)} {U B : Finset Site}
    (g : Scheme F u r H δ m n) (l : Length F u r δ)

local notation "v₀" => r*(1/2+δ)

open Roster (Words pull)
open Raise (Touched)


open Translation.Packet (empty_packet)
variable (η : Wide) (d : Entries A F (r*(1/2+δ)) r)
    (W : A → Mass F u) (T : Space F (r*(1/2+δ)) r U →L[ℝ] ℝ)
    (ht : Reading η o Placement.empty T) (hw : ∑ a, W a = Report.vacuum F u η)

variable {K q t : ℝ}

def pressure :=
  read g l η (empty_subset U) (start A F (v₀) r η) d W T (fun _ => 1)

def startSize (F : Frame κ) (A : Type) [Fintype A] (u r : ℝ) (η : Wide) :=
  Activity.size (start A F u r η)

include ht hw in
theorem pressure_close (hq : 1 ≤ q) (ha : Fast.On q (labels H U) d t)
    (ht₀ : 0 ≤ t) (ht' : t ≤ 1) (hK : Activity.size W ≤ K) :
    |pressure g l η d W T - 1| ≤ ‖T‖ * startSize F A (v₀) r η *
      (terminalRate F A η r K H U * t) := by
  have hv := empty_value g l η d W T ht hw
  rw [Flow.value,ite_eq_left (show Placement.empty.1 = 0 from rfl)] at hv
  simpa only [hv,pressure,startSize] using read_close g l η (empty_subset U) (start A F (v₀) r η) d W T
    (fun _ => 1) hq ha ht₀ ht' hK (fun _ => (abs_one : |(1:ℝ)| = 1).le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Board
end
