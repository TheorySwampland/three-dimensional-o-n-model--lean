module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Terminal.Pressure

/-! After every requested observation has stopped, the terminal error is proportional to the mass of the actual retained term. -/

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

variable (η : Wide) (hB : B ⊆ U) (hd : D ∈ packets H (available H U B))
    (old : Words A B → Space F (r*(1/2+δ)) r B)
    (d : Entries A F (r*(1/2+δ)) r) (W : A → Mass F u)
variable (T : Space F (r*(1/2+δ)) r U →L[ℝ] ℝ) (f : Words A U → ℝ)


open Translation.Packet (empty_packet)
variable (R : Space F (r*(1/2+δ)) r B →L[ℝ] ℝ)
    (z : Words A B → ℝ)
    (ht : Reading η o O T) (hr : Reading η o O R)
    (hw : ∑ a, W a = Report.vacuum F u η)

include ht hr hw

variable {K q t : ℝ}

theorem frozen_close (hf : ∀ x, f x = z (pull hB x))
    (hq : 1 ≤ q) (ha : Fast.On q (labels H U) d t)
    (ht₀ : 0 ≤ t) (ht' : t ≤ 1) (hK : Activity.size W ≤ K) (hz : ∀ x, |z x| ≤ 1) :
    |read g l η hB old d W T f - (∑ a, R (old a) * z a)| ≤
        ‖T‖ * Activity.size old * (terminalRate F A η r K H U * t) := by
  rw [← empty_part g l η hB old d W T f R z ht hr hw hf]
  exact read_close g l η hB old d W T f hq ha ht₀ ht' hK (fun x => by rw [hf]; exact hz _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Board
end
