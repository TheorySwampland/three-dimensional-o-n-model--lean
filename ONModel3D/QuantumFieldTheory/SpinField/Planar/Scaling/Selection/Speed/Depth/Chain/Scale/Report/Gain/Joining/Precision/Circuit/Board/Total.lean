module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Board.Untouched

/-! Evaluate the whole transmitted component with the same retained term before any averaging over the unused fine sites. -/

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
open Function (update)
open Exterior (Separate)
variable (η : Wide) (hB : B ⊆ U) (hd : D ∈ packets H (available H U B))
    (old : Words A B → Space F (r*(1/2+δ)) r B)
    (d : Entries A F (r*(1/2+δ)) r) (W : A → Mass F u)
    {T : Space F (r*(1/2+δ)) r U →L[ℝ] ℝ}
    (hT : Reading η o O T) (hO : Separation F (r*(1/2+δ)) r U O)
    (hi : Invariant F (Flow.value F.cost F.period_pos o η.width))

local notation "D₀" => (And.right (mem_packets.mp hd))
local notation "Z₀" => vacant U B D
local notation "Y₀" => Cluster.site (And.right (mem_packets.mp hd))
open UniqueCFT.Report (Law)
open Letter.Period.Magnetic.Packing (Grid)
open Recovery.Letter (Word)
open Turn
open Draw (Marked Choice)
open Regroup (options Far)
open Parent (Central)

variable {J : Finset (Grid m)} {S : Finset (Finset Site)} {M : Finset Site}
    (pad : A) (P L : Site → Word A m → Law A) (a : Words A U)
    (V : Space F (r*(1/2+δ)) r B)
    (C : ∀ j, Space F (r*u) r {position (vacant U B D) j})
    (c : Choice m H S D) (w₀ : Far m (U \ M) c)
    (hM : M ⊆ B) (hP : ∀ y ∈ U, Central J (P y)) (hL : ∀ y ∈ U, Central J (L y))

local notation "d₂" => assembled g η J pad P L l.edge l.small l.lattice d W U S
local notation "s₀" => scattered g η J pad P L l.edge l.small l.lattice d W U
local notation "e" => ((Packet.enumerate (And.right (mem_packets.mp hd))))
set_option maxHeartbeats 1600000
open Report (zone)
variable {t : ℝ} (h : Room F u η γ)
    (b : Gap.Physical.Block F m u t) (K : Word A m → Law A)
local notation "J₀" => zone m t
local notation "W₂" => (fun z => Ordinary.row g l h z b W pad K)

theorem total (hM : M ⊆ B) (hP : ∀ y ∈ U, Central (zone m t) (P y))
    (hL : ∀ y ∈ U, Central (zone m t) (L y)) :
    focus g l η hB hd V
        (fun i => assembled g η (zone m t) pad P L l.edge l.small l.lattice d W U S
          (Y₀ i) (touches hd a i))
        (fun i => W₂ (position Z₀ i) (rests B D a i)) =
    ∑ c : Choice m H S D, Draw.cost c •
      ∑ w₀ : Far m (U \ M) c, ∑ x : Input A (zone m t) c w₀, ∑ z : Private A m t (vacant U B D),
        subtotal (B := B) pad P L a c w₀ K x z •
          actual g l η hB hd d W V c w₀ h b x z := by
  rw [active_at g l η hB hd d W pad P L a V _ hM hP hL]
  refine sum_congr rfl fun c _ => congrArg (Draw.cost c • ·)
    (sum_congr rfl fun w _ => sum_congr rfl fun x _ => ?_)
  rw [fresh g l η hB hd W pad a V h b K (bodies g l η hd d W c w (zone m t) x),smul_sum]
  exact sum_congr rfl fun z _ => (mul_smul _ _ _).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Board
end
