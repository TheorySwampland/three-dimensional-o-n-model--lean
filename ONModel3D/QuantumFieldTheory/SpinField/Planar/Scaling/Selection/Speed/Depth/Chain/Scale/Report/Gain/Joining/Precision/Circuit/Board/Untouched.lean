module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Board.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Ordinary.Response

/-! Sum each free parent over the private inputs of its own active zone in the original physical alphabet. -/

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

abbrev Private (A : Type) (m : ℕ) (t : ℝ) (Y : Finset Site) :=
  ↥Y → ↥(zone m t) → A

def charge (t : ℝ) (z : Private A m t (vacant U B D)) :=
  ∏ i : ↥(vacant U B D),
    (K (Gap.Array.pad (zone m t) pad (z i))).mass (a ⟨i.val,(mem_sdiff.mp i.property).1⟩)

def cells (z : Private A m t (vacant U B D)) :=
  fun j => Ordinary.child g l h (position (vacant U B D) j) b W
    (z ((vacant U B D).equivFin.symm j))

theorem fresh (R : ∀ i, Space F (v₀) r (Y₀ i)) :
    focus g l η hB hd V R (fun i => W₂ (position Z₀ i) (rests B D a i)) =
      ∑ z : Private A m t (vacant U B D),
        charge (B := B) (D := D) pad a K t z •
          focus g l η hB hd V R (cells (B := B) (U := U) (D := D) g l η W h b z) := by
  let Q (i : ↥(Z₀)) (z : ↥(zone m t) → A) :=
    (K (Gap.Array.pad (zone m t) pad z)).mass (a ⟨i.val,(mem_sdiff.mp i.property).1⟩)
  let v (i : Fin (Z₀).card) (z : ↥(zone m t) → A) :=
    Ordinary.child g l h (position Z₀ i) b W z
  exact focus_right g l η hB hd V R (R := fun _ => ↥(zone m t) → A) v Q

def actual (x : Input A (zone m t) c w₀) (z : Private A m t (vacant U B D)) :=
  focus g l η hB hd V (bodies g l η hd d W c w₀ (zone m t) x)
    (cells (B := B) (U := U) (D := D) g l η W h b z)

def subtotal (x : Input A (zone m t) c w₀) (z : Private A m t (vacant U B D)) :=
  costAt pad P L a c w₀ (zone m t) x *
    charge (B := B) (D := D) pad a K t z

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Board
end
