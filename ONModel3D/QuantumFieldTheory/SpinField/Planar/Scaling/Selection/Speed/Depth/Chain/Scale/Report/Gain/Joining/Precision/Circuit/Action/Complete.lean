module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Action.Combine
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Mask.Separate

/-! All three products use exactly the old term, the original occupied slots and the remaining visible letters. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Action

open Finset Network Network.Flow Acceleration
open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic.Initial (Tested)
open Function (update update_self update_of_ne update_eq_self)
open Calibration
open Support (Space Fiber Layout)
open Register (Packet lattice)
open Board (RoomFor)
open scoped Classical
variable {κ : Type} {F : Frame κ} {u v r w s H δ : ℝ} {B U X Y Z : Finset Site}
    {D : Finset (Finset Site)} {m n : ℕ} (g : Cluster.Scheme F u r H δ m n)
    (l : Parent.Length F u r δ) (η : Wide)

local notation "v₀" => r*(1/2+δ)
set_option maxHeartbeats 1100000
open Mark.Tree (nodes mem_nodes nodes_join)
open Letter.Period.Magnetic
open Stress.Fixed.Construction.Mesh.Root (embed)
open Exterior (Reading Separation)
open Initial.Place (Invariant act)
variable {S R : Finset Port} {f : Item → Item}
    {a : Input F u (r*(1/2+δ)) r B → Space F w r X}
    {b : Input F u (r*(1/2+δ)) r B → Space F s r Y}
open Stress.Fixed.Construction.Mesh.Root
open Letter.Period.Magnetic.Report (tile)
open Turn
open Raise (Covered)
open Board (available vacant)
open Translation.Packet (packets mem_packets)
open Board (focus position)
open Roster (ticket rest Ledger)

variable {M A : Finset Site} {T : Finset (Finset Site)}
    (hM : M ⊆ A) (hT : T ∈ packets H (available H A M))
    {root : Input F u (r*(1/2+δ)) r B → Space F (r*(1/2+δ)) r M}
    {row : ∀ i : ↥T, Input F u (r*(1/2+δ)) r B → Space F (r*(1/2+δ)) r i.val}
    {free : ∀ j : ↥(vacant A M T), Input F u (r*(1/2+δ)) r B → Space F (r*u) r {j.val}}

local notation "N₀" => vacant A M T
local notation "Y₀" => (Packet.enumerate (And.right (mem_packets.mp hT)))

variable {U₁ : ↥T → Finset Site} {D₁ : ↥T → Finset (Finset Site)}
    {U₂ : ↥(vacant A M T) → Finset Site}

theorem complete
    (h : Ledger U (ticket X U₁ U₂)) (hd : Mask.Tracks X B D)
    (he : ∀ i, Mask.Tracks (U₁ i) ∅ (D₁ i))
    (h₀ : Rendered g η f (bundle D (vacant X B D)) root)
    (h₁ : ∀ i, Rendered g η f (Mask.part (U₁ i) ∅ (D₁ i)) (row i))
    (h₂ : ∀ j, Rendered g η f ((U₂ j).image Port.letter) (free j)) :
    Rendered g η f
      (bundle (D ∪ univ.biUnion D₁) (vacant U B (D ∪ univ.biUnion D₁)) \
        (rest U (ticket X U₁ U₂)).image Port.letter)
      (fun x => focus g l η hM hT (root x)
        (fun i => row (Y₀ i) x)
        (fun j => free ((N₀).equivFin.symm j) x)) := by
  rw [← Mask.inventory h hd he]
  exact combine g l η hM hT h₀ h₁ h₂
    (fun _ _ hi => Mask.regions h he hi)
    (fun _ _ hi => Mask.letters h hi)
    (Mask.left h hd he) (Mask.right h hd he)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Action
end
