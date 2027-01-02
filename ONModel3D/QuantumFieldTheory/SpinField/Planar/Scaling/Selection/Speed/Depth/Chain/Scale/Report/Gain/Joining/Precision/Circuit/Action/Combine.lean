module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Action.Neutral
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Board.Focus

/-! A retained signed term, independent output components and narrow free parents can be combined with their original input slot sets. -/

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

variable {M A : Finset Site} {T : Finset (Finset Site)}
    (hM : M ⊆ A) (hT : T ∈ packets H (available H A M))
    {root : Input F u (r*(1/2+δ)) r B → Space F (r*(1/2+δ)) r M}
    {row : ∀ i : ↥T, Input F u (r*(1/2+δ)) r B → Space F (r*(1/2+δ)) r i.val}
    {free : ∀ j : ↥(vacant A M T), Input F u (r*(1/2+δ)) r B → Space F (r*u) r {j.val}}

local notation "N₀" => vacant A M T
local notation "Y₀" => (Packet.enumerate (And.right (mem_packets.mp hT)))

variable {I : Type} [Fintype I] {V₀ : I → Finset Site} {R₀ : I → Finset Port}
    {k : ℕ} (e : Fin k ≃ I)
    {L : Layout F w w r r (fun i => V₀ (e i)) X}
    {z : ∀ i, Input F u (r*(1/2+δ)) r B → Space F w r (V₀ i)}

theorem indexed (hL : Board.Neutral L) (hw : w < 1/2)
    (hz : ∀ i, Rendered g η f (R₀ i) (z i))
    (hd : ∀ i j, i ≠ j → Disjoint (R₀ i) (R₀ j)) :
    Rendered g η f (univ.biUnion R₀)
      (fun x => L.product η g.protect hw (fun i => z (e i) x)) := by
  have he : univ.biUnion R₀ = univ.biUnion (fun i => R₀ (e i)) := by
    ext y
    simp only [mem_biUnion,mem_univ,true_and]
    exact ⟨fun ⟨i,h⟩ => ⟨e.symm i,by rwa [e.apply_symm_apply]⟩,
      fun ⟨i,h⟩ => ⟨_,h⟩⟩
  rw [he]
  exact neutral hL hw (fun i => hz (e i)) (fun i j h => hd _ _ (e.injective.ne h))

variable {R₁ : ↥T → Finset Port} {R₂ : ↥(vacant A M T) → Finset Port}

theorem combine
    (h₀ : Rendered g η f S root)
    (h₁ : ∀ i, Rendered g η f (R₁ i) (row i))
    (h₂ : ∀ j, Rendered g η f (R₂ j) (free j))
    (d₁ : ∀ i j, i ≠ j → Disjoint (R₁ i) (R₁ j))
    (d₂ : ∀ i j, i ≠ j → Disjoint (R₂ i) (R₂ j))
    (d₃ : Disjoint S (univ.biUnion R₁))
    (d₄ : Disjoint (S ∪ univ.biUnion R₁) (univ.biUnion R₂)) :
    Rendered g η f ((S ∪ univ.biUnion R₁) ∪ univ.biUnion R₂)
      (fun x => focus g l η hM hT (root x)
        (fun i => row (Y₀ i) x)
        (fun j => free ((N₀).equivFin.symm j) x)) := by
  have ha := indexed g η (Y₀) (V₀ := fun i : ↥T => i.val)
    (Board.neutral_occupied g (mem_packets.mp hT).2) (g.room.trans_lt g.small) h₁ d₁
  have hb := indexed g η (N₀).equivFin.symm (V₀ := fun j : ↥(N₀) => {j.val})
    (Board.neutral_line g N₀) (Board.narrow_lt g) h₂ d₂
  exact (h₀.glue ha d₃ (Board.active_room g (Board.active_away hT))).glue hb d₄
    (Board.ready g l hM hT)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Action
end
