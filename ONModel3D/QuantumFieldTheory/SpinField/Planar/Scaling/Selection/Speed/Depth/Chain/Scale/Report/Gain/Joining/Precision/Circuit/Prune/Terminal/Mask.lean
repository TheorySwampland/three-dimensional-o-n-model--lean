module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Terminal.Added
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Terminal.Majorant

/-! At the last level the only new paid slots are the genuine activities. The previous free letters keep their original values. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Terminal

open Finset Network Network.Flow Acceleration Calibration
open Letter.Period.Magnetic
open Slot (Mass)
open Support (Space Fiber)
open Roster (Words)
open Raise (Touched)
open Board (available)
open Parent (Length Entries)
open Cluster (site)
open Translation.Packet (packets mem_packets empty_packet)
open Exterior (Reading)
open scoped Classical

variable {κ C : Type} {F : Frame κ} {u r H δ : ℝ} {m n : ℕ} {B X : Finset Site}
    {E : Finset (Finset Site)} (g : Cluster.Scheme F u r H δ m n)
    (l : Length F u r δ) (η : Wide) (hB : B ⊆ X)
    (hd : E ∈ packets H (available H X B))
    (d : Entries C F (r*(1/2+δ)) r) (W : C → Mass F u)
    (Q : Space F (r*(1/2+δ)) r X →L[ℝ] ℝ)

local notation "v₀" => r*(1/2+δ)
local notation "E₀" => And.right (mem_packets.mp hd)
local notation "V₀" => Board.vacant X B E
local notation "T₀" => Board.RoomFor.restrictLeft (Board.ready g l hB hd) η Q
set_option maxHeartbeats 1250000
open Circuit.Action (Uses)
variable {ι Ω : Type} [Fintype ι] [DecidableEq ι] [Fintype Ω]
    {D : ι → Route} {G : Finset ι}
    {a : Input F u (r*(1/2+δ)) r D → Space F (r*(1/2+δ)) r B}
    {ξ : Ω → Input F u (r*(1/2+δ)) r D} {k : Ω → ℝ}
    {c : ℝ}
local notation "D₀" => rows D E₀ ∅
local notation "G₀" => Finset.image (Sum.inl : ι → Slots ι E ∅) G
variable (he : Register.Packet H E)
local notation "D₁" => rows D he ∅

def load (y : Input F u (v₀) r D) (τ : ∀ i, Space F (v₀) r (site he i)) :
    Input F u (v₀) r (rows D he ∅)
  | .inl i => y i
  | .inr (.inl i) => τ i
  | .inr (.inr i) => (notMem_empty _ i.property).elim

theorem paid_slots :
    (G₀)ᶜ = (Gᶜ).image Sum.inl ∪ groups ι E ∅ := by
  ext i
  rcases i with i|i|i
  · simp [groups]
  · simp [groups]
  exact (notMem_empty _ i.property).elim

theorem load_price (G : Finset ι) (y : Input F u (v₀) r D)
    (τ : ∀ i, Space F (v₀) r (site he i)) :
    (∏ i ∈ (G.image (Sum.inl : ι → Slots ι E ∅))ᶜ, ‖load he y τ i‖) =
      (∏ i ∈ Gᶜ, ‖y i‖) * ∏ i, ‖τ i‖ := by
  have hd : Disjoint ((Gᶜ).image Sum.inl) (groups ι E ∅) := by
    refine disjoint_left.mpr fun i hi hj => ?_
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    simp [groups] at hj
  rw [paid_slots,prod_union hd,prod_image Sum.inl_injective.injOn,groups,prod_image]
  · rfl
  exact fun _ _ _ _ h => Sum.inl.inj (Sum.inr.inj h)

omit [Fintype Ω] in
theorem supply (y : Input F u (v₀) r D)
    (hy : ∀ i ∉ G, ∀ j, ξ j i = y i)
    (τ : ∀ i, Space F (v₀) r (site he i)) (j : Ω) :
    put (G₀)ᶜ (load he y τ) (load he (ξ j) 0) = load he (ξ j) τ := by
  funext i
  rcases i with i|i|i
  · by_cases hi : i ∈ G
    · simp [put,Action.reset,load,hi]
      rfl
    simp [put,Action.reset,load,hi,hy i hi j]
    rfl
  · simp [put,Action.reset,load]
    rfl
  exact (notMem_empty _ i.property).elim

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Terminal
end
