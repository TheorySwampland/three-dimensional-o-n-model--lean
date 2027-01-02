module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Terminal.Collapse
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Construct

/-! Add the last packet to the physical graph in place. No letter is inserted on the ordinary complement. -/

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

def added (a : Input F u (v₀) r D → Space F (v₀) r B)
    (x : Input F u (v₀) r (rows D (mem_packets.mp hd).2 ∅)) :=
  (Board.active_room g (Board.active_away hd)).glue η
    (a (fun i => x (.inl i))) (incoming g η E₀ x)

theorem added_uses (ha : Uses univ a) :
    Uses univ (added g η hd a) := by
  have hz := slots_all (ι := ι) (E := E) (V := ∅)
  have he : letters ι E ∅ = ∅ := by simp [letters]
  rw [he,union_empty] at hz
  have h := ((inherited E₀ (V := ∅) ha).product
    (uses_incoming (D := D) (V := ∅) g η E₀) slots_groups).move
    ((Board.active_room g (Board.active_away hd)).fuse η)
    (fun _ => (Board.active_room g (Board.active_away hd)).tested η)
  rw [hz] at h
  exact h

include l in
theorem last_graph (ha : Realized g η D a) :
    Realized g η D₀ (added g η hd a) := by
  refine ⟨added_uses g η hd ha.uses,fun x => ?_⟩
  obtain ⟨y,hy,hn⟩ := ha.points (fun i => x (.inl i))
  let r₁ := Board.active_room g (Board.active_away hd)
  refine ⟨r₁.joined (y,actual g E₀ x),?_,?_⟩
  · have hz : a (fun i => insertions η x (.inl i)) = Support.point η y := hy
    rw [added,hz,incoming_at,Board.RoomFor.point]
  change Mark.Tree.nodes (Flow.join y.val (actual g E₀ x).val) = _
  rw [Mark.Tree.nodes_join,hn,combined_spots g l E₀,ordinary_spots]
  simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Terminal
end
