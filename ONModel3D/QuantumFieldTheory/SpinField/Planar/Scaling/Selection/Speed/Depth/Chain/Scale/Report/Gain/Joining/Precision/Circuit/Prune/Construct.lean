module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Placement

/-! Adjoin the activated objects and ordinary measures to the previous graph on their exact union of supports. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune

open Finset Network Network.Flow Acceleration Calibration
open Letter.Period.Magnetic
open Initial (Tested)
open Initial.Place (act)
open Function (update update_self update_of_ne update_eq_self)
open Support (Space Fiber)
open Slot (Mass)
open Mark.Tree (nodes)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Circuit.Action (Uses Port moved)
open scoped Classical

variable {κ ι : Type} {F : Frame κ} {u v r H δ : ℝ} {m n : ℕ} {B X Y : Finset Site}
    (g : Cluster.Scheme F u r H δ m n) (l : Parent.Length F u r δ) (η : Wide)

local notation "v₀" => r*(1/2+δ)
set_option maxHeartbeats 1300000
open Translation.Packet (packets mem_packets)
open Board (available)
open Register (Packet)
open Cluster (site)

variable {D : ι → Route} {E : Finset (Finset Site)}
    (he : Packet H E) {V : Finset Site}
variable [Fintype ι] [DecidableEq ι]
    {a : Input F u (r*(1/2+δ)) r D → Space F (r*(1/2+δ)) r B}

local notation "S₁" => Input F u (r*(1/2+δ)) r (rows D he V)
local notation "S₂" => Sample F u (r*(1/2+δ)) r (rows D he V)
local notation "N₁" => Atom F u (r*(1/2+δ)) r ∘ rows D he V
variable (hB : B ⊆ X)
    (hd : E ∈ packets H (Board.available H X B))

local notation "E₀" => And.right (mem_packets.mp hd)
local notation "V₀" => Board.vacant X B E
local notation "D₀" => rows D E₀ V₀
local notation "D₁" => batch D E₀ V₀

def grow (a : Input F u (v₀) r D → Space F (v₀) r B)
    (x : Input F u (v₀) r (rows D (mem_packets.mp hd).2 (Board.vacant X B E))) :=
  (Board.ready g l hB hd).glue η
    ((Board.active_room g (Board.active_away hd)).glue η (a (fun i => x (.inl i)))
      (incoming g η E₀ x)) (background g l η E₀ x)

theorem grow_uses (ha : Uses univ a) :
    Uses univ (grow g l η hB hd a) := by
  have h₁ := ((inherited E₀ (V := V₀) ha).product
    (uses_incoming (D := D) (V := V₀) g η E₀) slots_groups).move
      ((Board.active_room g (Board.active_away hd)).fuse η)
      (fun _ => (Board.active_room g (Board.active_away hd)).tested η)
  have h₂ := (h₁.product (uses_background g l η E₀) slots_letters).move
    ((Board.ready g l hB hd).fuse η) (fun _ => (Board.ready g l hB hd).tested η)
  rw [slots_all] at h₂
  exact h₂

omit [DecidableEq ι] in
theorem combined_spots (x : S₂) :
    placed g (D := rows D he V) x =
      (placed g (D := D) (fun i => x (.inl i)) ∪ nodes (actual g he x).val) ∪
        nodes (ordinary g l he x).val := by
  rw [actual_spots,ordinary_spots]
  ext k
  simp only [placed,mem_union,mem_biUnion,mem_univ,true_and]
  constructor
  · rintro ⟨i,hi⟩
    rcases i with i | i | i
    · exact Or.inl (Or.inl ⟨i,hi⟩)
    · exact Or.inl (Or.inr ⟨i,hi⟩)
    exact Or.inr ⟨i,hi⟩
  rintro ((⟨i,hi⟩ | ⟨i,hi⟩) | ⟨i,hi⟩)
  · exact ⟨.inl i,hi⟩
  · exact ⟨.inr (.inl i),hi⟩
  exact ⟨.inr (.inr i),hi⟩

theorem extend_graph (ha : Realized g η D a) :
    Realized g η D₀ (grow g l η hB hd a) := by
  refine ⟨grow_uses g l η hB hd ha.uses,fun x => ?_⟩
  obtain ⟨y,hy,hn⟩ := ha.points (fun i => x (.inl i))
  let r₁ := Board.active_room g (Board.active_away hd)
  let r₂ := Board.ready g l hB hd
  refine ⟨r₂.joined (r₁.joined (y,actual g E₀ x),ordinary g l E₀ x),?_,?_⟩
  · have hz : a (fun i => insertions η x (.inl i)) = Support.point η y := hy
    rw [grow,hz,incoming_at,background_at,Board.RoomFor.point,Board.RoomFor.point]
  change nodes (Flow.join (Flow.join y.val (actual g E₀ x).val)
    (ordinary g l E₀ x).val) = _
  rw [Mark.Tree.nodes_join,Mark.Tree.nodes_join,hn,combined_spots g l E₀]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune
end
