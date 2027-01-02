module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Native.Chart
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Origin.Metric

/-! Use the physical scale of each translated terminal slot as the cutoff for its own footprint. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Direct.Bead

open Finset Network Network.Flow
open Letter.Period.Magnetic
open Initial.Place (act)
open Mark.Tree (nodes mem_nodes)
open Spherical
open Spherical.Mixed (Graph)
open Critical (Spacing)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Acceleration.Cluster (Scheme)
open Frozen.Native (Sample Location frame center sizeAt)
open Frozen.Native.Anchor (Room)
open Fair (SlotIndex)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u r H δ B : ℝ} {m j n : ℕ}
    {L : Finset SlotIndex} {M : Finset Site}
    {q : Sphere} (pole : Atlas.Space) (hz : ‖pole‖ = 1)
    (p : Sample F u r) {i : SlotIndex}

set_option maxHeartbeats 1200000

def lens (m j : ℕ) (q : Sphere) (i : SlotIndex) : Sphere :=
  (q.1,q.2 * (frame m j i).2)

def cut (m j : ℕ) (r : ℝ) (q : Sphere) (i : SlotIndex) :=
  q.2.val * (r*(frame m j i).2.val)/16

theorem cut_pos (m j : ℕ) (hr : 0 < r) (q : Sphere) (i : SlotIndex) :
    0 < cut m j r q i :=
  div_pos (mul_pos q.2.property (mul_pos hr (frame m j i).2.property)) (by norm_num)

theorem cut_fine (m j : ℕ) (hr : r ≤ 1) (q : Sphere) (i : SlotIndex) :
    16*cut m j r q i ≤ (lens m j q i).2.val := by
  change 16*(q.2.val * (r*(frame m j i).2.val)/16) ≤ q.2.val*(frame m j i).2.val
  linarith only [mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left (frame m j i).2.property.le hr) q.2.property.le]

theorem cut_small (m j : ℕ) (hr : r ≤ 1) (hs : q.2.val ≤ 1) (i : SlotIndex) :
    cut m j r q i ≤ 1/8 := by
  have h : (lens m j q i).2.val ≤ 1 :=
    (mul_le_of_le_one_left (frame m j i).2.property.le hs).trans (Frozen.Native.small m j i)
  linarith only [cut_fine m j hr q i,h]

def atom (m j : ℕ) (q : Sphere) (pole : Atlas.Space) (hz : ‖pole‖ = 1)
    (p : Sample F u r) (i : SlotIndex) :=
  Graph.single pole hz (Placement.place (lens m j q i).1 (lens m j q i).2 (p i).val)

local notation "A₀" => atom m j q pole hz p i
local notation "L₀" => lens m j q i

theorem atom_count :
    Flow.count (A₀).word.2 = Flow.count (p i).val.2 := by
  change Flow.count (Placement.shift (L₀).1 ∘ (Item.scale (L₀).2 ∘ (p i).val.2)) = _
  exact (show Flow.count (Placement.shift (L₀).1 ∘ (Item.scale (L₀).2 ∘ (p i).val.2)) =
    Flow.count (Item.scale (L₀).2 ∘ (p i).val.2) from
    sum_congr rfl fun _ _ => Placement.marks_shift _ _).trans (count_scale _ _)

theorem atom_length : (A₀).word.1 = (p i).val.1 := rfl

theorem legal : Legal F.protect F.ratio.val (A₀).word.2 :=
  Placement.legal_place _ _ (p i).property.1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Direct.Bead
end
