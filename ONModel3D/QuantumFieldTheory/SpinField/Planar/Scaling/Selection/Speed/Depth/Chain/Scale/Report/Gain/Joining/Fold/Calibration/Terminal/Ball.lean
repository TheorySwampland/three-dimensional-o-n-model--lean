module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Terminal.Atom

/-! Each physical leg and its auxiliary center stay in the same translated ball, including the initial marked slot. -/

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

local notation "A₀" => atom m j q pole hz p i
local notation "L₀" => lens m j q i

theorem ball (k : Fin (A₀).word.1) :
    ∃ x ∈ i.2, ‖((A₀).word.2 k).center - (q.2.val • Frozen.Native.center m j r i x + q.1)‖ +
      F.protect * ((A₀).word.2 k).last F.ratio.val < q.2.val * sizeAt m j u i := by
  let t := (p i).val.2 k
  obtain ⟨x,hx,he⟩ := (p i).property.2.2 k
  refine ⟨x,hx,?_⟩
  change ‖(Placement.shift q.1 (Item.scale (L₀).2 t)).center -
    (q.2.val • (frame m j i).2.val • (r • embed x) + q.1)‖ +
    F.protect * (Placement.shift q.1 (Item.scale (L₀).2 t)).last F.ratio.val <
      q.2.val * ((frame m j i).2.val*u)
  rw [← mul_smul,← mul_assoc]
  change ‖(Placement.shift q.1 (Item.scale (L₀).2 t)).center -
    ((L₀).2.val • (r • embed x) + q.1)‖ + _ < (L₀).2.val*u
  rw [Placement.center_shift,Placement.last_shift,add_sub_add_right_eq_sub,Item.center_scale,
    Item.last_scale,← smul_sub,norm_smul_of_nonneg (L₀).2.property.le,
    mul_left_comm F.protect,← mul_add]
  exact mul_lt_mul_of_pos_left he (L₀).2.property

variable (g : Scheme F u r H δ m n)

include g in
theorem near (k : Fin (A₀).word.1) :
    ∃ x ∈ i.2, dist ((A₀).point k) (Atlas.chart pole (q.2.val • Frozen.Native.center m j r i x + q.1)) ≤
      (16*H)*cut m j r q i := by
  obtain ⟨x,hx,he⟩ := ball (m := m) (j := j) (q := q) (i := i) pole hz p k
  have ht := mul_nonneg (zero_le_one.trans g.protect)
    (((A₀).word.2 k).last_pos F.ratio_ge).le
  refine ⟨x,hx,(Precision.Circuit.Prune.Origin.chart_le pole ((A₀).word.2 k).center
    (q.2.val • Frozen.Native.center m j r i x + q.1)).trans ?_⟩
  have hm := mul_le_mul_of_nonneg_left g.geometry.margin
    (mul_nonneg q.2.property.le (frame m j i).2.property.le)
  unfold cut
  unfold sizeAt at he
  linarith only [he,ht,hm]

include g in
theorem bound (hq : Room F m j u r L q B) (hw : B ≤ 1) (hi : i ∈ L)
    (k : Fin (A₀).word.1) : QFTInfra.Foundation.radius ((A₀).word.2 k).center ≤ 2 := by
  obtain ⟨x,hx,he⟩ := ball (m := m) (j := j) (q := q) (i := i) pole hz p k
  have ht := mul_nonneg (zero_le_one.trans g.protect)
    (((A₀).word.2 k).last_pos F.ratio_ge).le
  refine (Current.Multiple.radius_le_norm _).trans
    (mul_le_of_le_one_right (by norm_num) ?_)
  change ‖((A₀).word.2 k).center‖ ≤ 1
  linarith only [he,ht,hq.inside i hi x hx,hw,norm_le_norm_sub_add ((A₀).word.2 k).center
    (q.2.val • Frozen.Native.center m j r i x + q.1)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Direct.Bead
end
