module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Terminal.Parts
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Terminal.Rows
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Native.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.Surface.Joint.Charge

/-! Charge the registered physical graph in the actual terminal chart by the product of its original slot prices. -/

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

open Seed.Cap.Occupied.History (Cloud)
open Seed.Cap.Occupied.History.Cloud (Growth tax)
open Frozen.Native.Anchor (focus graph)
open Spherical.Atlas.Gap.Branch.Joint (residual)
open Spherical.Projection.Registration (Model)
open Real (exp)

variable (g : Scheme F u r H δ m n) (hl : Location m j u r L M)
    {ℓ : ℕ} {s : Spacing} {v : Site} {a b : Cloud}
    {G : Frame κ} {M₁ : Model G} {η θ : Wide} {c D₀ K d t : ℝ}

local notation "w₀" => focused m j ℓ s g.geometry.step v pole

variable (hq : Room F m j u r L (focus m j r s v) B)

private theorem bound_fee {α g₁ t₁ a₁ b₁ v₁ d₁ : ℝ}
    (ha : α*g₁*a₁ ≤ d₁) (hb : α*g₁*b₁ ≤ d₁) (ht : 0 ≤ t₁) (hv : 0 ≤ v₁) :
    α * (1 + g₁ * (t₁*a₁ + v₁*b₁)) ≤ α + d₁ * (t₁+v₁) := by
  rw [mul_add,mul_one,← mul_assoc,mul_add,mul_add d₁,mul_comm t₁ a₁,mul_comm v₁ b₁,
    ← mul_assoc,← mul_assoc (α*g₁)]
  exact add_le_add le_rfl (add_le_add (mul_le_mul_of_nonneg_right ha ht)
    (mul_le_mul_of_nonneg_right hb hv))

theorem paid (hr : r ≤ 1) (hw : B ≤ 1)
    (he : G.ratio.val = F.ratio.val) (hu : 32^3*M₁.loss ≤ η.val)
    (hc : M₁.cost ≤ F.cost * exp (η.val-M₁.loss))
    (hm : |c| * M₁.mark ≤ markPrice F.ratio.val * exp (η.val-M₁.loss))
    (hθ : θ.val ≤ M₁.loss) (hD : (1+16*H)*D₀ ≤ 1)
    (ha : Holds (w₀) b L) (hg : Growth a b (t*tax K)) (ht : 0 ≤ t)
    (h₁ : θ.val*gapRate G.ratio.val*tax K ≤ d)
    (h₂ : θ.val*gapRate G.ratio.val*Cloud.shell (16*H) ≤ d) :
    |c|^Flow.count (graph g hl hq p).val.2 *
      Acceleration.Start.Global.Background.price M₁ a.point a.height D₀ θ
        (Graph.single pole hz (graph g hl hq p).val) ≤
      exp θ.val * exp (d*(t+∑ i ∈ L, (i.2.card:ℝ))) *
        ∏ i ∈ L, Slot.price F η.val (p i).val := by
  have hL := mul_nonneg (by norm_num : (0:ℝ) ≤ 16) g.geometry.positive.le
  have hd : D₀ ≤ 1 := by
    apply le_of_not_gt
    intro hh
    exact hh.not_ge ((le_mul_of_one_le_left (zero_le_one.trans hh.le) (le_add_of_nonneg_right hL)).trans hD)
  have hp := evaluation pole hz p g hl hq
  have hs := rows pole hz p g hl ha
  have hf := hs.charged hL hD hd hp hg hθ c (fun i => Slot.price F η.val (p i).val)
    (fun _ hi => price pole hz p g hr hq hw hi M₁ he hu hc hm)
  refine hf.trans ?_
  rw [← Real.exp_add]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_)
    (prod_nonneg fun _ _ => (Slot.price_pos ..).le)
  have hx : 0 ≤ ∑ i ∈ L, (i.2.card:ℝ) := sum_nonneg fun _ _ => Nat.cast_nonneg _
  exact bound_fee h₁ h₂ ht hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Direct.Bead
end
