module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Order.Entry

/-! Each position choice loses no degree, even when several children register at the same parent. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Order

open Finset
open scoped Classical

open Filter Acceleration
open Turn.Draw (choices Covers selected output Mark)
open Acceleration.Register (Packet size Geometry Isolated)
open Acceleration.Cluster (Scheme entry site cast_norm)
open Acceleration.Bundle (Pair Activity view)
open Network Network.Flow
open scoped Topology

variable {κ : Type} {F : Frame κ} {u r H δ q : ℝ}
    {a m : ℕ} {η : Wide} {X Y : Finset Site} {D S : Finset (Finset Site)}
    {f : ℝ → Pair F u r} {g : Scheme F u r H δ m a}

theorem count (m : ℕ) (hD : Packet H D) (v : Mark D) :
    (output m v).card ≤ size D := by
  refine card_biUnion_le.trans (sum_le_sum fun X hX => ?_)
  rw [Turn.Draw.title]
  split
  · rw [card_singleton]
    exact card_pos.mpr (hD.connected _ hX).1
  exact card_image_le

theorem cast_order {f₀ : ℝ → Support.Space F u r X}
    (hX : AtLeast Y.card f₀) (h : X = Y) (c : ℝ) :
    AtLeast Y.card (fun t => c • cast (congrArg (Support.Space F u r) h) (f₀ t)) := by
  subst Y
  exact hX.linear (c • ContinuousLinearMap.id ℝ _)

theorem selected_order (g : Scheme F u r H δ m a) (η : Wide) (q : ℝ)
    (h₀ : AtLeast 1 f) (h : ∀ X, AtLeast X.card (fun t => view F u r (q^2) X (f t).1))
    (i : ↥(choices m H S Y)) : AtLeast Y.card (fun t => selected g η q (f t) i) := by
  obtain ⟨_,hc,he⟩ := Turn.Draw.mem_choices.mp i.property
  have hm := merge_order g η q hc.1 i.val.2 h₀ (fun X _ => h X)
  have hk : Y.card ≤ size i.val.1 := (congrArg Finset.card he.symm).le.trans (count m hc.1 i.val.2)
  exact cast_order (hm.mono hk) he _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Order
end
