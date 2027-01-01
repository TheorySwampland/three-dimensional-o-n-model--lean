module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Raise.Tracks
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Raise.Weight

/-! The replacement cost on the actual unmarked packet is bounded using only its original catalogue. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Raise

open Finset Network Network.Flow Acceleration
open Acceleration.Support (Fiber Space)
open Acceleration.Cluster (Scheme)
open Acceleration.Register (Geometry Packet output size)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Letter.Period.Magnetic (N)
open scoped Classical
variable {κ : Type} {F : Frame κ} {u r H δ q K : ℝ}
    {a m : ℕ} {X Y Z : Finset Site} {D S V : Finset (Finset Site)}
    (g : Scheme F u r H δ m a) (η : Wide)
open Calibration.Parent (Entries)
open Slot (Mass)
open Cluster (entry cast_norm)
variable {A : Type} [Fintype A] {t C J : ℝ}
    (d : Entries A F (r*(1/2+δ)) r) (x : Bundle.Pair F u r)

open Cluster (group layout overhead layout_bound positive_size)
variable {g d x} (h : Tracks g d x S q J)

include h in
theorem Tracks.part_small (hc : Register.Cluster m H D) (hd : D ⊆ S)
    (hq : 0 < q) (ha : Fast.On q S d t) :
    ‖part g η q x hc rfl‖ ≤ Cluster.price q (overhead F η a m * J) (size D) D.card * t^D.card := by
  let L := layout g hc.1
  let f := fun i => Cluster.entry F u r q m H D (Cluster.site hc.1 i) x
  let e := fun i => Activity.size (d (Cluster.site hc.1 i))
  have hs := positive_size hc
  have he (i) : ‖f i‖ ≤ J * e i := h.entry_cost (hd (hc.1.enumerate i).property) D
  have hh : (∏ i, ‖f i‖) ≤ J^(size D) * (((q^2)^(size D-D.card))⁻¹ * t^D.card) := by
    refine (prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => he i)).trans ?_
    rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]
    exact mul_le_mul (pow_le_pow_right₀ h.one (Cluster.size_lower hc.1))
      (cost_product hc.1 d hq ha hd)
      (prod_nonneg fun _ _ => sum_nonneg fun _ _ => norm_nonneg _)
      (pow_nonneg (zero_le_one.trans h.one) _)
  change ‖L.product η g.protect g.small f‖ ≤ _
  refine (L.product_bound η g.protect g.small f).trans
    ((mul_le_mul (layout_bound g η hc.1 hs) hh (prod_nonneg fun _ _ => norm_nonneg _)
      (pow_nonneg (zero_le_one.trans (Cluster.overhead_one ..)) _)).trans_eq ?_)
  rw [Cluster.price,mul_pow (overhead F η a m)]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Raise
end
