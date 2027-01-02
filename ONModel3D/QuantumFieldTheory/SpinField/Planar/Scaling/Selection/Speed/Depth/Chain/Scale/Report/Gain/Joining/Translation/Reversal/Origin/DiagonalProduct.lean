module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Diagonal

/-! Terms of the product of two absolutely convergent spatial histories may be grouped by total order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin

open Finset Network Network.Flow Acceleration Calibration
open Scaling.Selection.Letter.Period.Magnetic (N)
open Scaling.Selection.Letter.Period.Magnetic.Initial (Tested)
open Support (Space Fiber)
open Precision.Circuit.Board (RoomFor)
open Precision.Seed
open Direct.Stack (Same Symmetric)
open Mark.Tree (nodes nodes_join)
open scoped Classical Topology

variable {κ : Type} {F : Frame κ} {u v w r : ℝ} {X Y Z : Finset Site} {η : Wide}

variable (h : RoomFor r u v w X Y Z) (η : Wide)
    {p : ℕ → Space F u r X} {q : ℕ → Space F v r Y} {s : ℕ → Space F w r Z}
    {α : Space F u r X} {β : Space F v r Y} {γ : Space F w r Z}

theorem product_summable (hp : Summable fun i => ‖p i‖) (hq : Summable fun i => ‖q i‖) :
    Summable (fun z : ℕ × ℕ => h.glue η (p z.1) (q z.2)) := by
  refine Summable.of_norm_bounded (hp.mul_of_nonneg hq (fun _ => norm_nonneg _)
    (fun _ => norm_nonneg _)) ?_
  exact fun z => h.bound η _ _

theorem history_product (hp : HasSum p α) (hq : HasSum q β)
    (hs : Summable (fun z : ℕ × ℕ => h.glue η (p z.1) (q z.2))) :
    HasSum (fun z : ℕ × ℕ => h.glue η (p z.1) (q z.2)) (h.glue η α β) := by
  have he (i) : ∑' j, h.glue η (p i) (q j) = h.glue η (p i) β :=
    (hq.mapL ((h.fuse η).comp (N.product (p i)))).tsum_eq
  have ht : (∑' z : ℕ × ℕ, h.glue η (p z.1) (q z.2)) = h.glue η α β := by
    rw [hs.tsum_prod]
    exact (tsum_congr he).trans (hp.mapL ((h.fuse η).comp (N.right β))).tsum_eq
  rw [← ht]
  exact hs.hasSum

theorem history_convolution (hp : HasSum p α) (hq : HasSum q β)
    (hap : Summable fun i => ‖p i‖) (haq : Summable fun i => ‖q i‖) :
    HasSum (fun n => ∑ i ∈ range (n+1), h.glue η (p i) (q (n-i)))
      (h.glue η α β) := by
  have hf := Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.hasSum_iff.mpr
    (history_product h η hp hq (product_summable h η hap haq))
  refine hf.sigma (fun n => ?_)
  rw [← Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => h.glue η (p i) (q j)),← sum_finset_coe]
  exact hasSum_fintype _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin
end
