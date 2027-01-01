module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Cluster.Finite

/-! Keep the true unmarked output at its smaller width, before the extension into the ambient graph space. -/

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

open Acceleration.Cluster (group entries layout layout_bound overhead overhead_one positive_size)

def part (q : ℝ) (x : Bundle.Pair F u r) (hc : Register.Cluster m H D) (he : output m D = Y) :
    Space F (r*(1/2+δ)) r Y :=
  cast (congrArg (Space F (r*(1/2+δ)) r) he) (group g η hc.1 q (fun _ => x))

theorem group_bound (hc : Register.Cluster m H D) (hq : 1 ≤ q) :
    ‖group g η hc.1 q‖ ≤ Cluster.price q (overhead F η a m) (size D) D.card := by
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  exact mul_le_mul (((layout g hc.1).norm_product_le η g.protect g.small).trans
    (layout_bound g η hc.1 (positive_size hc))) (entries hc.1 hq)
    (prod_nonneg fun _ _ => norm_nonneg _)
    (pow_nonneg (zero_le_one.trans (overhead_one _ _ _ _)) _)

theorem part_bound (x : Bundle.Pair F u r) (hc : Register.Cluster m H D)
    (he : output m D = Y) (hq : 1 ≤ q) (hx : ‖x‖ ≤ K) :
    ‖part g η q x hc he‖ ≤ Cluster.price q (overhead F η a m) (size D) D.card * K^D.card := by
  subst Y
  change ‖group g η hc.1 q (fun _ => x)‖ ≤ _
  refine ((group g η hc.1 q).le_opNorm _).trans ?_
  rw [prod_const,card_univ,Fintype.card_fin]
  have hg := group_bound g η hc hq
  exact mul_le_mul hg (pow_le_pow_left₀ (norm_nonneg _) hx _)
    (pow_nonneg (norm_nonneg _) _) ((norm_nonneg _).trans hg)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Raise
end
