module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Register.Layout
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Cluster.Growth

/-! Keep the old enumeration of the fine objects. Since neither the
center nor the dilation changed, the original product estimate applies
to the new codomain without any change in its constant. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw

open Filter Finset Acceleration
open scoped Classical Topology
open Network Network.Flow
open Acceleration.Support (Space)
open Acceleration.Bundle (Pair)
open Acceleration.Register (Packet size anchor constant)
open Acceleration.Cluster (Scheme Paid entry site overhead overhead_one)
open Stress.Fixed.Construction.Mesh.Root.Block (width)

variable {s d : ℕ} {q C L ε : ℝ}
    {κ : Type} {F : Frame κ} {u r H δ : ℝ}
    {a m : ℕ} {X Y : Finset Site} {D : Finset (Finset Site)}
    (g : Scheme F u r H δ m a) (η : Wide) (h : Packet H D)

variable (v : Draw.Mark D)

def placement : Support.Layout F u (r*(1/2+δ)) r r
    (fun i => Register.source m H D (site h i)) (output m v) :=
  layout v g.geometry h g.period g.narrow (site h)
    (Subtype.val_injective.comp h.enumerate.injective) (fun i => (h.enumerate i).property)

theorem placement_bound (hd : 0 < size D) :
    (placement g h v).cost η.val ≤ overhead F η a m ^ size D := by
  exact Acceleration.Cluster.layout_bound g η h hd

def group (q : ℝ) :
    Pair F u r [×D.card]→L[ℝ] Space F (r*(1/2+δ)) r (output m v) :=
  ((placement g h v).product η g.protect g.small).compContinuousLinearMap
    (fun i => entry F u r q m H D (site h i))

def merge (q : ℝ) :
    Pair F u r [×D.card]→L[ℝ] Space F u r (output m v) :=
  (Bundle.extend F r g.room _).compContinuousMultilinearMap (group g η h v q)

theorem merge_bound (hq : 1 ≤ q) (hd : 0 < size D) :
    ‖merge g η h v q‖ ≤ Acceleration.Cluster.price q (overhead F η a m) (size D) D.card := by
  refine (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans ?_
  refine (mul_le_of_le_one_left (norm_nonneg _) (Bundle.extend_norm g.room)).trans ?_
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  exact mul_le_mul (((placement g h v).norm_product_le η g.protect g.small).trans
    (placement_bound g η h v hd)) (Acceleration.Cluster.entries h hq) (prod_nonneg fun _ _ => norm_nonneg _)
    (pow_nonneg (zero_le_one.trans (overhead_one _ _ _ _)) _)

theorem merge_apply (q : ℝ) (x : Pair F u r) :
    merge g η h v q (fun _ => x) = Bundle.extend F r g.room (output m v)
      ((placement g h v).product η g.protect g.small
        (fun i => entry F u r q m H D (site h i) x)) := rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw
end
