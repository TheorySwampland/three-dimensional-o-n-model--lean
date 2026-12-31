module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Cluster.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Bundle.Extend
import Mathlib.Tactic.Positivity

/-! The coefficient of one unsorted packet is the
actual graph product in translation-compatible order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Cluster

open Filter
open scoped Topology


open scoped Classical
open Finset
variable {s d y : ℕ} {q C L ε : ℝ}

open Network Network.Flow
open Network.Flow.Slot (Mass Local scale)
open Letter.Period.Magnetic (N)
open Support (Space Fiber)
open Acceleration.Bundle (Pair Activity)
open Register (Packet Geometry Isolated anchor output size width_real)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
variable {κ : Type} {F : Frame κ} {u r H δ : ℝ}
    {a m : ℕ} {X Y : Finset Site} {D : Finset (Finset Site)}

variable (g : Scheme F u r H δ m a) (η : Wide) (h : Packet H D)

def group (q : ℝ) :
    Pair F u r [×D.card]→L[ℝ] Space F (r*(1/2+δ)) r (output m D) :=
  ((layout g h).product η g.protect g.small).compContinuousLinearMap
    (fun i => entry F u r q m H D (site h i))

def merge (q : ℝ) :
    Pair F u r [×D.card]→L[ℝ] Space F u r (output m D) :=
  (Bundle.extend F r g.room _).compContinuousMultilinearMap (group g η h q)

theorem merge_bound (hq : 1 ≤ q) (hd : 0 < size D) :
    ‖merge g η h q‖ ≤ price q (overhead F η a m) (size D) D.card := by
  refine (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans ?_
  refine (mul_le_of_le_one_left (norm_nonneg _) (Bundle.extend_norm g.room)).trans ?_
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  exact mul_le_mul (((layout g h).norm_product_le η g.protect g.small).trans
    (layout_bound g η h hd)) (entries h hq) (prod_nonneg fun _ _ => norm_nonneg _)
    (pow_nonneg (zero_le_one.trans (overhead_one _ _ _ _)) _)

theorem merge_apply (q : ℝ) (x : Pair F u r) :
    merge g η h q (fun _ => x) = Bundle.extend F r g.room (output m D)
      ((layout g h).product η g.protect g.small
        (fun i => entry F u r q m H D (site h i) x)) := rfl


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Cluster
end
