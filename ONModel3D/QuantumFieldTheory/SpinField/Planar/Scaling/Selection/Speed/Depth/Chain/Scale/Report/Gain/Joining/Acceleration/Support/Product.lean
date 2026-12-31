module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Support.Assembly
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Support.Tensor

/-! Transport the dependent tensor of input measures by
the registered assembly. The operator includes exactly the
ratio of the output and input diagram prices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Support

open Filter
open scoped Topology


open MeasureTheory Network Network.Flow
open QFTInfra.Foundation (Point)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Network.Flow.Slot (price price_pos Mass Local ValidLocal)
open Letter.Period.Magnetic (N)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u v r s : ℝ} {X Y : Finset Site} {n : ℕ}

open Critical (Spacing)
open Network.Flow.Slot (shrinkBy size)
open Letter.Period.Magnetic.Placement (place shift translate)
open Network.Volume (unitVolume)

open Letter.Period.Magnetic.Placement (empty stack free_stack price_stack measurable_stack
  legal_place tuned_place center_shift last_shift measurable_place)
variable {Z : Finset Site} {P : Fin n → Finset Site}

namespace Layout

variable (L : Layout F u v r s P Y) (η : Wide) (hA : 1 ≤ F.protect) (hu : u < 1/2)

def move : N (∀ i, Fiber F u r (P i)) →L[ℝ] Space F v s Y :=
  N.push L.assemble (fun w => L.ratio w η.val) L.measurable_assemble (L.measurable_ratio _)
    (L.cost_pos _).le (fun w => L.ratio_le w hA hu η.nonneg)

theorem norm_move_le : ‖L.move η hA hu‖ ≤ L.cost η.val :=
  N.norm_push_le _ _ _ _ _ _

def product : ContinuousMultilinearMap ℝ (fun i => Space F u r (P i)) (Space F v s Y) :=
  (L.move η hA hu).compContinuousMultilinearMap (tensor (fun i => unit F u r (P i)))

theorem norm_product_le : ‖L.product η hA hu‖ ≤ L.cost η.val := by
  refine ((L.move η hA hu).norm_compContinuousMultilinearMap_le _).trans ?_
  exact (mul_le_of_le_one_right (norm_nonneg _) (tensor_bound _)).trans (L.norm_move_le η hA hu)

theorem product_bound (y : ∀ i, Space F u r (P i)) :
    ‖L.product η hA hu y‖ ≤ L.cost η.val * ∏ i, ‖y i‖ :=
  ((L.product η hA hu).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (L.norm_product_le η hA hu)
      (Finset.prod_nonneg fun _ _ => norm_nonneg _))

theorem product_point (w : ∀ i, Fiber F u r (P i)) :
    L.product η hA hu (fun i => point η (w i)) = point η (L.assemble w) := by
  unfold point
  rw [(L.product η hA hu).map_smul_univ (fun i => Slot.price F η.val (w i).val)
    (fun i => N.dirac (w i))]
  change _ • L.move η hA hu (tensor (fun i => unit F u r (P i)) (fun i => N.dirac (w i))) = _
  rw [tensor_dirac,move,N.push_dirac,smul_smul,ratio]
  exact congrArg (fun c : ℝ => c • N.dirac (L.assemble w))
    (mul_div_cancel₀ _ (Finset.prod_pos fun i _ => Slot.price_pos F η.val (w i).val).ne')

end Layout

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Support
end
