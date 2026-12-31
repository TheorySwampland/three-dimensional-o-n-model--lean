module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Shrink
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Drop

/-! Retain the strict inner support of a background letter.
The enlarged graph used for reverse differentiation is the image
of this narrower measure. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed

open MeasureTheory Network Network.Flow
open Letter.Period.Magnetic (N)
open Acceleration.Support (Fiber Space point unit)
open Acceleration.Start (includeCell)
open Network.Flow.Slot (price price_pos)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u r B : ℝ} {X Y Z : Finset Site}
    {η θ : Wide} {l k m n : ℕ}

open Letter.Period.Magnetic.Placement (place local_place measurable_place)
open Letter.Period.Magnetic.Report (vacuum)
open Acceleration.Lag (priceFactor priceFactor_pos)

namespace Shrink

variable (n : ℕ) (h : u < 1/2) (hp : 1 ≤ F.protect)
local notation "d" => Subtype.val (Slot.scale F n)

def narrow (x : Slot.Local F u) : Fiber F (d*u) d {0} :=
  ⟨place 0 (Slot.scale F n) x.val,Acceleration.Support.origin.mpr
    (local_place x.property (Slot.scale_lattice F n) (by rw [norm_zero,zero_add]))⟩

theorem measurable_narrow : Measurable (narrow (F := F) (u := u) n) :=
  ((measurable_place _ _).comp measurable_subtypeVal).subtype_mk

def inner (η : Wide) : Slot.Mass F u →L[ℝ] Space F (d*u) d {0} :=
  N.push (narrow n) (ratio n h η) (measurable_narrow n)
    (measurable_ratio n h η) (priceFactor_pos F η n).le (ratio_bound n h hp η)

theorem inner_bound (η : Wide) : ‖inner n h hp η‖ ≤ priceFactor F η n :=
  N.norm_push_le _ _ _ _ _ _

theorem inner_le (F : Frame κ) (n : ℕ) (h : u < 1/2) :
    (Slot.scale F n).val*u ≤ (Slot.scale F n).val/2 := by
  rw [← mul_one_div]
  exact mul_le_mul_of_nonneg_left h.le (Slot.scale F n).property.le

theorem include_inner (η : Wide) (μ : Slot.Mass F u) :
    includeCell F d (inner_le F n h) (Finset.Subset.refl {0}) (inner n h hp η μ) =
      push n h hp η μ := by
  apply N.ext
  intro f
  rw [includeCell,N.eval_reindex,inner,N.eval_push,push,N.eval_push]
  refine congrArg (N.eval _ μ) (Table.ext fun x => ?_)
  rw [N.pull_apply,N.pull_apply,N.pre_apply]
  rfl

theorem inner_point (η : Wide) (x : Slot.Local F u) :
    inner n h hp η (Slot.point η x) = point η (narrow n x) := by
  rw [Slot.point,inner,map_smul,N.push_dirac,smul_smul,ratio,point]
  exact congrArg (fun z : ℝ => z • N.dirac (narrow n x))
    (mul_div_cancel₀ _ (Slot.price_pos _ _ _).ne')

theorem inner_vacuum (η : Wide) :
    inner n h hp η (vacuum F u η) = point η (unit F (d*u) d {0}) := by
  rw [vacuum,inner_point]
  apply congrArg (point η)
  apply Subtype.ext
  exact Sigma.ext rfl (heq_of_eq (funext fun i => Fin.elim0 i))

end Shrink

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed
end
