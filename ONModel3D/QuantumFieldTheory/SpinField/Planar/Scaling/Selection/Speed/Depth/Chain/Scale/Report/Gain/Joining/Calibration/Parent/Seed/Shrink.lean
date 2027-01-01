module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Trial.Dilated

/-! Reconcile the stationary cell dilation with the signed measure action. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed

open Network Network.Flow Acceleration Function
open Slot (Mass Local)
open Letter.Period.Magnetic
open Recovery.Letter.Restart.Symmetry (Group3)
open Support (Space Fiber toSingle)
open Turn (Same Paired)
open scoped Classical

variable {κ A : Type} {F : Frame κ} {u v : ℝ} {m n : ℕ} {θ : Wide} {g : Group3}
    (L : Placement.Layout F u v n) (r : ℝ)
    (hp : 1 ≤ F.protect) (hu : u < 1/2)
open Slot (scale)
open Precision.Seed.Shrink (graph)
open Symmetry.Cube (push)
variable (ℓ : ℕ)

def chamber (ℓ : ℕ) (F : Frame κ) (hu : u < 1/2) : Zoom F u ((scale F ℓ).val/2) where
  factor := scale F ℓ
  period := ⟨_,Slot.scale_lattice F ℓ⟩
  inside := (mul_le_mul_of_nonneg_left hu.le (scale F ℓ).property.le).trans_eq (mul_one_div _ _)

theorem atom (w : Local F u) :
    graph ℓ hu w = Support.single (scale F ℓ).val ((chamber ℓ F hu).atom w) := by
  refine Subtype.ext ?_
  change Placement.translate 0 (Slot.shrinkBy (scale F ℓ) w.val) = Slot.shrinkBy (scale F ℓ) w.val
  let y := Slot.shrinkBy (scale F ℓ) w.val
  refine congrArg (fun f => (⟨y.1,f⟩ : Family)) (funext fun i => ?_)
  change Placement.shift 0 (y.2 i) = y.2 i
  cases y.2 i <;> simp [Placement.shift]

theorem shrink (x : Mass F u) :
    Precision.Seed.Shrink.push ℓ hu hp θ x =
      toSingle (scale F ℓ).val ((chamber ℓ F hu).move θ hp hu x) := by
  apply N.ext
  intro t
  let L := (N.eval _).flip t
  have ht : Initial.Tested L := ⟨t,fun _ => rfl⟩
  have hh := Precision.Chart.Child.pushed_test ℓ hu hp θ ht
  have hv := Turn.tested_reindex (Support.single (F := F) (u := (scale F ℓ).val/2)
    (scale F ℓ).val) Support.measurable_single ht
  refine congrFun (hh.ext_point θ ((chamber ℓ F hu).tested θ hp hu hv) ?_) x
  intro w
  rw [Precision.Seed.Shrink.push_point,atom]
  simp only [Function.comp_apply,ContinuousLinearMap.comp_apply,Zoom.move_point]
  exact congrArg L (Turn.single_point θ _).symm

theorem pushed {x y : Mass F u} (h : Same θ (push g x) y) :
    Paired θ g (Precision.Seed.Shrink.push ℓ hu hp θ x)
      (Precision.Seed.Shrink.push ℓ hu hp θ y) := by
  rw [shrink,shrink]
  apply Turn.Same.single
  rw [Zoom.push]
  exact Zoom.same _ _ _ _ h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed
end
