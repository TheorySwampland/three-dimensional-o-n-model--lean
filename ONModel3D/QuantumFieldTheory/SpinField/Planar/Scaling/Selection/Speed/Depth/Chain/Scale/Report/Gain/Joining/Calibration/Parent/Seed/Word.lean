module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Affine.Idle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Cube.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Start.Covariant

/-! Rotate every private letter of the microscopic menu before applying its channel. -/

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
open Recovery.Letter (Word)
open Report (Grading center)
open Carrier.Spin (carryWord)
open Precision.Chart.Child (indices layout)
open Recovery.Letter.Restart.Symmetry (point_linear)
open Symmetry.Cube (center_digit)
open Slot (scale)
variable (ℓ : ℕ) (D : Grading F m)
    {β : Group3 →* Equiv.Perm A} {U : A → Mass F u}

def order (g : Group3) (m : ℕ) :=
  ((indices m).trans (Recovery.Letter.Restart.Symmetry.digit g.1 m)).trans (indices m).symm

theorem order_eq (g : Group3) (m : ℕ) (i : Fin (box m).card) :
    indices m (order g m i) = Recovery.Letter.Restart.Symmetry.digit g.1 m (indices m i) := by
  rw [order,Equiv.trans_apply,Equiv.apply_symm_apply]
  rfl

theorem word (hU : Symmetry.Spatial.Strong β θ U) (g : Group3) (w : Word A m) :
    Paired θ g (Precision.Chart.Child.word ℓ D hu hp θ U w)
      (Precision.Chart.Child.word ℓ D hu hp θ U (carryWord β g m w)) := by
  let e := (indices m).toEmbedding
  let Y := layout ℓ D hu e
  let R := registered Y (scale F ℓ).val
  have hh : Turn.Matches g (order g m) R R := by
    refine ⟨fun _ => rfl,fun i => ?_⟩
    change (scale F ℓ).val • Report.center (indices m (order g m i)) =
      point_linear g.1 ((scale F ℓ).val • Report.center (indices m i))
    rw [order_eq,center_digit,map_smul]
  have hv (i : Fin (box m).card) :
      carryWord β g m w (indices m (order g m i)) = β g (w (indices m i)) := by
    rw [order_eq]
    exact congrArg (fun t => β g (w t)) ((Recovery.Letter.Restart.Symmetry.digit g.1 m).symm_apply_apply _)
  refine pair Y (scale F ℓ).val hp hu hh
    (V := fun i => U (w (indices m i)))
    (W := fun i => U (carryWord β g m w (indices m i))) (fun i => ?_)
  rw [hv]
  exact Affine.rotate_letter hU g _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed
end
