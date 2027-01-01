module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Magnet.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Magnet.Path
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Unit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Mass.Axis

/-! The centered pair of true spin coordinates has exactly unit mean at the actual short mesh. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Magnet

open Critical MeasureTheory NonGaussian
open Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.WallGate.Door (predict predict_depends predict_continuous)
open Equator.Window.Ramp.Budget.Plan.Scale (State leg leg_pos Growth)
open Selection.Observation.Estimate
open Magnetic.Word.Cube (Good)
open scoped Classical Topology
variable {ν : State} {M C B α b K U : ℝ} {r N s l d k : ℕ} {X Y : Observable}

open Survey (axis)
open StatisticalMechanics (shift)
open Real
open Meet.Marker (Second word)
open Meet.Calibration (Ratio)
variable {x : Site} {D : ℕ} {η u : ℝ} {F G : Observable}

open Equator.Rigid (axialUnit axialUnit_exact)
open StatisticalMechanics.PhaseDiagram
open NonGaussian.Threshold (betaChi_pos)
open Critical.Interaction

theorem axial (hν : IsFreeBoundaryState betaChi ν) (a : Spacing) (D : ℕ) :
    let Z := (axialUnit hν a).val
    pair ν (Z • Single.spin 0)
      (Z • spinAt (axis (meshRadius a) - axis D) 0) D = 1 := by
  let Z := (axialUnit hν a).val
  have hr : Critical.Drop.Regular ν := by
    rw [StatisticalMechanics.free_unique hν (XY.freeState_free betaChi_pos.le)]
    exact Thermal.free_regular ⟨betaChi_pos,le_rfl⟩
  have hx (n : ℕ) : (∫ σ, (σ 0).val 0 * (σ (axis n)).val 0 ∂ν.toMeasure) =
      Drop.axial ν n / 2 := by
    simpa only [axis,sub_zero,hr.axial_eq,show ((2 : ℕ+) : ℝ) = 2 by norm_num] using
      hr.symmetric.coordinate_pair hr.reflection.stationary 0 0 (axis n)
  have he : axis D + (axis (meshRadius a) - axis D) = axis (meshRadius a) := by abel
  change pair ν (Z • Single.spin 0) (Z • spinAt _ 0) D = 1
  simp only [pair,Single.spin,spinAt,Pi.smul_apply,smul_eq_mul,StatisticalMechanics.shift,he,
    mul_mul_mul_comm Z _ Z,integral_const_mul,← pow_two]
  exact (congrArg (Z^2 * ·) (hx (meshRadius a))).trans (axialUnit_exact hν a)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Magnet
end
