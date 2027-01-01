module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Disjoint

/-! Choose the second spin at precisely the reference displacement from the translated first spin, in either coordinate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange

open Critical MeasureTheory NonGaussian
open Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.WallGate.Door (predict predict_depends predict_continuous)
open Equator.Window.Ramp.Budget.Plan.Scale (State)
open Equator.Rigid (axialUnit axialUnit_exact)
open Magnetic.Word.Cube (Good)
open TreeJet.Replace (relocate)
open Survey (axis)
open Magnet (continuous_spinAt spinAt_local)
open Real
open StatisticalMechanics.PhaseDiagram
open NonGaussian.Threshold (betaChi_pos)
open Critical.Interaction
open scoped Classical Topology

variable {ν : State} {hν : IsFreeBoundaryState betaChi ν} {C B η : ℝ}
    {x y : Site} {r n : ℕ} {F G X Y : Observable} {q : Spacing}

def offset (q : Spacing) (x y : Site) := x + (axis (meshRadius q) - y)

theorem normalized (hν : IsFreeBoundaryState betaChi ν) (x y : Site) (q : Spacing) (i : Fin 2) :
    let Z := (axialUnit hν q).val
    product ν x y (Z • Magnet.spinAt 0 i) (Z • Magnet.spinAt (offset q x y) i) = 1 := by
  let Z := (axialUnit hν q).val
  have hr : Critical.Drop.Regular ν := by
    rw [StatisticalMechanics.free_unique hν (XY.freeState_free betaChi_pos.le)]
    exact Thermal.free_regular ⟨betaChi_pos,le_rfl⟩
  have hs : y + offset q x y - x = axis (meshRadius q) := by unfold offset; abel
  have hx : (∫ σ, (σ x).val i * (σ (y + offset q x y)).val i ∂ν.toMeasure) =
      Drop.axial ν (meshRadius q) / 2 := by
    simpa only [hs,axis,hr.axial_eq,show ((2 : ℕ+) : ℝ) = 2 by norm_num] using
      hr.symmetric.coordinate_pair hr.reflection.stationary i x (y + offset q x y)
  change product ν x y (Z • Magnet.spinAt _ i) (Z • Magnet.spinAt _ i) = 1
  simp only [product,relocate,Function.comp_apply,Magnet.spinAt,Pi.smul_apply,smul_eq_mul,
    StatisticalMechanics.shift,add_zero,mul_mul_mul_comm Z _ Z,integral_const_mul,← pow_two]
  exact (congrArg (Z^2 * ·) hx).trans (axialUnit_exact hν q)

theorem point (Z : ℝ) (i : Fin 2) (hx : x ∈ box n) :
    Continuous (Z • Magnet.spinAt x i) ∧ DependsOn (Z • Magnet.spinAt x i) (box n : Set Site) :=
  ⟨continuous_const.smul (continuous_spinAt x i),fun _ _ he =>
    congrArg (Z * ·) (spinAt_local hx i he)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange
end
