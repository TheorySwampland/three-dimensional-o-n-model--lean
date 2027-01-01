module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Holder
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Slab
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Interpolation
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-! A real three-point pairing for a time-zero measurement.
Reflecting all three factors interchanges the two source legs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward

open Critical MeasureTheory Filter
open NonGaussian (betaChi)
open QFTInfra.Foundation (Point)
open Planar.Recovery.Plane (space project recordSpace)
open Planar.Recovery.Strong.Magnetic (info info_mono)
open Selection.Letter.Packet.Field.Plane (zeroMirror zeroMirror_twice)
open Selection.Letter.Packet.Field.Plane.Projection (pull pull_read)
open scoped Topology ENNReal RealInnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {Q : FieldLaw 2} {Δ r : ℝ}
    {hr : MeasurePreserving zeroMirror Q.toMeasure Q.toMeasure}

def supported (Q : FieldLaw 2) (r : ℝ) := lpMeas ℝ ℝ (Planar.Recovery.Strong.Magnetic.info (above (2*r))) 4 Q.toMeasure

def central (r : ℝ) := above (-r) ∩ below r

def joint (hr : MeasurePreserving zeroMirror Q.toMeasure Q.toMeasure)
    (x y : Fourth Q) := multiply Q x (reflect hr y)

theorem joint_ae (hr : MeasurePreserving zeroMirror Q.toMeasure Q.toMeasure) (x y : Fourth Q) :
    ⇑(joint hr x y) =ᵐ[Q.toMeasure] fun ω => x ω * y (zeroMirror ω) :=
  (multiply_ae _ _).trans (EventuallyEq.rfl.mul (reflect_ae hr y))

theorem joint_flip (hr : MeasurePreserving zeroMirror Q.toMeasure Q.toMeasure) (x y : Fourth Q) :
    pull hr (joint hr x y) = joint hr y x := by
  apply Lp.ext
  refine ((Lp.coeFn_compMeasurePreserving _ hr).trans
    (hr.quasiMeasurePreserving.ae_eq_comp (joint_ae hr x y))).trans ?_
  refine EventuallyEq.trans ?_ (joint_ae hr y x).symm
  exact .of_forall fun ω => by simp only [Function.comp_apply,zeroMirror_twice,mul_comm]

def mixed (hr : MeasurePreserving zeroMirror Q.toMeasure Q.toMeasure)
    (x y : Fourth Q) := (1/2:ℝ) • (joint hr x y + joint hr y x)

theorem mixed_self (hr : MeasurePreserving zeroMirror Q.toMeasure Q.toMeasure)
    (x : Fourth Q) : mixed hr x x = joint hr x x := by
  rw [mixed,← two_smul ℝ,smul_smul,one_div,inv_mul_cancel₀ (by norm_num : (2:ℝ) ≠ 0),one_smul]

theorem mixed_symm (hr : MeasurePreserving zeroMirror Q.toMeasure Q.toMeasure)
    (x y : Fourth Q) : mixed hr x y = mixed hr y x := by
  rw [mixed,mixed,add_comm]

theorem mixed_split (hr : MeasurePreserving zeroMirror Q.toMeasure Q.toMeasure)
    (x y u v : Fourth Q) :
    mixed hr x y - mixed hr u v = mixed hr (x-u) y + mixed hr u (y-v) := by
  simp only [mixed,joint,map_sub,_root_.sub_apply,smul_add,smul_sub]
  abel

theorem mixed_inner (hr : MeasurePreserving zeroMirror Q.toMeasure Q.toMeasure)
    (Z : Lp ℝ 2 Q.toMeasure) (x y : Fourth Q) :
    ⟪Z,mixed hr x y⟫ = (⟪Z,joint hr x y⟫ + ⟪pull hr Z,joint hr x y⟫)/2 := by
  have hh := (pull hr).inner_map_map Z (joint hr y x)
  rw [joint_flip] at hh
  rw [mixed,real_inner_smul_right,inner_add_right,hh]
  ring

theorem joint_inner (hr : MeasurePreserving zeroMirror Q.toMeasure Q.toMeasure)
    (Z x y : Fourth Q) :
    ⟪lower Q Z,joint hr x y⟫ = ⟪lower Q x,multiply Q Z (reflect hr y)⟫ := by
  rw [L2.inner_def,L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [lower_ae Z,lower_ae x,multiply_ae x (reflect hr y),multiply_ae Z (reflect hr y)]
    with ω h₁ h₂ h₃ h₄
  unfold joint
  rw [Real.inner_apply,Real.inner_apply,h₁,h₂,h₃,h₄]
  ring

theorem lower_reflect (hr : MeasurePreserving zeroMirror Q.toMeasure Q.toMeasure)
    (Z : Fourth Q) : lower Q (reflect hr Z) = pull hr (lower Q Z) := by
  apply Lp.ext
  exact ((lower_ae _).trans (reflect_ae hr Z)).trans
    (((Lp.coeFn_compMeasurePreserving _ hr).trans
      (hr.quasiMeasurePreserving.ae_eq_comp (lower_ae Z))).symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward
end
