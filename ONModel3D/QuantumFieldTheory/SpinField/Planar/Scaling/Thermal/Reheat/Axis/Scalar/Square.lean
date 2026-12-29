module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Contact
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Radial
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.WordBound
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Atom.Wick
import Mathlib.Tactic.FinCases

/-! The magnetic pair and its transverse reflection have four
distinct points. The four-point reading is therefore nonnegative. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar

open Critical QFTInfra.Foundation
open NonGaussian.Harmonic.Pair (axisPoint)

theorem square_nonnegative {S : LatticeFamily} {Q : FieldLaw 2}
    (hS : IsRawField S) (hQ : Q ∈ family S) (r : ℝ) (hr : 0 < r)
    (y : Point 2) (j : Fin 3) (hy : 0 < |y j|) (hj : axisPoint r j = 0) :
    0 ≤ square Q r y j := by
  let d : Point 2 := Pi.single j (y j)
  let X : Config 2 4 := ![0, axisPoint r, d, axisPoint r + d]
  have hj0 : j ≠ 0 := by
    intro h
    subst j
    exact hr.ne' (by simpa [axisPoint] using hj)
  have hd0 : d 0 = 0 := by simp [d, Ne.symm hj0]
  have hdj : d j = y j := by simp [d]
  have ha0 : axisPoint r 0 = r := by simp [axisPoint]
  have hy0 : y j ≠ 0 := abs_pos.mp hy
  have hi : Function.Injective X := by
    intro a b hab
    have hzero := congrArg (fun x : Point 2 => x 0) hab
    have htransverse := congrArg (fun x : Point 2 => x j) hab
    fin_cases a <;> fin_cases b <;>
      simp [X, hd0, hdj, ha0, hj, hy0, Ne.symm hy0, hr.ne', hr.ne] at hzero htransverse ⊢
  obtain ⟨_, _, hreconstruct⟩ := family_reconstructs hS hQ
  obtain ⟨_, hanalytic, _⟩ := FirstZero.Ball.exists_analytic hreconstruct
  have hkernel := Equator.Magnetic.represents hreconstruct.1 hanalytic
  change 0 ≤ Equator.Magnetic.kernel Q 4 (fun _ => 0) X
  exact Crossing.Atom.kernel_nonneg hreconstruct.1 hkernel (wordBound hS hQ) _ X hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar
