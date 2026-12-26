module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Floor.Setup
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole.Exchange.Result
import Mathlib.Tactic.Abel

/-! The two orientations of the dipole move one positive label onto
the other, giving a double insertion at either endpoint. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Floor

open NonGaussian Scaling.Collision
open StatisticalMechanics.PhaseDiagram.XY (evaluation)
open NonGaussian.Dipole (corr corr_dipole corr_ginibre)

theorem combine {ν : State} (hν : IsFreeBoundaryState betaChi ν) (a b c d : Site) :
    twoPoint ν (c-a) * Bridge.fourPoint ν a c b d ≤
      (Bridge.fourPoint ν a a b d + Bridge.fourPoint ν c c b d) / 2 := by
  have he (u v : Site) : Bridge.fourPoint ν u v b d =
      corr ν (evaluation u * evaluation v / (evaluation b * evaluation d)) := rfl
  rw [← corr_dipole hν c a, he, he, he, mul_comm, le_div_iff₀' zero_lt_two, ← mul_assoc, add_comm]
  refine (corr_ginibre hν _ _).trans_eq ?_
  congr 2 <;> apply Additive.ofMul.injective <;> simp only [ofMul_div, ofMul_mul] <;> abel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Floor
