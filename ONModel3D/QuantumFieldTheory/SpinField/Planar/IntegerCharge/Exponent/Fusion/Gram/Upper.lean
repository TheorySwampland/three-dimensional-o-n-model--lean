module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Gram.Setup
import Mathlib.Tactic.Abel

/-! The second leg of the first positive pair can exchange with
three labelled negative legs. Repeated sites retain their multiplicity. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Gram

open NonGaussian Scaling.Collision
open Bridge.Arm (labels_cons labels_nil legSum_cons legSum_nil)

variable {ν : State}

theorem site_up (hν : IsFreeBoundaryState betaChi ν) (P Q T U : Site × Site) :
    Up (lattice ν) P Q T U := by
  simp only [Up, b, g, f, j, lattice_eq, labels_cons, labels_nil, mul_one]
  refine (Dipole.corr_leg hν _ _ P.2 [Q.1,Q.2] [T.2,U.1,U.2] ?_).trans_eq ?_
  · simp only [labels_cons, labels_nil, mul_one]
    apply Additive.ofMul.injective
    simp only [ofMul_div, ofMul_mul]
    abel
  rw [legSum_cons, legSum_cons, legSum_cons, legSum_nil, add_zero, ← add_assoc]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_ <;>
    rw [mul_comm] <;> congr 2 <;> apply Additive.ofMul.injective <;>
      simp only [ofMul_div, ofMul_mul] <;> abel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Gram
