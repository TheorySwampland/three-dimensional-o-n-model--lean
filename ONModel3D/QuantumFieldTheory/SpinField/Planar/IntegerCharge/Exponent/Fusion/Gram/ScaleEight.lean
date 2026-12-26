module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Gram.Setup
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Gram.Scale
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Gram.Upper
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Gram.Lower
import Mathlib.Tactic.Ring

/-! In the upper exchange the extra dipole gives ten magnetic
factors. The lower estimate has eight factors in each term. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Gram

open NonGaussian Scaling.Collision QFTInfra.Foundation

variable {ν : State}

theorem read_up (hν : IsFreeBoundaryState betaChi ν) (z : UnitFn) (k : ℕ)
    (P Q T U : Point 2 × Point 2) : Up (read ν z k) P Q T U := by
  have h := site_up hν (tag k P) (tag k Q) (tag k T) (tag k U)
  simp only [Up,tag] at h
  simp only [Up,b_read,g_read,f_read,j_read,tag]
  convert mul_le_mul_of_nonneg_left h (pow_nonneg (z (Sample.step k)).property.le 10)
    using 1 <;> ring

theorem read_down (hν : IsFreeBoundaryState betaChi ν) (z : UnitFn) (k : ℕ)
    (P Q T U : Point 2 × Point 2) : Down (read ν z k) P Q T U := by
  have h := site_down hν (tag k P) (tag k Q) (tag k T) (tag k U)
  simp only [Down,tag] at h
  simp only [Down,b_read,g_read,f_read,j_read,tag]
  convert mul_le_mul_of_nonneg_left h (pow_nonneg (z (Sample.step k)).property.le 8)
    using 1 <;> ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Gram
