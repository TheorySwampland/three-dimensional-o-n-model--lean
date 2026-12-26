module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Gram.Setup
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Gram.Exchange
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Gram.Scale

/-! Each term of the exchange inequality carries eight magnetic units.
Removing a leg instead pairs it with one partner, preserving six units. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Gram

open Scaling.Collision NonGaussian QFTInfra.Foundation

variable {ν : State}

private theorem units (a x y : ℝ) (p q : ℕ) :
    a^p * x * (a^q * y) = a^(p+q) * (x*y) := by
  rw [pow_add, mul_mul_mul_comm]

theorem read_rearrange (hν : IsFreeBoundaryState betaChi ν) (z : UnitFn) (k : ℕ)
    (P : Point 2 × Point 2) (s : Point 2) (Q : Point 2 × Point 2) (t : Point 2) :
    Rearrange (read ν z k) P s Q t := by
  simp only [Rearrange, j_read, g_read, f_read, units, Nat.reduceAdd, ← mul_add]
  exact mul_le_mul_of_nonneg_left
    (site_rearrange hν (tag k P) (Quad.site k s) (tag k Q) (Quad.site k t))
    (pow_nonneg (z (Sample.step k)).property.le 8)

theorem read_remove (hν : IsFreeBoundaryState betaChi ν) (z : UnitFn) (k : ℕ)
    (P : Point 2 × Point 2) (s : Point 2) (Q : Point 2 × Point 2) (t : Point 2) :
    Remove (read ν z k) P s Q t := by
  simp only [Remove, j_read, g_read, f_read, units, Nat.reduceAdd, ← mul_add]
  exact mul_le_mul_of_nonneg_left
    (site_remove hν (tag k P) (Quad.site k s) (tag k Q) (Quad.site k t))
    (pow_nonneg (z (Sample.step k)).property.le 6)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Gram
