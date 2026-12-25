module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Drop.Difference
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Qualification.Drop.Grid
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Combine transverse averaging and transfer convexity. The resulting
m^(-8) bound is summable over blocks with O(m^7) steps. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Qualification

open MeasureTheory Threshold

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {r m : ℕ}

/-- Tested against the plane grid, the variation costs two units
and the mean costs 59, each measured in g(r)/m^8. -/
theorem long_axial_difference (hν : IsFreeBoundaryState betaChi ν)
    (hr : 0 < r) (hm : 0 < m) :
    axial ν (256*r*m^7) - axial ν (256*r*m^7+r) ≤ 61 / (m : ℝ)^8 * axial ν r :=
  Critical.Drop.long_axial_difference (regular hν) hr hm

theorem axial_block (hν : IsFreeBoundaryState betaChi ν) (t r n : ℕ) :
    axial ν t - axial ν (t+n*r) ≤ (n : ℝ) * (axial ν t - axial ν (t+r)) :=
  Critical.Drop.axial_block (regular hν) t r n

/-- Doubling m uses exactly 256(2^7-1)m^7 increments of length r. -/
theorem axial_doubling (hν : IsFreeBoundaryState betaChi ν) (hr : 0 < r) (hm : 0 < m) :
    axial ν (256*r*m^7) - axial ν (256*r*(2*m)^7) ≤
      2000000 / (m : ℝ) * axial ν r :=
  Critical.Drop.axial_doubling (regular hν) hr hm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Qualification
