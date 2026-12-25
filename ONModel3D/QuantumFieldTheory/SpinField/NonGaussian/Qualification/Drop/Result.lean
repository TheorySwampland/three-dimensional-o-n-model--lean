module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Drop.Result
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Qualification.Drop.Difference
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.LayerMixing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform fixed-multiple decay on the magnetic axis. The dyadic
summation uses mixing to discard the last scale. No assumption on the
ratio of the box sum to the axial value is made at any scale. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Qualification

open Filter MeasureTheory Threshold
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {r m : ℕ}

theorem axial_tail (hν : IsFreeBoundaryState betaChi ν) (hr : 0 < r) (hm : 0 < m)
    (n : ℕ) :
    axial ν (256*r*m^7) ≤ 4000000 / (m : ℝ) * axial ν r +
      axial ν (256*r*(2^n*m)^7) :=
  Critical.Drop.axial_tail (regular hν) hr hm n

theorem axial_tendsto_zero (hν : IsFreeBoundaryState betaChi ν) :
    Tendsto (axial ν) atTop (𝓝 0) :=
  Critical.Drop.axial_tendsto_zero (regular hν)

/-- A uniform power gain relative to the actual value g(r). -/
theorem axial_power_gain (hν : IsFreeBoundaryState betaChi ν) (hr : 0 < r) (hm : 0 < m) :
    axial ν (256*r*m^7) ≤ 4000000 / (m : ℝ) * axial ν r :=
  Critical.Drop.axial_power_gain (regular hν) hr hm

/-- One multiplier works for every positive integer radius, including
those without any prescribed shell increment. -/
theorem fixed_axial_drop (hν : IsFreeBoundaryState betaChi ν) {A : ℝ} (hA : 0 < A) :
    ∃ B : ℕ, 0 < B ∧ ∀ r : ℕ, 0 < r → A * axial ν (B*r) ≤ axial ν r :=
  Critical.Drop.fixed_axial_drop (regular hν) hA

/-- The drop required in the two-window argument for the reverse
comparison, simultaneously on all the dyadic scales. -/
theorem residence_drop (hν : IsFreeBoundaryState betaChi ν) :
    ∃ B : ℕ, 0 < B ∧ ∀ i : ℕ, 8 * axial ν (B*(5*2^i)) ≤ axial ν (5*2^i) :=
  Critical.Drop.residence_drop (regular hν)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Qualification
