module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Drop.Plane
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Qualification.Drop.Pair
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Two scales for a positive-gap difference. The short-scale difference
decays quadratically in the transverse separation. At the long scale a
fixed transverse square incurs a small variation relative to g(r). -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Qualification

open MeasureTheory Threshold

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {x : Site} {r b q H m : ℕ}

/-- Remove both signs using the magnetic reflection order. -/
theorem transverse_signed (hν : IsFreeBoundaryState betaChi ν) (hrb : r ≤ b)
    {i j : Fin 3} (hij : i ≠ j) (hj : x j = 0) {d : ℤ}
    (hi : 4*b + 2*d.natAbs ≤ (x i).natAbs) :
    |twoPoint ν x - twoPoint ν (x + Pi.single j d)| ≤
      (d.natAbs : ℝ)^2 / ((b : ℝ) + 1)^2 * axial ν r :=
  Critical.Drop.transverse_signed (regular hν) hrb hij hj hi

theorem short_difference_le (hν : IsFreeBoundaryState betaChi ν) (hx : x 0 = 0)
    (r : ℕ) : planeDiff ν r r x ≤ axial ν r :=
  Critical.Drop.short_difference_le (regular hν) hx r

theorem short_difference_far (hν : IsFreeBoundaryState betaChi ν) (hr : 0 < r)
    (hq : 0 < q) (hx : x 0 = 0) {i : Fin 3} (hi : i ≠ 0)
    (hfar : 16*r*q ≤ (x i).natAbs) :
    planeDiff ν r r x ≤ 5 / (q : ℝ)^2 * axial ν r :=
  Critical.Drop.short_difference_far (regular hν) hr hq hx hi hfar

/-- Bound the variation of the plane value by changing its two
transverse coordinates one at a time. -/
theorem plane_deviation (hν : IsFreeBoundaryState betaChi ν) (hrb : r ≤ b)
    (hH : H ≤ b) (hx : x 0 = 0) (hx₁ : (x 1).natAbs ≤ H) (hx₂ : (x 2).natAbs ≤ H) :
    axial ν (8*b) - planeValue ν (8*b) x ≤
      2 * ((H : ℝ)^2 / ((b : ℝ) + 1)^2) * axial ν r :=
  Critical.Drop.plane_deviation (regular hν) hrb hH hx hx₁ hx₂

/-- Scale t = 256 m^7 r and transverse displacement at most 16 m^6 r
in each coordinate. Taking a transfer difference gives an additional
m^(-7) after the quadratic transverse estimate. -/
theorem long_difference (hν : IsFreeBoundaryState betaChi ν) (hr : 0 < r)
    (hm : 0 < m) (hx : x 0 = 0)
    (hx₁ : (x 1).natAbs ≤ 16*r*m^6) (hx₂ : (x 2).natAbs ≤ 16*r*m^6) :
    axial ν (256*r*m^7) - axial ν (256*r*m^7 + r) ≤
      planeDiff ν (256*r*m^7) r x + 2 / (m : ℝ)^8 * axial ν r :=
  Critical.Drop.long_difference (regular hν) hr hm hx hx₁ hx₂

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Qualification
