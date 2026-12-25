module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Drop.Curvature
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Kernel.Position
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Log
public import MaximalCorrelation.Curvature
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Pointwise curvature at a positive gap. Apply a reflected pairing to
two spins, leaving at least b steps for each self-pairing. The estimate
is relative to the axial correlation at b, even when the ordinary
box average is much larger. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Qualification

open MeasureTheory Threshold
open Critical (spinSignal spinSignal_local)
open QFTInfra.LatticeMaximalCorrelation (Normal axisReflection)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {x : Site} {r b t : ℕ}

theorem magnetic_order (hν : IsFreeBoundaryState betaChi ν) :
    Charge.HasMirrorOrder (twoPoint ν) := by
  rw [← show Charge.harmonic ν 1 = twoPoint ν from funext (Charge.harmonic_one ν)]
  exact Charge.harmonic_mirrorOrder betaChi_pos.le hν (.inl rfl)

theorem regular (hν : IsFreeBoundaryState betaChi ν) : Critical.Drop.Regular ν :=
  ⟨(reflected hν).1,(reflected hν).2.1,twoPoint_nonneg hν⟩

/-- Second difference with an arbitrary span along an axial or diagonal
normal. The lag b and the span t can be chosen independently. -/
theorem axial_curvature (hν : IsFreeBoundaryState betaChi ν) (hrb : r ≤ b)
    (n : Normal) (hx : 4 * (b : ℤ) ≤ n.ht x) (t : ℕ) :
    |twoPoint ν x - 2 * twoPoint ν (x + (t : ℤ) • n.v) +
      twoPoint ν (x + ((2*t : ℕ) : ℤ) • n.v)| ≤
      (t : ℝ)^2 / ((b : ℝ) + 1)^2 * axial ν r :=
  Critical.Drop.axial_curvature (regular hν) hrb n hx t

theorem centered_curvature (hν : IsFreeBoundaryState betaChi ν) (hrb : r ≤ b)
    (n : Normal) (hx : 4 * (b : ℤ) + 2 * t ≤ n.ht x) :
    |twoPoint ν (x - (t : ℤ) • n.v) - 2 * twoPoint ν x +
      twoPoint ν (x + (t : ℤ) • n.v)| ≤
      (t : ℝ)^2 / ((b : ℝ) + 1)^2 * axial ν r :=
  Critical.Drop.centered_curvature (regular hν) hrb n hx

/-- Evenness at a coordinate plane. -/
theorem transverse_even (hν : IsFreeBoundaryState betaChi ν) {j : Fin 3}
    (hx : x j = 0) (d : ℤ) :
    twoPoint ν (x - Pi.single j d) = twoPoint ν (x + Pi.single j d) :=
  Critical.Drop.transverse_even (regular hν) hx d

/-- Subtract the diagonal second difference from the longitudinal one.
Since the transverse coordinate of the central site vanishes, reflection
turns the result into twice the desired tangential difference. -/
theorem transverse_curvature (hν : IsFreeBoundaryState betaChi ν) (hrb : r ≤ b)
    {i j : Fin 3} (hij : i ≠ j) (hj : x j = 0)
    (hi : 4 * (b : ℤ) + 2 * t ≤ x i) :
    |twoPoint ν x - twoPoint ν (x + Pi.single j (t : ℤ))| ≤
      (t : ℝ)^2 / ((b : ℝ) + 1)^2 * axial ν r :=
  Critical.Drop.transverse_curvature (regular hν) hrb hij hj hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Qualification
