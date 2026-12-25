module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Drop.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Qualification.Drop.Curvature
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The slab difference is a positive definite kernel on the
transverse plane. Its total over a translated family decreases in the
separation. Its variation between two sites gains an extra inverse
power of the separation by taking a transfer difference of the
reflected norm of their spin difference. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Qualification

open MeasureTheory ProbabilityTheory Threshold
open Critical (spinSignal spinSignal_local)
open QFTInfra.LatticeMaximalCorrelation (Normal IsLocalL2)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {x y : Site} {t s : ℕ}

def planeValue (ν : ProbabilityMeasure (SpinConfiguration 2)) (t : ℕ) (x : Site) : ℝ :=
  twoPoint ν (x + Pi.single 0 (t : ℤ))

def planeDiff (ν : ProbabilityMeasure (SpinConfiguration 2)) (t r : ℕ) (x : Site) : ℝ :=
  planeValue ν t x - planeValue ν (t+r) x

@[simp] theorem planeValue_zero (ν : ProbabilityMeasure (SpinConfiguration 2)) (t : ℕ) :
    planeValue ν t 0 = axial ν t := by rw [planeValue, zero_add, axial]

theorem pair_plane (hν : IsFreeBoundaryState betaChi ν) (hy : y 0 = 0)
    (x : Site) (d j : ℕ) :
    (Normal.axis 0).pair ν.toMeasure (-(d : ℤ)) (spinSignal 0 x) (spinSignal 0 y) j =
      planeValue ν (d+j) (x-y) :=
  Critical.Drop.pair_plane (regular hν) hy x d j

theorem plane_variation (hν : IsFreeBoundaryState betaChi ν)
    (hx : x 0 = 0) (d t r : ℕ) :
    axial ν (d+t) - axial ν (d+t+r) - planeDiff ν (d+t) r x ≤
      (r : ℝ) / (2 * t + 1) * (axial ν d - planeValue ν d x) :=
  Critical.Drop.plane_variation (regular hν) hx d t r

/-- No monotonicity of an individual off-axis difference is needed.
Apply convexity to the entire window before expanding its pairing. -/
theorem plane_sum_drop (hν : IsFreeBoundaryState betaChi ν) {ι : Type} [Fintype ι]
    (z : ι → Site) (hz : ∀ i, z i 0 = 0) (hst : s ≤ t) (r : ℕ) :
    (∑ i, ∑ j, planeDiff ν t r (z i - z j)) ≤
      ∑ i, ∑ j, planeDiff ν s r (z i - z j) :=
  Critical.Drop.plane_sum_drop (regular hν) z hz hst r

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Qualification
end
