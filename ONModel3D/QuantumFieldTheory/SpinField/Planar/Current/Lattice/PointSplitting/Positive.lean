module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.PointSplitting.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Log

/-!
# Signs of the two readings which normalize a pair

The two-point function is positive at every site. The axial measurement
of the current has a positive limit, so it is eventually positive.
-/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.PointSplitting

open Critical NonGaussian Filter MeasureTheory
open Critical.Interaction hiding radius

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {K : Kernel 2} {Δ C B : ℝ} {G : Mixed}

theorem coefficient_pos (hB : SpinPairMeasurement ν K Δ C B G) : 0 < C := by
  have hb := hB.positive
  rw [hB.coefficient, currentCoefficient]
  positivity

theorem axial_pos (hB : SpinPairMeasurement ν K Δ C B G) :
    ∀ᶠ n in atTop, 0 < axialCoefficient ν 0 n :=
  (hB.axial 0).eventually_const_lt (coefficient_pos hB)

theorem signs (hν : IsFreeBoundaryState betaChi ν) (hB : SpinPairMeasurement ν K Δ C B G) :
    (∀ ξ : Site, ξ ≠ 0 → 0 < twoPoint ν ξ) ∧ ∀ᶠ n in atTop, 0 < axialCoefficient ν 0 n :=
  ⟨fun ξ _ => Threshold.twoPoint_pos hν ξ, axial_pos hB⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.PointSplitting
end
