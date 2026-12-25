module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Endpoint.Lower
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Endpoint.Combine
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Endpoint.CriticalCut
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Endpoint.Face
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Endpoint.Fold

/-! A lower bound on the upper growth exponent of the susceptibility.
This is the part of os/reflection.md (7) needed for the dimension bound. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling

open Filter MeasureTheory NonGaussian Endpoint

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

/-- Combine the finite comparison on each face with the partial-radius
Simon inequality at the free susceptibility threshold. -/
theorem fold_bound (hν : IsFreeBoundaryState betaChi ν) : FoldBound ν :=
  foldBound_of_cut hν cutBound (faceBound_of_comparison hν Fold.comparison)

/-- The dyadic susceptibility cannot eventually grow more slowly than
any fixed power strictly below three halves. -/
theorem frequently_lower (hν : IsFreeBoundaryState betaChi ν) (q : ℝ) (hq : q < 3 / 2) :
    ∃ᶠ n : ℕ in atTop, q * (n : ℝ) ≤ Budget.dyadicLog (boxSum ν) n :=
  frequently_lower_of_fold hν (fold_bound hν) hq

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling
