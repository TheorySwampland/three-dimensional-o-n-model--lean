module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Cut

/-!
# Loss on an exterior wall after deleting a central cube

The reference law is the uncut lattice state. The exceptional
probability measures the possible excess of the punctured law.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

namespace Gap

open Construction
open QFTInfra.Lattice.MaximalCorrelation (translate)

variable {ν q : ProbabilityMeasure (SpinConfiguration 2)} {t s L : ℕ}
    {X H : Observable} {C a p : ℝ}

def TailControl (ν : ProbabilityMeasure (SpinConfiguration 2)) (a : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ t : ℕ in atTop, ∀ s : ℕ, 512 * t ≤ s →
    ∃ q, ExteriorWallBound ν q 0 t C ∧ WallLoss ν q s C (C * ((t : ℝ) / s) ^ a)

end Gap

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed
end
