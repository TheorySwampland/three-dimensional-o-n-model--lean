module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Response.Action
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Dyadic

/-! The bound on the energy fluctuations in a homogeneous field,
uniform-phase-diagram/arm/thermal.md, equation (1), on dyadic tori. The
constant is common to a compact interval of inverse temperatures. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Temperature

open MeasureTheory LeeYang PhaseDiagram Response

/-- The variance of the sum of all bonds is at most `h^(-2/3)` per site. -/
def EnergyVariance (N : ℕ+) (a b : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ β ∈ Set.Icc a b, ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ (k : ℕ) (e : Fin N),
    covariance (tilt β (dyadicProjection k) e h) (torusEnergy (dyadicProjection k))
        (torusEnergy (dyadicProjection k)) ≤
      C * h^(-(2/3):ℝ) * Fintype.card (DyadicTorus k)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Temperature
end
