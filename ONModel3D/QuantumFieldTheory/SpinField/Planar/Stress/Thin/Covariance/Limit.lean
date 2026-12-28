module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Covariance.Sample

/-! # A single covariance density for each weak limit of the pin readings -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin.Covariance

open Critical Filter MeasureTheory QFTInfra.Foundation
open OrderedPhase OrderedPhase.Rotation
open scoped Topology

open NonGaussian StatisticalMechanics

def unit : SpinSpace 1 := EuclideanSpace.single 0 1

theorem unit_test (f : RealTest) : directionTest unit f = componentTest 0 f := rfl

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {s q : ℕ → ℕ}
  {B : ℝ} {μ : FieldLaw 1}

/-- Only the second-moment part of the row limit is used here.
Nonnegativity and the inverse-distance majorant pass to its density. -/
theorem density (hν : IsFreeBoundaryState betaChi ν) (hq : Tendsto q atTop atTop)
    (hl : Law.Limit ν s q μ) (hB : 0 ≤ B)
    (hb : ∀ n i, |D ν (s n) i| ≤ B / (1 + ‖i‖))
    (hp : ∀ n i, 0 ≤ D ν (s n) i) :
    ∃ C : Point 2 → ℝ, LocallyIntegrable C volume ∧
      (∀ᵐ z ∂volume, 0 ≤ C z ∧ ‖C z‖ ≤ B / ‖z‖) ∧ Represents μ unit C := by
  obtain ⟨k,C,hk,hC,hc,h⟩ :=
    row_pair (K := fun n => D ν (s n)) hB
      (by simpa only [dist_zero_right] using hb) hp (meshScale_grows hq)
  refine ⟨C, hC, hc, ?_⟩
  intro f g hf hg
  simp only [unit_test]
  refine tendsto_nhds_unique_of_eventuallyEq ((hl.pair f g hf hg).comp hk.tendsto_atTop)
    (h f g hf hg) ?_
  filter_upwards [(hq.comp hk.tendsto_atTop).eventually (discrete hν f g hf hg)] with j hj
  exact hj (s (k j))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin.Covariance
end
