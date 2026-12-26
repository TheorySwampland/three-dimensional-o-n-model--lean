module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Heat.Truncation
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Heat.Drift

/-! Expected squared speed is bounded by twice the expected cost. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Heat

open MeasureTheory ProbabilityTheory Set Transport

variable {ι : Type} [Fintype ι] {σ L : ℝ} {c : ℝ → ℝ}
local notation "E" => (ι → ℝ)
local notation "P" => ((ι → ℝ) × (ι → ℝ))
variable {π : Measure ((ι → ℝ) × (ι → ℝ))} [IsProbabilityMeasure π]

theorem integrable_speed (hc : RegularCost c L) (π : Measure P) [IsProbabilityMeasure π]
    (i : ι) : Integrable (fun u => speed c u i) π :=
  Integrable.of_bound (((continuous_apply i).comp hc.continuous_speed).aestronglyMeasurable)
    L (ae_of_all _ fun _ => hc.bound _)

theorem integrable_speed_sq (hc : RegularCost c L) (π : Measure P) [IsProbabilityMeasure π]
    (i : ι) : Integrable (fun u => (speed c u i)^2) π := by
  have hi := integrable_speed hc π i
  simp only [sq]
  exact hi.mul_bdd (c := L) hi.aestronglyMeasurable (ae_of_all _ fun _ => hc.bound _)

theorem integral_speed_sq_le (hc : RegularCost c L) (hi : Integrable id π) :
    (∫ u, ∑ i, (speed c u i)^2 ∂π) ≤ 2 * ∫ u, cost c u ∂π := by
  rw [← integral_const_mul]
  exact integral_mono (integrable_finsetSum _ fun i _ => integrable_speed_sq hc π i)
    ((integrable_cost hc hi).const_mul _) hc.speed_sq_le

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Heat
end
