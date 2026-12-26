module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Replica.Marginal

/-! The observed velocity paired with the tangent direction at the original
table, as in `centerstep/transfer.md`. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Replica

open MeasureTheory ProbabilityTheory Set Heat

variable {ι κ : Type} [Fintype ι] [Fintype κ]
local notation "E" => (ι → ℝ)
variable {σ : ℝ} {μ : Measure (ι → ℝ)} [IsProbabilityMeasure μ]

/-- The quantity denoted `U(σ)` before averaging over interpolation time. -/
def pairing (μ : Measure E) (F v : E → E) (σ : ℝ) : ℝ :=
  ∫ u, ∑ i, F u.1 i * forecast μ id v σ (read id σ u) i ∂μ.prod (noise ι)

variable {F v : (ι → ℝ) → ι → ℝ}

omit [IsProbabilityMeasure μ] in
theorem pairing_nonneg (hF : ∀ᵐ x ∂μ, 0 ≤ F x) (hv : ∀ᵐ x ∂μ, 0 ≤ v x) (σ : ℝ) :
    0 ≤ pairing μ F v σ := by
  refine integral_nonneg_of_ae ?_
  filter_upwards [(measurePreserving_fst (ν := noise ι)).quasiMeasurePreserving.ae hF]
    with u hu
  refine Finset.sum_nonneg fun i _ => mul_nonneg (hu i) ?_
  refine integral_nonneg_of_ae ?_
  filter_upwards [(post_ac μ id σ (read id σ u)).ae_le hv] with x hx
  exact hx i

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Replica
end
