module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Transport.Volume
public import Mathlib.MeasureTheory.Measure.LogLikelihoodRatio

/-! Real logarithmic likelihood ratios with respect to a common volume. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Chain

open MeasureTheory Set Transport
open scoped ENNReal

section Ratio

variable {E : Type*} [MeasureSpace E] [SigmaFinite (volume : Measure E)]
  {ρ μ : Measure E} [IsFiniteMeasure ρ] [IsFiniteMeasure μ]

theorem llr_eq_log_density (h : ρ ≪ μ) (hm : μ ≪ volume) :
    llr ρ μ =ᵐ[ρ] fun x => Real.log (volumeDensity ρ x / volumeDensity μ x) := by
  have he := (h.trans hm).ae_le (Measure.rnDeriv_mul_rnDeriv (κ := volume) h)
  filter_upwards [he, h.ae_le (ae_volumeDensity_pos hm)] with x hx hx'
  have hmul : (ρ.rnDeriv μ x).toReal * volumeDensity μ x = volumeDensity ρ x := by
    simpa only [volumeDensity, Pi.mul_apply, ENNReal.toReal_mul] using congrArg ENNReal.toReal hx
  rw [llr_def, ← hmul, mul_div_cancel_right₀ _ hx'.ne']

end Ratio

variable {ι : Type*} [Fintype ι] {K : Set (ι → ℝ)}
  {ρ μ : Measure (ι → ℝ)}
  {m : (ι → ℝ) → ℝ}

theorem ac_of_density (hm : HasDensity K m μ) (hK : MeasurableSet K)
    (hρ : ρ ≪ volume) (ha : ∀ᵐ x ∂ρ, x ∈ K) : ρ ≪ μ := by
  have h : ρ ≪ volume.restrict K := by
    have e := hρ.restrict K
    rwa [Measure.restrict_eq_self_of_ae_mem ha] at e
  exact h.trans (hm.restrict_absolutelyContinuous hK)

theorem llr_eq_log_ratio [IsFiniteMeasure ρ] [IsFiniteMeasure μ]
    (hm : HasDensity K m μ) (hK : IsCompact K) (h : ρ ≪ μ) :
    llr ρ μ =ᵐ[ρ] fun x => Real.log (volumeDensity ρ x / m x) := by
  filter_upwards [llr_eq_log_density h hm.absolutelyContinuous,
    h.ae_le (hm.ae_volumeDensity_eq hK)] with x hx he
  rw [hx, he]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Chain
