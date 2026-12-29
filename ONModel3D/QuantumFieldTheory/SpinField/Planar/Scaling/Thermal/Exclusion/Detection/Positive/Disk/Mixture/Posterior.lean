module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Mixture.Weight

/-! Posterior ratios on the retained spins have mass at most
one. The proof permits a vanishing event probability on the rim
and does not assume an inverse bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk

open Filter MeasureTheory StatisticalMechanics PhaseDiagram Function
open scoped Classical InnerProductSpace Topology
open Wall (Observable vacuum)
open Transfer (plane)
open Rank (Patch element coord bottom)
open FixedCenter.Large.Projection (lift inner_lift)

variable {h : ℕ}

namespace Gibbs.Mixture

open Split (Mask Core Base Outer Rim separate paste)
open CenterPlane (observed observed_le)
open scoped ENNReal

variable (S : Mask h)

variable {b d : Angle → ℝ}

def bias (b : Angle → ℝ) := vacuum.withDensity (fun σ => ENNReal.ofReal (b σ))

theorem bias_band (hb : 0 ≤ᵐ[vacuum] b) (hd : 0 ≤ᵐ[vacuum] d)
    (hi : Integrable b vacuum) (hj : Integrable d vacuum)
    (he : ∀ s, MeasurableSet[observed 2 (band S)] s →
      (∫ σ in s, b σ ∂vacuum) = ∫ σ in s, d σ ∂vacuum) :
    (bias b).trim (observed_le 2 (band S)) = (bias d).trim (observed_le 2 (band S)) := by
  refine @Measure.ext _ (observed 2 (band S)) _ _ fun s hs => ?_
  have hm := observed_le 2 (band S) s hs
  rw [trim_measurableSet_eq _ hs,trim_measurableSet_eq _ hs,bias,bias,withDensity_apply _ hm,
    withDensity_apply _ hm,← ofReal_integral_eq_lintegral_ofReal hi.restrict
      (ae_restrict_of_ae hb),← ofReal_integral_eq_lintegral_ofReal hj.restrict (ae_restrict_of_ae hd),
    he s hs]

theorem positive_div (hm : Measurable b) (hb : 0 ≤ᵐ[vacuum] b) (hd : Measurable d) :
    (∫⁻ σ, ENNReal.ofReal (b σ / d σ) ∂vacuum) =
      ∫⁻ σ, ENNReal.ofReal (d⁻¹ σ) ∂bias b := by
  rw [bias,lintegral_withDensity_eq_lintegral_mul _ hm.ennreal_ofReal hd.inv.ennreal_ofReal]
  refine lintegral_congr_ae ?_
  filter_upwards [hb] with σ he
  rw [Pi.mul_apply,Pi.inv_apply,div_eq_mul_inv,ENNReal.ofReal_mul he]

theorem posterior_mass (hm : Measurable b) (hdm : Measurable[observed 2 (band S)] d)
    (hb : 0 ≤ᵐ[vacuum] b) (hd : 0 ≤ᵐ[vacuum] d)
    (he : (bias b).trim (observed_le 2 (band S)) = (bias d).trim (observed_le 2 (band S))) :
    (∫⁻ σ, ENNReal.ofReal (b σ / d σ) ∂vacuum) ≤ 1 := by
  have hf := hdm.mono (observed_le _ _) le_rfl
  rw [positive_div hm hb hf,← lintegral_trim (observed_le 2 (band S))
    hdm.inv.ennreal_ofReal,he,lintegral_trim _ hdm.inv.ennreal_ofReal,← positive_div hf hd hf]
  refine le_trans (lintegral_mono (g := fun _ => (1:ℝ≥0∞)) ?_) (by simp)
  intro σ
  by_cases h : d σ = 0 <;> simp [h]

end Gibbs.Mixture

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk
end
