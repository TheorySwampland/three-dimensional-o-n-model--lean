module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Aligned
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Complex character moments. Equality of the maximal real part forces
the entire moment, including its imaginary part. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace XY

open scoped ComplexConjugate

variable {S : Finset Site} {β γ : ℝ} {μ ν : ProbabilityMeasure (SpinConfiguration 2)}

def character (p : Charge ↥S) (σ : SpinConfiguration 2) : ℂ :=
  ↑(p (fun i => point (σ i.val)))

theorem continuous_character (p : Charge ↥S) : Continuous (character p) :=
  (show Continuous fun z : Circle => (z:ℂ) from continuous_subtypeVal).comp
    ((map_continuous p).comp (continuous_pi fun i =>
      point.continuous.comp (continuous_apply i.val)))

def moment (μ : ProbabilityMeasure (SpinConfiguration 2)) (p : Charge ↥S) : ℂ :=
  ∫ σ, character p σ ∂μ.toMeasure

theorem readings_charge (μ : ProbabilityMeasure (SpinConfiguration 2))
    (p : Charge ↥S) (z : Circle) :
    readings μ (observe (chargeTest p z)) = (moment μ p * (z:ℂ)).re := by
  have hi : Integrable (fun σ => character p σ * (z : ℂ)) μ.toMeasure :=
    ((continuous_character p).mul continuous_const).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  rw [moment,← integral_mul_const]
  exact integral_re hi

theorem readings_charge_one (μ : ProbabilityMeasure (SpinConfiguration 2)) (p : Charge ↥S) :
    readings μ (observe (chargeTest p 1)) = (moment μ p).re := by
  rw [readings_charge,Circle.coe_one,mul_one]

theorem exists_align (w : ℂ) : ∃ z : Circle, w * (z : ℂ) = (‖w‖ : ℂ) := by
  by_cases hw : w = 0
  · exact ⟨1,by simp [hw]⟩
  refine ⟨⟨(‖w‖ : ℂ) / w,?_⟩,mul_div_cancel₀ _ hw⟩
  change (‖w‖ : ℂ) / w ∈ Metric.sphere (0 : ℂ) 1
  rw [Metric.mem_sphere,dist_zero_right,norm_div,Complex.norm_real,Real.norm_of_nonneg
    (norm_nonneg _),div_self (norm_ne_zero_iff.mpr hw)]

theorem DominatesCharges.norm_le (hd : DominatesCharges γ ν)
    (hβ : 0 ≤ β) (hle : β ≤ γ) (hg : IsGibbsState β μ) (p : Charge ↥S) :
    ‖moment μ p‖ ≤ (moment ν p).re := by
  obtain ⟨z,hz⟩ := exists_align (moment μ p)
  have he := hd β hβ hle μ hg S p z
  rwa [readings_charge_one,readings_charge,hz,Complex.ofReal_re] at he

theorem im_eq_zero_of_norm_le {w : ℂ} (h : ‖w‖ ≤ w.re) : w.im = 0 :=
  Complex.abs_re_eq_norm.mp (le_antisymm (Complex.abs_re_le_norm w) (h.trans (le_abs_self _)))

theorem DominatesCharges.moment_real (hd : DominatesCharges β ν)
    (hβ : 0 ≤ β) (hg : IsGibbsState β ν) (p : Charge ↥S) : (moment ν p).im = 0 :=
  im_eq_zero_of_norm_le (hd.norm_le hβ le_rfl hg p)

theorem DominatesCharges.moment_eq (hd : DominatesCharges β ν)
    (hβ : 0 ≤ β) (hg : IsGibbsState β ν) (hμ : IsGibbsState β μ) (p : Charge ↥S)
    (he : readings μ (observe (chargeTest p 1)) = readings ν (observe (chargeTest p 1))) :
    moment μ p = moment ν p := by
  rw [readings_charge_one,readings_charge_one] at he
  exact Complex.ext he ((im_eq_zero_of_norm_le ((hd.norm_le hβ le_rfl hμ p).trans_eq he.symm)).trans
    (hd.moment_real hβ hg p).symm)

end XY

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
end
