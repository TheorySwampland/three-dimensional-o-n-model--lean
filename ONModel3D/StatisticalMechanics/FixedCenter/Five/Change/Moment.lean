module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.LogLikelihoodRatio
import Mathlib.Tactic.Linarith

/-! Exponential moments in the reference law and likelihood ratios for
the variational argument in skew.md and transfer.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Change

open MeasureTheory

variable {X : Type*} [MeasurableSpace X]

/-- The actual law is a reweighting of the reference law with integrable log ratio. -/
structure Relative (μ ν : Measure X) (ρ : X → ℝ) : Prop where
  measurable : AEMeasurable ρ ν
  eq : μ = ν.withDensity (fun x => ENNReal.ofReal (ρ x))
  integrable : Integrable (fun x => Real.log (ρ x)) μ

/-- The logarithmic exponential moment is bounded by `B`. The nonnegative
integral in this formulation is also valid before integrability is established. -/
structure Moment (ν : Measure X) (F : X → ℝ) (B : ℝ) : Prop where
  measurable : AEMeasurable F ν
  bound : (∫⁻ x, ENNReal.ofReal (Real.exp (F x)) ∂ν) ≤ ENNReal.ofReal (Real.exp B)

variable {μ ν : Measure X} {ρ F : X → ℝ} {B : ℝ}

theorem Relative.absolutelyContinuous (h : Relative μ ν ρ) : μ ≪ ν :=
  h.eq ▸ withDensity_absolutelyContinuous _ _

theorem Relative.of_ac [IsFiniteMeasure μ] [IsFiniteMeasure ν] (h : μ ≪ ν)
    (hi : Integrable (llr μ ν) μ) : Relative μ ν (fun x => (μ.rnDeriv ν x).toReal) := by
  refine ⟨(μ.measurable_rnDeriv ν).ennreal_toReal.aemeasurable, ?_, hi⟩
  refine (μ.withDensity_rnDeriv_eq ν h).symm.trans (withDensity_congr_ae ?_)
  filter_upwards [μ.rnDeriv_lt_top ν] with x hx
  exact (ENNReal.ofReal_toReal hx.ne).symm

theorem Moment.of_integral (hi : Integrable (fun x => Real.exp (F x)) ν)
    (h : (∫ x, Real.exp (F x) ∂ν) ≤ Real.exp B) : Moment ν F B := by
  refine ⟨by simpa only [Real.log_exp] using hi.aemeasurable.log, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => (Real.exp_pos _).le)]
  exact ENNReal.ofReal_le_ofReal h

theorem Moment.log [NeZero ν] (hi : Integrable (fun x => Real.exp (F x)) ν) :
    Moment ν F (Real.log (∫ x, Real.exp (F x) ∂ν)) :=
  .of_integral hi (Real.exp_log (integral_exp_pos hi)).symm.le

theorem Moment.zero (ν : Measure X) [IsProbabilityMeasure ν] : Moment ν (fun _ => 0) 0 :=
  .of_integral (integrable_const _) (by simp)

theorem Moment.mono (h : Moment ν F B) {B' : ℝ} (hB : B ≤ B') : Moment ν F B' :=
  ⟨h.measurable, h.bound.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hB))⟩

theorem Moment.integrable (h : Moment ν F B) : Integrable (fun x => Real.exp (F x)) ν :=
  ⟨h.measurable.exp.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => (Real.exp_pos _).le)).mpr
      (h.bound.trans_lt ENNReal.ofReal_lt_top)⟩

theorem Moment.integral_le (h : Moment ν F B) : (∫ x, Real.exp (F x) ∂ν) ≤ Real.exp B := by
  rw [← ENNReal.ofReal_le_ofReal_iff (Real.exp_pos B).le,
    ofReal_integral_eq_lintegral_ofReal h.integrable (ae_of_all _ fun _ => (Real.exp_pos _).le)]
  exact h.bound

/-- Removing the log likelihood from a normalized test gives an exponential
of mean at most one in the actual law. The inequality allows the ratio to vanish. -/
theorem Relative.normalize (h : Relative μ ν ρ) (hF : Moment ν F B) :
    Moment μ (fun x => F x - B - Real.log (ρ x)) 0 := by
  refine ⟨((hF.measurable.mono_ac h.absolutelyContinuous).sub_const _).sub h.integrable.aemeasurable,
    ?_⟩
  rw [Real.exp_zero, ENNReal.ofReal_one, h.eq,
    lintegral_withDensity_eq_lintegral_mul_non_measurable₀ ν h.measurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine (ENNReal.mul_le_mul_iff_right
    (ENNReal.ofReal_pos.mpr (Real.exp_pos B)).ne' ENNReal.ofReal_ne_top).mp ?_
  rw [mul_one, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine le_trans (lintegral_mono fun x => ?_) hF.bound
  simp only [Pi.mul_apply]
  by_cases hx : 0 < ρ x
  · rw [← ENNReal.ofReal_mul hx.le, ← ENNReal.ofReal_mul (Real.exp_pos B).le,
      ← Real.exp_log hx, ← Real.exp_add, ← Real.exp_add]
    apply ENNReal.ofReal_le_ofReal
    rw [Real.log_exp, Real.exp_le_exp]
    linarith
  · simp [ENNReal.ofReal_eq_zero.mpr (not_lt.mp hx)]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Change
end
