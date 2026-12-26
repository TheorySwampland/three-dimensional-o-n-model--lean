module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Integrate.Fiber
import Mathlib.Tactic

/-! The countable mixture of fixed-flow, fixed-label measures is the
resampled law. The decomposition is valid even for unbounded readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Integrate

open MeasureTheory ProbabilityTheory Finset Filter Four.Stream
open Leaf (Side)
open Five.Angular (Flow)
open scoped Topology ENNReal

variable {N : ℕ+} {V E : Type} {m : ℕ} {Δ b C K R A : ℝ}
variable [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph N V E} {t : E → ℝ} {F : World N V E m → ℝ}
variable [DecidableEq V] {T : World N V E m → ℝ≥0∞}

theorem lintegral_eq (h : Resample.Valid G t m Δ C R) (K : ℝ) (hT : Measurable T) :
    (∫⁻ ω, T ω ∂Resample.law G t m Δ C K R) =
      ∑' z, ∫⁻ ω, T ω ∂component G t m Δ C K R z := by
  have hp := Resample.plan G t C K R h.size m
  have ho := Resample.Valid.out G t m Δ C K R
  have hs := Reload.lintegral_joint h.center h.cutoff hp h.tilt (hT.comp ho.measurable)
  refine (ho.lintegral_comp hT).symm.trans (hs.trans ?_)
  rw [tsum_prod',tsum_comm,tsum_fintype]
  exact sum_congr rfl fun I _ => (fiber G t h.size C K R I hT).symm

theorem law_eq_sum (h : Resample.Valid G t m Δ C R) (K : ℝ) :
    Resample.law G t m Δ C K R = Measure.sum (component G t m Δ C K R) := by
  refine Measure.ext fun S hS => ?_
  rw [← lintegral_indicator_one hS, ← lintegral_indicator_one hS,lintegral_sum_measure]
  exact lintegral_eq h K (measurable_one.indicator hS)

theorem integrable_component (h : Resample.Valid G t m Δ C R)
    (hf : Integrable F (Resample.law G t m Δ C K R)) (z : Mark E) :
    Integrable F (component G t m Δ C K R z) := by
  rw [law_eq_sum h] at hf
  exact hf.mono_measure (Measure.le_sum _ z)

theorem hasSum_component (h : Resample.Valid G t m Δ C R)
    (hf : Integrable F (Resample.law G t m Δ C K R)) :
    HasSum (fun z => ∫ ω, F ω ∂component G t m Δ C K R z)
      (∫ ω, F ω ∂Resample.law G t m Δ C K R) := by
  rw [law_eq_sum h] at hf ⊢
  exact hasSum_integral_measure hf

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Integrate
end
