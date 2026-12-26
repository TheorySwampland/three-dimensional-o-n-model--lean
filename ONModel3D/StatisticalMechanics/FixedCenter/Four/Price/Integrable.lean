module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Price.Weight
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Price.Average
import Mathlib.Tactic

/-! Integrability of the pair price, with a possibly signed spin observable and
nonnegative Gaussian average. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Price

open MeasureTheory Noise

variable {T Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} {S R : Finset T}
  {Y : Ω → T → ℝ} {B G D F : Ω → ℝ} {d : T → Ω → ℝ} {C L p h t : ℝ}

open Finset
variable [DecidableEq T]

variable [Fintype T]

theorem integrable_integrand_of_measurable [SFinite ν] (hY : Measurable Y)
    (hu : ∀ σ k, |Y σ k| ≤ 1) (ht : 0 < t) (hc : Integrable B ν) (hB : ∀ σ, 0 ≤ B σ)
    (hf : Integrable F ν) (hF : ∀ x, 0 ≤ mix S ν Y F x) (i j : S) :
    Integrable (integrand S ν Y t B F i j) := by
  have hw := mark_test hu i j
  have hj := continuous_J ht (continuous_mix S hY hc) (continuous_mix S hY hf)
    (mix_nonneg S ν Y hB) hF
  refine ((hw.integrable_mix hY hf).div_const t).mono'
    ((hw.measurable.mul hj.measurable).aestronglyMeasurable) (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (integrand_nonneg ht hB hF i j x), mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (J_le ht (mix_nonneg S ν Y hB x) (hF x)) (hw.nonneg x)

section
variable [TopologicalSpace Ω] [CompactSpace Ω] [OpensMeasurableSpace Ω] [IsProbabilityMeasure ν]

omit [DecidableEq T] [Fintype T] in
theorem compact_integrable (hF : Continuous F) : Integrable F ν :=
  hF.integrable_of_hasCompactSupport (.of_compactSpace _)

theorem integrable_integrand (hY : Continuous Y) (hu : ∀ σ k, |Y σ k| ≤ 1)
    (ht : 0 < t) (hc : Continuous B) (hB : ∀ σ, 0 ≤ B σ) (hf : Continuous F)
    (hF : ∀ x, 0 ≤ mix S ν Y F x) (i j : S) :
    Integrable (integrand S ν Y t B F i j) :=
  integrable_integrand_of_measurable hY.measurable hu ht (compact_integrable hc) hB
    (compact_integrable hf) hF i j

end

variable [TopologicalSpace Ω]

omit [MeasurableSpace Ω] [DecidableEq T] in
theorem continuous_raw (hd : ∀ k, Continuous (d k)) (h t : ℝ) (ω : T → Bool) :
    Continuous (raw h t d ω) := continuous_finsetSum _ fun k _ => (hd k).const_mul _

omit [MeasurableSpace Ω] [DecidableEq T] [Fintype T] in
theorem continuous_target (hG : Continuous G) (hD : Continuous D) (t L : ℝ) :
    Continuous (target t L G D) := (hG.const_mul _).add (hD.const_mul _)

omit [DecidableEq T] [Fintype T] [TopologicalSpace Ω]
  [MeasurableSpace Ω] in
theorem target_nonneg (ht : 0 < t) (hL : 8 ≤ L) (hG : ∀ σ, 0 ≤ G σ) (hD : ∀ σ, 0 ≤ D σ)
    (σ : Ω) : 0 ≤ target t L G D σ :=
  add_nonneg (mul_nonneg (by norm_num) (hG _))
    (mul_nonneg (mul_nonneg (by linarith) ht.le) (hD _))

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Price
end
