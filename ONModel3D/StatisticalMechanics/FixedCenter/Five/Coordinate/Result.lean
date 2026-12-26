module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Coordinate.Field
import Mathlib.Tactic

/-! Integrated cost of the chart velocity at one interpolation time. The
upper bound uses only the endpoint plan and the measurable transport energy. -/

@[expose] public section
noncomputable section

namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Coordinate

open Transport Linear MeasureTheory Set

variable {ι : Type*} [Fintype ι] {b s H : ℝ} {d : ι → ℝ} {c : ℝ → ℝ}
    {g : (ι → ℝ) → ι → ℝ} {p q : (ι → ℝ) → ℝ}
    {π : Measure ((ι → ℝ) × (ι → ℝ))} {μ ν : Measure (ι → ℝ)}
local notation "E" => (ι → ℝ)
local notation "P" => ((ι → ℝ) × (ι → ℝ))

theorem Gradient.encoded_absolutelyContinuous (hg : Gradient π c s H g)
    (hb : 0 < b) (hd : ∀ i, 0 < d i) (hp : HasDensity (Icc 0 d) p μ)
    (hq : HasDensity (Icc 0 d) q ν) (hc : Smooth c) (hs : s ∈ Icc 0 1) (hπ : IsPlan μ ν π) :
    (π.map (point s)).map (encode b d) ≪ volume := by
  apply map_encode_absolutelyContinuous hb hd (hg.absolutelyContinuous hc hπ
    hp.absolutelyContinuous (hπ.isCompact_support hp hq isCompact_Icc))
  exact (ae_map_iff (continuous_point s).measurable.aemeasurable
    (isOpen_box d).measurableSet).mpr (ae_point_box hp hq hs hπ)

theorem Gradient.integrable_speed_sq [IsFiniteMeasure π] (hg : Gradient π c s H g)
    (hc : Smooth c) : Integrable (fun z => ∑ i, Transport.speed c z i ^ 2) π := by
  apply integrable_finsetSum
  intro i _
  have hm := (((continuous_apply i).comp hc.continuous_speed).pow 2).aestronglyMeasurable
    (μ := π)
  apply (integrable_const (H ^ 2)).mono' hm
  filter_upwards [Measure.support_mem_ae] with z hz
  change ‖Transport.speed c z i ^ 2‖ ≤ _
  rw [Real.norm_eq_abs, abs_sq, ← hg.eq z hz]
  exact sq_le_sq.mpr ((hg.bounded _ i).trans (le_abs_self _))

theorem Gradient.field_sq_le [IsProbabilityMeasure μ] (hg : Gradient π c s H g)
    (hb : 0 < b) (hd : ∀ i, 0 < d i) (hp : HasDensity (Icc 0 d) p μ)
    (hq : HasDensity (Icc 0 d) q ν) (hc : Smooth c) (hs : s ∈ Icc 0 1)
    (hπ : IsPlan μ ν π) (hH : 0 ≤ H) :
    (∫ w, ∑ i, field b d g (encode b d w) i ^ 2 ∂π.map (point s)) ≤
      ∫ z, ∑ i, Transport.speed c z i ^ 2 ∂π := by
  have := hπ.probability
  obtain ⟨_, hL⟩ := hg.field_lipschitz hb hd hH
  have hm : Measurable (fun w => ∑ i, field b d g (encode b d w) i ^ 2) :=
    Finset.measurable_fun_sum _ fun i _ =>
      (((measurable_pi_apply i).comp hL.continuous.measurable).comp
        (measurable_encode _ _)).pow_const _
  rw [integral_map (continuous_point s).measurable.aemeasurable hm.aestronglyMeasurable]
  have hi := hg.integrable_speed_sq hc
  have h : ∀ᵐ z ∂π, (∑ i, field b d g (encode b d (point s z)) i ^ 2) ≤
      ∑ i, Transport.speed c z i ^ 2 := by
    filter_upwards [hg.field_point_ae hb hp hq hs hπ] with z hz
    refine Finset.sum_le_sum fun i _ => ?_
    rw [hz, sq_le_sq, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (abs_clip_le hb (hd i).le _)
  apply integral_mono_ae _ hi h
  refine hi.mono' (hm.comp (continuous_point s).measurable).aestronglyMeasurable ?_
  filter_upwards [h] with z hz
  rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  exact hz

variable [DecidableEq ι]

theorem Gradient.field_energy_le [IsProbabilityMeasure μ] (hg : Gradient π c s H g)
    (hb : 0 < b) (hd : ∀ i, 0 < d i) (hp : HasDensity (Icc 0 d) p μ)
    (hq : HasDensity (Icc 0 d) q ν) (hc : Smooth c) (hs : s ∈ Icc 0 1)
    (hπ : IsPlan μ ν π) (hr : Regular (Icc 0 d) c π) (hH : 0 ≤ H) :
    (∫ w, hsSq (jacobian (field b d g) (encode b d w)) ∂π.map (point s)) ≤
      2 * energy c π s + 2 * (scale b) ^ 2 * ∫ z, ∑ i, Transport.speed c z i ^ 2 ∂π := by
  have := hπ.probability
  have hu := integrable_hsSq_jac (μ := (π.map (point s)).map (encode b d))
    (hg.field_lipschitz hb hd hH)
  have hv := hu.comp_measurable (measurable_encode b d)
  have hi := (integrable_hsSq_jac (μ := π.map (point s)) hg.lipschitz).comp_measurable
    (continuous_point s).measurable
  have hj := hg.integrable_speed_sq hc
  simp only [Function.comp_def] at hv hi
  simp only [jacobian_eq_jac]
  rw [integral_map (continuous_point s).measurable.aemeasurable hv.aestronglyMeasurable,
    ← hg.integral_hsSq_eq hp hq hc hs hπ hr, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (hi.const_mul 2) (hj.const_mul (2 * scale b ^ 2))]
  apply integral_mono_ae (hv.comp_measurable (continuous_point s).measurable)
    ((hi.const_mul 2).add (hj.const_mul _))
  filter_upwards [ae_point_box hp hq hs hπ, hg.ae_jac hp hq hc hs hπ hr,
    Measure.support_mem_ae] with z hx hz hzs
  have h := hsSq_field_encode_le hb hd hx hz.1
  rw [jacobian_eq_jac, hg.eq z hzs] at h
  exact h

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Coordinate
