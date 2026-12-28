module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tier.Convolution

/-! # Positivity on a nonzero normal slice

Concentration of the tangential Gaussian only needs continuity at
the centre and boundedness at this fixed normal separation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tier

open MeasureTheory Filter Set
open scoped Topology InnerProductSpace

variable {a : Space} {q r : ℝ} {g : Space → ℝ} {f : Plane → ℝ}

theorem probe_eventually_pos (hf : Continuous f) {C : ℝ} (hb : ∀ z, |f z| ≤ C)
    (h0 : 0 < f 0) : ∀ᶠ R : ℝ in atTop, 0 < probe (R^2) f := by
  have hm : 0 < ∫ z : Plane, heat 1 z * f 0 := by
    rw [integral_mul_const]
    exact mul_pos (heat_mass (by decide) one_pos) h0
  have ht : Tendsto (fun R : ℝ => ∫ z : Plane, heat 1 z * f (R⁻¹ • z))
      atTop (𝓝 (∫ z : Plane, heat 1 z * f 0)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun z => heat 1 z * C)
      (.of_forall fun R => (show Continuous (fun z => heat 1 z * f (R⁻¹ • z)) by
        unfold heat; fun_prop).aestronglyMeasurable)
      (.of_forall fun R => .of_forall fun z => ?_)
      ((heat_integrable (by decide : 0 < 2) one_pos).mul_const C)
      (.of_forall fun z => ?_)
    · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (heat_pos _ _)]
      exact mul_le_mul_of_nonneg_left (hb _) (heat_pos _ _).le
    · have hz : Tendsto (fun R : ℝ => R⁻¹ • z) atTop (𝓝 0) := by
        simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).smul_const z
      exact tendsto_const_nhds.mul ((hf.tendsto _).comp hz)
  filter_upwards [ht.eventually (lt_mem_nhds hm), eventually_gt_atTop (0 : ℝ)] with R hR hp
  have he (z : Plane) : heat (R^2) (R⁻¹ • z) = heat 1 z := by
    unfold heat
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp)]
    congr 1
    field_simp
  have hs := volume.integral_comp_inv_smul (fun z => heat (R^2) z * f z) R
  simp only [he, smul_eq_mul] at hs
  exact pos_of_mul_pos_right (hR.trans_eq hs) (abs_nonneg _)

namespace Chart

variable (c : Chart a)

theorem row_integrable (h : Growth q g) (hr : 0 < r) {t : ℝ} (ht : t ≠ 0) :
    Integrable (fun z => heat r z * c.row g t z) := by
  obtain ⟨C,_,hb⟩ := c.row_bound h (abs_pos.mpr ht)
  exact probe_integrable hr (c.row_cont h ht) (hb t le_rfl)

theorem row_nonneg (h : Slice q a g) (hr : 0 < r) {t : ℝ} (ht : 0 < t) :
    0 ≤ probe r (c.row g t) := by
  obtain ⟨C,_,hb⟩ := c.row_bound h.toGrowth (abs_pos.mpr ht.ne')
  exact (c.row_single h.positive ht).probe_nonneg hr (c.row_cont h.toGrowth ht.ne')
    (hb t le_rfl)

theorem row_pos (h : Growth q g) (hg : 0 < g a) :
    ∀ᶠ R : ℝ in atTop, 0 < probe (R^2) (c.row g 1) := by
  obtain ⟨C,_,hb⟩ := c.row_bound h (abs_pos.mpr (one_ne_zero' ℝ))
  apply probe_eventually_pos (c.row_cont h one_ne_zero) (hb _ le_rfl)
  simpa only [row, pt_pole] using hg

theorem probe_cont (h : Growth q g) (hr : 0 < r) :
    ContinuousAt (fun t => probe r (c.row g t)) 1 := by
  obtain ⟨C,_,hb⟩ := c.row_bound h (by norm_num : (0 : ℝ) < 1/2)
  have hs : ∀ᶠ t in 𝓝 (1 : ℝ), 1/2 ≤ |t| :=
    (lt_mem_nhds (by norm_num : (1 : ℝ)/2 < 1)).mono fun t ht =>
      le_trans ht.le (le_abs_self t)
  refine tendsto_integral_filter_of_dominated_convergence (fun z => heat r z * C) ?_ ?_
    ((heat_integrable (by decide : 0 < 2) hr).mul_const C) ?_
  · filter_upwards [eventually_ne_nhds (one_ne_zero' ℝ)] with t ht
    exact (c.row_integrable h hr ht).aestronglyMeasurable
  · filter_upwards [hs] with t ht
    exact .of_forall fun z => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (heat_pos _ _)]
      exact mul_le_mul_of_nonneg_left (hb t ht _) (heat_pos _ _).le
  · refine .of_forall fun z => tendsto_const_nhds.mul ?_
    have hp : Continuous (fun t => c.pt t z) :=
      c.cont.comp (continuous_id.prodMk continuous_const)
    exact (h.cont _ (c.ne one_ne_zero z)).tendsto.comp (hp.tendsto _)

end Chart

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tier
end
