module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Tip.Point
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Optimizer.Vector

/-! Uniform control of the upper edge off the angular pole, including both infinite ends. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Tip

open Filter Set Strip
open scoped Topology

variable {a b t c Y δ ρ : ℝ}

private theorem pole (hab : 0 < a+b) (t : ℝ) :
    a*(-Real.exp t)+b = (1+Real.exp t)*(a+b)*(ratio t - a/(a+b)) := by
  rw [ratio]
  have := Real.exp_pos t
  field_simp
  ring

private theorem limit_angle (hc : c ∈ Ioo (0:ℝ) 1) (Y : ℝ) :
    Tendsto (fun a => a/(a+tip Y a c)) atTop (𝓝 c) := by
  have ht : Tendsto (fun a : ℝ => a+Y) atTop atTop := tendsto_atTop_add_const_right _ Y
    tendsto_id
  have he := (tendsto_const_nhds (x := Y)).div_atTop ht
  have hb := (he.const_mul c).const_sub c
  rw [mul_zero,sub_zero] at hb
  refine hb.congr' ?_
  filter_upwards [ht.eventually (eventually_gt_atTop 0)] with a ha
  have := hc.1
  rw [tip,add_sub_cancel]
  field_simp
  ring

private theorem interval_grows (hc : c ∈ Ioo (0:ℝ) 1) (Y : ℝ) :
    Tendsto (fun a => a+tip Y a c) atTop atTop := by
  simp only [tip,add_sub_cancel]
  exact (tendsto_atTop_add_const_right _ Y tendsto_id).atTop_div_const hc.1

private theorem log_error (hρ : 0 < ρ) :
    ∃ d > (0 : ℝ), ∀ x : ℝ, |x| < d → |-2 * Real.log (1+x)| < ρ := by
  have ht : Tendsto (fun x : ℝ => |-2 * Real.log (1+x)|) (𝓝 0) (𝓝 0) := by
    have hc : ContinuousAt (fun x : ℝ => |-2 * Real.log (1+x)|) 0 := by
      fun_prop (disch := norm_num)
    simpa using hc.tendsto
  obtain ⟨d,hd,hs⟩ := Metric.eventually_nhds_iff.mp (ht.eventually_lt_const hρ)
  exact ⟨d,hd,fun x hx => hs (by rwa [Real.dist_eq,sub_zero])⟩

private theorem displacement (hab : 0 < a+b) (hc : ratio t-c ≠ 0)
    (hd : ratio t-a/(a+b) ≠ 0) :
    zoom a b (-Real.exp t) - Strip.top c (ratio t) =
      -2 * Real.log (1+(c-a/(a+b))/(ratio t-c)) := by
  have hp := Real.exp_pos t
  have hr := ratio_mem t
  have hp' : 0 < 1 - ratio t := sub_pos.mpr hr.2
  have he : (1-ratio t) * ratio t = Real.exp t / (1+Real.exp t)^2 := by
    unfold ratio
    field_simp
    ring
  have hratio : 1 + (c-a/(a+b))/(ratio t-c) =
      (ratio t-a/(a+b))/(ratio t-c) := by
    generalize a/(a+b) = d at *
    generalize ratio t = r at *
    field_simp
    ring
  have ht : center a b (-Real.exp t) = (1+Real.exp t)*(ratio t-a/(a+b)) := by
    rw [center,pole hab]
    generalize ratio t - a/(a+b) = d
    field_simp
  have hu : 0 < (1+Real.exp t) := by positivity
  rw [zoom,Strip.top_log hr (sub_ne_zero.mp hc).symm,he,ht,hratio,abs_neg,abs_of_pos hp,
    Real.log_div hp.ne' (by positivity),Real.log_div (by positivity)
      (pow_ne_zero _ (sub_ne_zero.mpr (sub_ne_zero.mp hc).symm)),Real.log_div hp.ne' (by positivity),
    Real.log_pow,Real.log_mul hu.ne' hd,Real.log_pow,Real.log_pow,Real.log_div hd hc,
    ← neg_sub (ratio t) c,Real.log_neg_eq_log]
  push_cast
  ring

theorem top (hc : c ∈ Ioo (0:ℝ) 1) (hδ : 0 < δ) (hρ : 0 < ρ) :
    ∀ᶠ a : ℝ in atTop, ∀ t : ℝ, δ ≤ |ratio t-c| →
      let b := tip Y a c
      let z := -Real.exp t
      a*z+b ≠ 0 ∧ |skew a b z| < ρ ∧ |zoom a b z - Strip.top c (ratio t)| < ρ := by
  obtain ⟨d,hd,hlog⟩ := log_error hρ
  have he := (tendsto_const_nhds (x := c)).sub (limit_angle hc Y)
  rw [sub_self] at he
  have hg := interval_grows hc Y
  filter_upwards [he.abs.eventually_lt_const (by simpa using half_pos hδ : |(0:ℝ)| < δ/2),
    he.abs.eventually_lt_const (by rw [abs_zero]; positivity : |(0:ℝ)| < d*δ),
    hg.eventually (eventually_gt_atTop (2/(ρ*δ)))] with a hu hv hw t ht
  intro b z
  have hp : 0 < a+b := (by positivity : 0 < 2/(ρ*δ)).trans hw
  have hdist : δ/2 < |ratio t-a/(a+b)| := by
    have h := abs_sub_le (ratio t) (a/(a+b)) c
    rw [abs_sub_comm (a/(a+b)) c] at h
    linarith only [hu,h,ht]
  have hd' := (abs_pos.mp ((half_pos hδ).trans hdist))
  have hx := Real.exp_pos t
  have hn : a*z+b ≠ 0 := by
    change a*(-Real.exp t)+b ≠ 0
    rw [pole hp]
    exact mul_ne_zero (by positivity) hd'
  refine ⟨hn,?_,?_⟩
  · change |skew a b (-Real.exp t)| < ρ
    rw [skew,pole hp,abs_div,abs_mul,abs_of_pos (by positivity : 0 < (1+Real.exp t)*(a+b)),
      show -Real.exp t-1 = -(1+Real.exp t) by ring,abs_neg,abs_of_pos (by positivity)]
    rw [div_lt_iff₀ (mul_pos (by positivity) (abs_pos.mpr hd'))]
    have hh := mul_lt_mul_of_pos_right hw (mul_pos hρ hδ)
    rw [div_mul_cancel₀ _ (by positivity)] at hh
    have hm := mul_lt_mul_of_pos_left hdist (mul_pos hρ hp)
    nlinarith only [mul_lt_mul_of_pos_left (show 1 < ρ*((a+b)*|ratio t-a/(a+b)|) by
      linarith only [hh,hm]) (show 0 < 1+Real.exp t by positivity)]
  rw [displacement hp (abs_pos.mp (hδ.trans_le ht)) hd']
  apply hlog
  rw [abs_div,div_lt_iff₀ (hδ.trans_le ht)]
  exact hv.trans_le (mul_le_mul_of_nonneg_left ht hd.le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Tip
end
