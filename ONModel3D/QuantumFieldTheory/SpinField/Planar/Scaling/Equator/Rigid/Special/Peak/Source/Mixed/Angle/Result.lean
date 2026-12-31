module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Angle.Removal
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! A removable angular function with inversion symmetry is bounded
at infinity. Liouville's theorem and the real strip identity recover
the full two-point function from its value on the axis. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Angle

open Complex Filter Set
open scoped Classical Topology

variable {f : ℂ → ℂ} {c : ℂ}

theorem Slice.constant (h : Slice f) (ht : Tendsto (angular f) (𝓝[≠] 0) (𝓝 c))
    {z : ℂ} (hz : z ≠ 0) : angular f z = c := by
  have hi : Tendsto (fun t : ℂ => t⁻¹) (cocompact ℂ) (𝓝[≠] 0) := by
    rw [← Metric.cobounded_eq_cocompact]
    exact tendsto_inv₀_cobounded'
  have hv : Tendsto (Function.update (angular f) 0 c) (cocompact ℂ) (𝓝 c) := by
    refine (ht.comp hi).congr' ?_
    filter_upwards [hi.eventually self_mem_nhdsWithin] with t hw
    have hn : t ≠ 0 := by
      change t⁻¹ ≠ 0 at hw
      exact fun he => hw (by rw [he,inv_zero])
    rw [Function.comp_apply,h.invert hn,Function.update_of_ne hn]
  have he := (h.entire ht).apply_eq_of_tendsto_cocompact z hv
  rwa [Function.update_of_ne hz] at he

theorem inverse_parameter {z : ℂ} (hz : 1-I*z ≠ 0) (hu : 1+parameter z ≠ 0) :
    ratio (parameter z) = z := by
  rw [ratio,← mul_div_assoc,div_eq_iff hu,parameter]
  field_simp
  ring_nf
  rw [I_sq]
  ring

theorem Slice.normal_const (h : Slice f) (ht : Tendsto (angular f) (𝓝[≠] 0) (𝓝 c))
    {z : ℂ} (hz : z ∈ strip) : normal f z = c := by
  have ho : (0:ℂ) ∈ Metric.ball (0:ℂ) 1 := Metric.mem_ball_self one_pos
  have hp : ContinuousAt (fun w => (parameter w).re) 0 :=
    Complex.continuous_re.continuousAt.comp (parameter_analytic ho).continuousAt
  have hr : ∀ᶠ w in 𝓝 (0:ℂ), 0 < (parameter w).re :=
    hp.eventually (lt_mem_nhds (by simp [parameter_zero] : (0:ℝ) < (parameter 0).re))
  have h₀ : (0:ℂ) ∈ strip := by simp [strip]
  have he : normal f =ᶠ[𝓝 0] fun _ => c := by
    filter_upwards [hr,Metric.ball_mem_nhds (0:ℂ) one_pos] with w hw hw'
    have hh := h.constant ht (parameter_ne hw')
    rwa [on_right f hw.le,right,inverse_parameter (disk_ne hw').2 (add_ne hw.le)] at hh
  exact AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
    (fun _ hx => h.normal_analytic hx) analyticOnNhd_const strip_connected h₀ he hz

theorem round (h : Slice f) (ha : LocalPositive (fun x => f x))
    (hd : LocalPositive (diagonal f)) (x : ℝ) :
    f x = f 0 / (1+(x:ℂ)^2)^3 := by
  obtain ⟨c,hc⟩ := h.remove ha hd 10 ⟨0,h.tenth⟩
  have he := (h.normal_const hc (strip_real x)).trans
    (h.normal_const hc (by simp [strip] : (0:ℂ) ∈ strip)).symm
  have hn : 1+(x:ℂ)^2 ≠ 0 := by
    exact_mod_cast (by positivity : 1+x^2 ≠ 0)
  rw [eq_div_iff (pow_ne_zero _ hn),mul_comm]
  simpa only [normal,zero_pow (by decide : 2 ≠ 0),add_zero,one_pow,one_mul] using he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Angle
end
