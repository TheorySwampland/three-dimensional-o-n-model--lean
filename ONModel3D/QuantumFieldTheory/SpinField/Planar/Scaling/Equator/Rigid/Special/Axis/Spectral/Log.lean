module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Spectral.Tail
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Spectral.Action
import Mathlib.Tactic.Ring

/-! # Uniform control after translation of logarithmic frequency -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Spectral

open MeasureTheory Set

variable {q r : ℝ}

variable {k : ℕ} {C : ℝ}

private theorem major (q : ℝ) (k : ℕ) (F : ℝ → ℂ)
    (hb : ∀ s, ‖F s‖ ≤ C/(1+Real.exp s)^k) :
    ∀ᵐ x ∂weight q, ‖F (Real.log x)‖ ≤ C * ‖tail k x‖ := by
  filter_upwards [positive q] with x hx
  rw [tail,Real.norm_of_nonneg (by positivity),← div_eq_mul_one_div]
  simpa only [Real.exp_log hx] using hb (Real.log x)

theorem log_mem (hq : 0 < q) (hk : q < 2*(k:ℝ)) (F : ℝ → ℂ)
    (hF : Continuous F) (hb : ∀ s, ‖F s‖ ≤ C/(1+Real.exp s)^k) :
    MemLp (fun x => F (Real.log x)) 2 (weight q) := by
  have hC : 0 ≤ C :=
    (div_nonneg_iff.mp ((norm_nonneg _).trans (hb 0))).elim And.left
      (fun h => ((by positivity : 0 < (1+Real.exp 0)^k).not_ge h.2).elim)
  refine ((tail_mem hq hk).const_mul C).of_le
    (hF.measurable.comp Real.measurable_log).aestronglyMeasurable ?_
  filter_upwards [major q k F hb] with x hx
  rw [norm_mul,Real.norm_of_nonneg hC]
  exact hx

open scoped Classical

noncomputable def spectral (q : ℝ) (F : ℝ → ℂ) (s : ℝ) : Lp ℂ 2 (weight q) :=
  if h : MemLp (fun x => F (s+Real.log x)) 2 (weight q) then h.toLp _ else 0

theorem log_apply (hq : 0 < q) (hk : q < 2*(k:ℝ)) (F : ℝ → ℂ)
    (hF : Continuous F) (hb : ∀ s, ‖F s‖ ≤ C/(1+Real.exp s)^k) (s : ℝ) :
    ⇑(spectral q F s) =ᵐ[weight q] fun x => F (s+Real.log x) := by
  let a := Real.exp s
  have ha := Real.exp_pos s
  have hm := ((log_mem hq hk F hF hb).smul_measure
    (c := ENNReal.ofReal (a^(-q))) ENNReal.ofReal_ne_top).comp_measurePreserving
    (show MeasurePreserving (fun x => a*x) (weight q) _ from
      ⟨measurable_const.mul measurable_id,scale q ha⟩)
  have hl : MemLp (fun x => F (s+Real.log x)) 2 (weight q) := by
    refine hm.ae_eq ?_
    filter_upwards [positive q] with x hx
    simp only [Function.comp_apply,a,Real.log_mul ha.ne' hx.ne',Real.log_exp]
  rw [spectral,dite_eq_left hl]
  exact hl.coeFn_toLp

theorem log_shift (hq : 0 < q) (hk : q < 2*(k:ℝ)) (F : ℝ → ℂ)
    (hF : Continuous F) (hb : ∀ s, ‖F s‖ ≤ C/(1+Real.exp s)^k) (s : ℝ) :
    Real.exp (q*s/2) • spectral q F s =
      dilation q (Real.exp s) (Real.exp_pos _) (spectral q F 0) := by
  have ha := Real.exp_pos s
  have hm : MeasurePreserving (fun x => Real.exp s*x) (weight q)
      (ENNReal.ofReal (Real.exp s^(-q)) • weight q) :=
    ⟨measurable_const.mul measurable_id,scale q ha⟩
  have hd := hm.quasiMeasurePreserving.ae_eq_comp
    (Measure.ae_smul_measure (log_apply hq hk F hF hb 0) _)
  refine Lp.ext ?_
  filter_upwards [positive q,Lp.coeFn_smul (Real.exp (q*s/2)) (spectral q F s),
    log_apply hq hk F hF hb s,dilation_apply q _ ha (spectral q F 0),hd] with x hx hu hv hw hz
  simp only [Function.comp_apply,zero_add,Real.log_mul ha.ne' hx.ne',Real.log_exp] at hz
  rw [hu,Pi.smul_apply,hv,hw,hz,← Real.exp_mul,show s*(q/2)=q*s/2 by ring]

theorem log_bound (hq : 0 < q) (hk : q < 2*(k:ℝ)) (F : ℝ → ℂ)
    (hF : Continuous F) (hb : ∀ s, ‖F s‖ ≤ C/(1+Real.exp s)^k) (s : ℝ) :
    ‖Real.exp (q*s/2) • spectral q F s‖ ≤ C * ‖(tail_mem hq hk).toLp _‖ := by
  rw [log_shift hq hk F hF hb,LinearIsometry.norm_map]
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [log_apply hq hk F hF hb 0,(tail_mem hq hk).coeFn_toLp,
    major q k F hb] with x hx ht hm
  rwa [hx,ht,zero_add]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Spectral
