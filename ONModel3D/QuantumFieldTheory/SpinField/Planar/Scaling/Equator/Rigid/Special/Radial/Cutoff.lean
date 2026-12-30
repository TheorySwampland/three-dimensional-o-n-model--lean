module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Causal
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Cut-off functions for a conserved current at every radius. Two radii differ
by a gradient and by tests which stay away from the smaller region. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial

open Filter Set MeasureTheory
open scoped Topology ContDiff

/-- The time profile of mass one. -/
def pulse : ContDiffBump (0:ℝ) := ⟨1/16,1/8,by norm_num,by norm_num⟩

/-- The plane profile, one up to radius four and zero from radius five on. -/
def plate : ContDiffBump (0:ℂ) := ⟨4,5,by norm_num,by norm_num⟩

def pulseAt (r t : ℝ) : ℝ := r⁻¹ * pulse.normed volume (r⁻¹ * t)

def plateAt (r : ℝ) (y : ℂ) : ℝ := plate (r⁻¹ • y)

variable {r s t : ℝ} {y : ℂ}

theorem pulseAt_smooth (r : ℝ) : ContDiff ℝ ∞ (pulseAt r) :=
  contDiff_const.mul (pulse.contDiff_normed.comp (contDiff_const.mul contDiff_id))

theorem plateAt_smooth (r : ℝ) : ContDiff ℝ ∞ (plateAt r) :=
  plate.contDiff.comp (contDiff_const_smul r⁻¹)

theorem pulseAt_zero (hr : 0 < r) (h : r/8 ≤ |t|) : pulseAt r t = 0 := by
  have hs : r⁻¹ * t ∉ Function.support (pulse.normed volume) := by
    rw [pulse.support_normed_eq,Metric.mem_ball,Real.dist_eq,sub_zero,abs_mul,abs_inv,abs_of_pos hr,not_lt]
    change 1/8 ≤ r⁻¹ * |t|
    rw [le_inv_mul_iff₀ hr]
    linarith
  rw [pulseAt,Function.notMem_support.mp hs,mul_zero]

theorem plateAt_zero (hr : 0 < r) (h : 5*r ≤ ‖y‖) : plateAt r y = 0 := by
  refine plate.zero_of_le_dist ?_
  rw [dist_zero_right,norm_smul,norm_inv,Real.norm_of_nonneg hr.le]
  change 5 ≤ r⁻¹ * ‖y‖
  rw [le_inv_mul_iff₀ hr]
  linarith

theorem plateAt_one (hr : 0 < r) (h : ‖y‖ ≤ 4*r) : plateAt r y = 1 := by
  refine plate.one_of_mem_closedBall ?_
  rw [mem_closedBall_zero_iff,norm_smul,norm_inv,Real.norm_of_nonneg hr.le]
  change r⁻¹ * ‖y‖ ≤ 4
  rw [inv_mul_le_iff₀ hr]
  linarith

theorem pulseAt_compact (hr : 0 < r) : HasCompactSupport (pulseAt r) :=
  HasCompactSupport.intro (isCompact_closedBall (0:ℝ) (r/8)) fun t ht => by
    refine pulseAt_zero hr ?_
    rw [Metric.mem_closedBall,Real.dist_eq,sub_zero,not_le] at ht
    exact ht.le

theorem plateAt_compact (hr : 0 < r) : HasCompactSupport (plateAt r) :=
  HasCompactSupport.intro (isCompact_closedBall (0:ℂ) (5*r)) fun y hy => by
    refine plateAt_zero hr ?_
    rw [mem_closedBall_zero_iff,not_le] at hy
    exact hy.le

theorem pulseAt_mass (hr : 0 < r) : ∫ t, pulseAt r t = 1 := by
  unfold pulseAt
  rw [integral_const_mul,Measure.integral_comp_mul_left,pulse.integral_normed,inv_inv,abs_of_pos hr,
    smul_eq_mul,mul_one,inv_mul_cancel₀ hr.ne']

/-- The primitive of the difference of two time profiles. -/
def ramp (r s t : ℝ) : ℝ := ∫ u in Iic t, (pulseAt r u - pulseAt s u)

private theorem difference_integrable (hr : 0 < r) (hs : 0 < s) :
    Integrable fun u => pulseAt r u - pulseAt s u :=
  ((pulseAt_smooth r).continuous.integrable_of_hasCompactSupport (pulseAt_compact hr)).sub
    ((pulseAt_smooth s).continuous.integrable_of_hasCompactSupport (pulseAt_compact hs))

theorem ramp_deriv (hr : 0 < r) (hs : 0 < s) (t : ℝ) :
    HasDerivAt (ramp r s) (pulseAt r t - pulseAt s t) t := by
  have hc : Continuous fun u => pulseAt r u - pulseAt s u :=
    (pulseAt_smooth r).continuous.sub (pulseAt_smooth s).continuous
  have h := difference_integrable hr hs
  have he : ramp r s = fun t => ramp r s 0 + ∫ u in (0:ℝ)..t, (pulseAt r u - pulseAt s u) := by
    funext t
    have := intervalIntegral.integral_Iic_sub_Iic h.integrableOn (h.integrableOn (s := Iic t))
      (a := (0:ℝ)) (b := t)
    rw [← this]
    simp only [ramp,add_sub_cancel]
  rw [he]
  exact (hc.integral_hasStrictDerivAt 0 t).hasDerivAt.const_add _

theorem ramp_smooth (hr : 0 < r) (hs : 0 < s) : ContDiff ℝ ∞ (ramp r s) := by
  refine contDiff_infty_iff_deriv.mpr ⟨fun t => (ramp_deriv hr hs t).differentiableAt,?_⟩
  rw [funext fun t => (ramp_deriv hr hs t).deriv]
  exact (pulseAt_smooth r).sub (pulseAt_smooth s)

theorem ramp_zero (hr : 0 < r) (hrs : r ≤ s) (h : s/8 ≤ |t|) : ramp r s t = 0 := by
  have hs := hr.trans_le hrs
  have hz (u : ℝ) (hu : s/8 ≤ |u|) : pulseAt r u - pulseAt s u = 0 := by
    rw [pulseAt_zero hr (by linarith),pulseAt_zero hs hu,sub_self]
  rcases le_total t 0 with ht | ht
  · rw [abs_of_nonpos ht] at h
    exact setIntegral_eq_zero_of_forall_eq_zero fun u hu => hz u (by
      have hu' : u ≤ t := hu
      rw [abs_of_nonpos (hu'.trans ht)]
      linarith)
  · rw [abs_of_nonneg ht] at h
    have hall : ramp r s t = ∫ u, (pulseAt r u - pulseAt s u) :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu => hz u (by
        have hu' : t < u := not_le.mp hu
        rw [abs_of_pos (ht.trans_lt hu')]
        linarith)
    rw [hall,integral_sub ((pulseAt_smooth r).continuous.integrable_of_hasCompactSupport (pulseAt_compact hr))
      ((pulseAt_smooth s).continuous.integrable_of_hasCompactSupport (pulseAt_compact hs)),
      pulseAt_mass hr,pulseAt_mass hs,sub_self]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial
