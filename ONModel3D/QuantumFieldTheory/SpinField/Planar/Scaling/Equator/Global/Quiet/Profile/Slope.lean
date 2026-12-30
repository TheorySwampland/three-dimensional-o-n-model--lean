module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Smooth
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Spread
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Fixed
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Standard
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Near a homogeneous cluster the increments of the level are linear
in the logarithmic length. A test of mean zero then reads its first
moment times twice the dimension. In particular the logarithmic slope
of the smooth unit is close to the dimension. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile

open Critical Critical.Interaction NonGaussian MeasureTheory Filter Set Real
open NonGaussian.Threshold (axial)
open Stress.Fixed.Construction.Response (mesh)
open Uniqueness (Realizes)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {P : FieldLaw 2} {F : Set (FieldLaw 2)} {Δ : ℝ} {t : ℕ → ℝ} {f : ℝ → ℝ}

theorem width_exp : Tendsto (fun t : ℝ => (width t : ℝ) / exp t) atTop (𝓝 1) :=
  (tendsto_nat_ceil_div_atTop (R := ℝ)).comp tendsto_exp_atTop

theorem width_grows (ht : Tendsto t atTop atTop) : Tendsto (fun i => width (t i)) atTop atTop :=
  tendsto_natCast_atTop_iff.mp (tendsto_atTop_mono (fun i => Nat.le_ceil (exp (t i)))
    (tendsto_exp_atTop.comp ht))

theorem width_shift (ht : Tendsto t atTop atTop) (v : ℝ) :
    Tendsto (fun i => (width (t i - v) : ℝ) / width (t i)) atTop (𝓝 (exp (-v))) := by
  have h₁ := width_exp.comp (tendsto_atTop_add_const_right atTop (-v) ht)
  have h₂ := (h₁.div (width_exp.comp ht) one_ne_zero).const_mul (exp (-v))
  rw [div_one,mul_one] at h₂
  refine h₂.congr fun i => ?_
  have hw : (width (t i) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (width_pos _).ne'
  simp only [Function.comp_apply,Pi.div_apply,← sub_eq_add_neg]
  rw [exp_sub,exp_neg]
  field_simp

variable (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
include hν hS hp

theorem level_limit (hP : P ∈ clusterLaws ν S p) (hs : Scales P Δ) (ht : Tendsto t atTop atTop)
    (hl : Tendsto (fun i => law ν S (probeUnit ν S p) (mesh (width (t i)))) atTop (𝓝 P)) (v : ℝ) :
    Tendsto (fun i => level ν (t i - v) - level ν (t i)) atTop (𝓝 (2*Δ*v)) := by
  obtain ⟨_,hg⟩ := Rigid.Growth.of_twist hν Current.bounded_twist
  have hu := hg.unit hν hS hp hP
  have hn (i : ℕ) : 0 < width (t i) := width_pos _
  have hl' : Tendsto (fun i => law ν S (probeUnit ν S p) (reciprocal (width (t i)) (hn i)))
      atTop (𝓝 P) := hl.congr fun i => by rw [Sphere.Barrier.integer_eq (hn i)]
  have h₁ := Rigid.tendsto_axial hν hS hp hn (width_grows ht) hl' (exp_pos (-v)) (width_shift ht v)
  have h₂ := Rigid.tendsto_axial hν hS hp hn (width_grows ht) hl' one_pos
    (m := fun i => width (t i)) (tendsto_const_nhds.congr fun i =>
      (div_self (Nat.cast_ne_zero.mpr (hn i).ne')).symm)
  have hq := (h₁.div h₂ (by positivity)).log (div_pos (mul_pos two_pos (by
    rw [Rigid.line_of_scales hν hS hp hP hs _ (exp_pos _)]; positivity)) (by positivity)).ne'
  have he : log (2 * Rigid.line P (exp (-v)) / (2 * Rigid.line P 1)) = 2*Δ*v := by
    rw [Rigid.line_of_scales hν hS hp hP hs _ (exp_pos _),mul_div_mul_left _ _ two_ne_zero,
      mul_div_cancel_left₀ _ hu.ne',log_rpow (exp_pos _),log_exp]
    ring
  rw [he] at hq
  refine hq.congr fun i => ?_
  have ha (r : ℕ) (hr : 0 < r) : 0 < axial ν r := by
    obtain ⟨a,ha,h⟩ := hg.anchor
    exact (mul_pos ha (div_pos (Threshold.boxSum_pos hν r) (by positivity))).trans_le (h r hr)
  have hf : 0 < Rigid.factor ν S p (width (t i)) (hn i) := pow_pos (Subtype.property _) 2
  have hx := ha _ (width_pos (t i - v))
  have hy := ha _ (hn i)
  simp only [Pi.div_apply]
  rw [mul_div_mul_left _ _ hf.ne',log_div hx.ne' hy.ne',level,level,log_div hx.ne' two_ne_zero,
    log_div hy.ne' two_ne_zero]
  ring

theorem smooth_limit (hP : P ∈ clusterLaws ν S p) (hs : Scales P Δ) (ht : Tendsto t atTop atTop)
    (hl : Tendsto (fun i => law ν S (probeUnit ν S p) (mesh (width (t i)))) atTop (𝓝 P))
    (hf : Continuous f) (hc : HasCompactSupport f) (hz : (∫ v, f v) = 0)
    (hs' : ∀ v, 1 < |v| → f v = 0) :
    Tendsto (fun i => smooth ν f (t i)) atTop (𝓝 (2*Δ*∫ v, f v * v)) := by
  obtain ⟨C,hC,h⟩ := level_near hν
  have he (i : ℕ) : smooth ν f (t i) = ∫ v, f v * (level ν (t i-v) - level ν (t i)) := by
    simp_rw [mul_sub]
    rw [integral_sub (smooth_integrable hν hf hc (t i))
      ((hf.integrable_of_hasCompactSupport hc).mul_const _),integral_mul_const,hz,zero_mul,sub_zero]
    rfl
  simp_rw [he]
  rw [show 2*Δ*(∫ v, f v * v) = ∫ v, f v * (2*Δ*v) by
    rw [← integral_const_mul]; exact integral_congr_ae (.of_forall fun v => by ring)]
  refine tendsto_integral_of_dominated_convergence (fun v => (C+3/2)*|f v|) (fun i => ?_)
    ((hf.abs.integrable_of_hasCompactSupport hc.abs).const_mul _) (fun i => .of_forall fun v => ?_)
    (.of_forall fun v => (level_limit hν hS hp hP hs ht hl v).const_mul _)
  · exact hf.aestronglyMeasurable.mul (((measurable_level ν).comp
      (measurable_const.sub measurable_id)).sub_const _).aestronglyMeasurable
  · rw [Real.norm_eq_abs,abs_mul,mul_comm]
    rcases le_or_gt |v| 1 with hv | hv
    · refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      have hx := h (t i) (-v)
      rw [abs_neg,← sub_eq_add_neg] at hx
      linarith only [hx,hv]
    · rw [hs' v hv,abs_zero,mul_zero,mul_zero]

omit hν hS hp in
theorem bump_deriv_moment : ∫ v, deriv bump v * v = -1 := by
  have hd := bump_smooth.differentiable (by simp)
  have hb := bump_smooth.continuous
  have hd' : Continuous (deriv bump) := bump_smooth.continuous_deriv (by simp)
  have h := integral_mul_deriv_eq_deriv_mul_of_integrable (u := fun v : ℝ => v) (v := bump)
    (u' := fun _ => 1) (v' := deriv bump) (fun v _ => hasDerivAt_id v) (fun v _ => (hd v).hasDerivAt)
    ((continuous_id.mul hd').integrable_of_hasCompactSupport bump_compact.deriv.mul_left)
    ((continuous_const.mul hb).integrable_of_hasCompactSupport bump_compact.mul_left)
    ((continuous_id.mul hb).integrable_of_hasCompactSupport bump_compact.mul_left)
  simp only [one_mul,bump_integral] at h
  rw [← h]
  exact integral_congr_ae (.of_forall fun v => mul_comm _ _)

omit hν hS hp in
theorem bump_deriv_zero : ∫ v, deriv bump v = 0 :=
  integral_eq_zero_of_hasDerivAt_of_integrable
    (fun v => (bump_smooth.differentiable (by simp) v).hasDerivAt)
    ((bump_smooth.continuous_deriv (by simp)).integrable_of_hasCompactSupport bump_compact.deriv)
    (bump_smooth.continuous.integrable_of_hasCompactSupport bump_compact)

omit hν hS hp in
theorem bump_deriv_support {v : ℝ} (hv : 1 < |v|) : deriv bump v = 0 := by
  have h : bump =ᶠ[𝓝 v] fun _ => 0 := by
    filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hv] with w hw
    exact bump_support hw
  rw [h.deriv_eq,deriv_const]

/-- The smooth level falls with twice the dimension of the limit law. -/
theorem slope_limit (hP : P ∈ clusterLaws ν S p) (hs : Scales P Δ) (ht : Tendsto t atTop atTop)
    (hl : Tendsto (fun i => law ν S (probeUnit ν S p) (mesh (width (t i)))) atTop (𝓝 P)) :
    Tendsto (fun i => smooth ν (deriv bump) (t i)) atTop (𝓝 (-(2*Δ))) := by
  have h := smooth_limit hν hS hp hP hs ht hl (bump_smooth.continuous_deriv (by simp))
    bump_compact.deriv bump_deriv_zero fun _ => bump_deriv_support
  rwa [bump_deriv_moment,mul_neg_one] at h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile
