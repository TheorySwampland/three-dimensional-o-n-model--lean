module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Mean.Convolution
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Smoothing.Radial
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Smooth radial sampling of a magnetic first moment, with an
error controlled by the L¹ translation modulus of the readout.
The radius can be arbitrarily small at fixed source strength. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Mean

open Critical MeasureTheory Set Filter
open QFTInfra.Foundation (Point)
open Stress.Fixed.Construction.Response.Smoothing
  (density smooth_density density_nonneg density_mass density_support density_radial)
open scoped Topology ContDiff

local notation "P" => Point 2

variable {ε s C : ℝ} {x : P} {f : P → ℝ}

def kernel (ε : ℝ) (y : P) := (ε^3)⁻¹ * density (ε⁻¹ • y)

theorem kernel_smooth (ε : ℝ) : ContDiff ℝ ∞ (kernel ε) :=
  contDiff_const.mul (smooth_density.comp (show ContDiff ℝ ∞
    (fun y : P => ε⁻¹ • y) by fun_prop))

theorem kernel_nonneg (hε : 0 < ε) (x : P) : 0 ≤ kernel ε x :=
  mul_nonneg (by positivity) (density_nonneg _)

theorem kernel_size (hε : 0 < ε) (hx : kernel ε x ≠ 0) : ‖x‖ ≤ ε := by
  have h := density_support (subset_tsupport _ (right_ne_zero_of_mul hx))
  rwa [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hε.le),
    inv_mul_le_iff₀ hε,mul_one] at h

theorem kernel_compact (hε : 0 < ε) : HasCompactSupport (kernel ε) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 ε) fun x hx =>
    Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact kernel_size hε hx)

theorem kernel_integrable (hε : 0 < ε) : Integrable (kernel ε) :=
  (kernel_smooth ε).continuous.integrable_of_hasCompactSupport (kernel_compact hε)

theorem kernel_mass (hε : 0 < ε) : (∫ y, kernel ε y) = 1 := by
  have h := Measure.integral_comp_inv_smul_of_nonneg volume density hε.le
  have hd : Module.finrank ℝ P = 3 := by simp [Point]
  rw [hd,smul_eq_mul,density_mass,mul_one] at h
  unfold kernel
  rw [integral_const_mul,h,inv_mul_cancel₀ (by positivity)]

def sample (hε : 0 < ε) (x : P) : RealTest :=
  ((kernel_compact hε).comp_homeomorph (Homeomorph.subRight x)).toSchwartzMap
    ((kernel_smooth ε).comp (contDiff_id.sub contDiff_const))

theorem sample_apply (hε : 0 < ε) (x y : P) : sample hε x y = kernel ε (y-x) := rfl

theorem sample_window (hε : 0 < ε) (x : P) : Collision.Window (sample hε x) :=
  ⟨(kernel_compact hε).comp_homeomorph (Homeomorph.subRight x),fun _ => kernel_nonneg hε _⟩

theorem sample_mass (hε : 0 < ε) (x : P) : (∫ y, sample hε x y) = 1 :=
  (integral_sub_right_eq_self (kernel ε) x).trans (kernel_mass hε)

def profile (φ : Functional) (ε : ℝ) (x : P) := eval φ (fun y => kernel ε (y-x))

theorem profile_bound (φ : Functional) (hε : 0 < ε) (x : P) : |profile φ ε x| ≤ ‖φ‖ := by
  have hi := (measurePreserving_sub_right volume x).integrable_comp_of_integrable (kernel_integrable hε)
  refine (norm φ hi).trans_eq ?_
  change ‖φ‖ * (∫ y, |kernel ε (y-x)|) = ‖φ‖
  simp_rw [abs_of_nonneg (kernel_nonneg hε _)]
  rw [integral_sub_right_eq_self,kernel_mass hε,mul_one]

theorem profile_continuous (φ : Functional) (hε : 0 < ε) : Continuous (profile φ ε) := by
  unfold profile
  simp_rw [eval_slide φ (kernel_integrable hε)]
  exact φ.continuous.comp (slide_continuous _)

theorem profile_read {Q : FieldLaw 2} {Δ c : ℝ}
    {hu : Stress.UnitCovariance (Q.map fun w => c • w) Δ}
    {X : Lp ℝ 2 Q.toMeasure} {φ : Functional} (h : Law hu X φ) (hε : 0 < ε) (x : P) :
    profile φ ε x = Ward.atField X (reading hu (sample hε x)) := by
  let F := compact (sample hε x) (sample_window hε x).1
  change eval φ F.val = _
  rw [apply φ (integrable F)]
  exact h.reads F

theorem profile_integrable (φ : Functional) (hε : 0 < ε) (hf : Integrable f) :
    Integrable (fun x => f x * profile φ ε x) := by
  refine (hf.norm.mul_const ‖φ‖).mono'
    (hf.aestronglyMeasurable.mul (profile_continuous φ hε).aestronglyMeasurable) (.of_forall fun x => ?_)
  rw [norm_mul,Real.norm_eq_abs (profile φ ε x)]
  exact mul_le_mul_of_nonneg_left (profile_bound _ hε _) (norm_nonneg _)

theorem profile_error (φ : Functional) (hε : 0 < ε) (hf : Integrable f)
    (h : ∀ x : P, ‖x‖ ≤ ε → |eval φ (fun y => f (y-x)) - eval φ f| ≤ C) :
    |(∫ x, f x * profile φ ε x) - eval φ f| ≤ C := by
  let G := fun x => eval φ (fun y => f (y-x))
  have hi : Integrable (fun x => kernel ε x * G x) := by
    have hi := φ.integrable_comp (slide_integrable (kernel_integrable hε) (hf.toL1 f))
    refine hi.congr (.of_forall fun x => ?_)
    dsimp only [G]
    rw [map_smul,smul_eq_mul,← eval_slide]
  have hj := (kernel_integrable hε).mul_const (eval φ f)
  have hh := (kernel_integrable hε).mul_const C
  unfold profile
  rw [exchange φ hf (kernel_integrable hε)]
  have he : (∫ x, kernel ε x * eval φ f) = eval φ f := by rw [integral_mul_const,kernel_mass hε,one_mul]
  refine (show |(∫ x, kernel ε x * G x) - eval φ f| ≤ C from ?_)
  conv_lhs => rhs; rhs; rw [← he]
  rw [← integral_sub hi hj]
  refine (abs_integral_le_integral_abs.trans (integral_mono (hi.sub hj).abs hh (fun x => ?_))).trans_eq
    (by rw [integral_mul_const,kernel_mass hε,one_mul])
  rw [Pi.sub_apply,← mul_sub,abs_mul,abs_of_nonneg (kernel_nonneg hε x)]
  by_cases hx : kernel ε x = 0
  · rw [hx,zero_mul,zero_mul]
  exact mul_le_mul_of_nonneg_left (h x (kernel_size hε hx)) (kernel_nonneg hε x)

theorem profile_limit (φ : Functional) (hf : Integrable f) :
    Tendsto (fun ε => ∫ x, f x * profile φ ε x) (𝓝[>] 0) (𝓝 (eval φ f)) := by
  refine Metric.tendsto_nhds.mpr fun δ hδ => ?_
  have ht := (φ.continuous.comp (slide_continuous (hf.toL1 _))).continuousAt (x := 0)
  obtain ⟨r,hr,hb⟩ := Metric.continuousAt_iff.mp ht _ (half_pos hδ)
  filter_upwards [Ioo_mem_nhdsGT hr] with ε hε
  rw [Real.dist_eq]
  refine (profile_error φ hε.1 hf (C := δ/2) (fun x hx => ?_)).trans_lt (half_lt_self hδ)
  specialize hb (x := x) (by rw [dist_zero_right]; exact hx.trans_lt hε.2)
  rw [Function.comp_apply,Function.comp_apply,slide_zero,Real.dist_eq] at hb
  rw [eval_slide φ hf,apply φ hf]
  exact hb.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Mean
end
