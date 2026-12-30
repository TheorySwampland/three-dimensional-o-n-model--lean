module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Latitude.Sandwich
public import UniqueCFT.Entropy.SweepCell
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The positive half of the transverse velocity has circular mean
sin θ / π. Average first over an ordinary angle and then use invariance
of the probability measure under every rotation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Latitude

open Filter Metric Real Set
open Loop (patch)
open UniqueCFT.Entropy.Sweep (magnify)
open UniqueCFT.Entropy.Sweep.ArcLoop (orbit_re orbit_im orbit_norm)
open scoped Topology ComplexConjugate

variable {θ r s t h ε : ℝ} {z w : ℂ}

open MeasureTheory
open UniqueCFT.Entropy.Sweep (orientation)

private theorem bump_exp (θ t : ℝ) :
    bump θ (Circle.exp t) = max (sin θ * sin t) 0 := by
  change max (sin θ * (Circle.exp t : ℂ).im) 0 = _
  rw [Circle.coe_exp,Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin]
  simp only [Complex.add_im,Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,Complex.I_re,
    Complex.I_im,mul_one,zero_mul,add_zero,zero_add]

private theorem wave (ht : θ ∈ belt) :
    (∫ t in -π..π, bump θ (Circle.exp t)) = 2*sin θ := by
  let F (t : ℝ) := bump θ (Circle.exp t)
  have hc : Continuous F := (bump θ).continuous.comp Circle.exp.continuous
  have hs := (sin_pos_belt ht).le
  have hl : (∫ t in -π..0, F t) = ∫ _ in -π..0, (0:ℝ) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le (neg_nonpos.mpr pi_pos.le)] at ht
    exact (bump_exp _ _).trans (max_eq_right (mul_nonpos_of_nonneg_of_nonpos hs
      (sin_nonpos_of_nonpos_of_neg_pi_le ht.2 ht.1)))
  have hu : (∫ t in 0..π, F t) = ∫ t in 0..π, sin θ * sin t := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le pi_pos.le] at ht
    exact (bump_exp _ _).trans (max_eq_left (mul_nonneg hs
      (sin_nonneg_of_nonneg_of_le_pi ht.1 ht.2)))
  change (∫ t in -π..π, F t) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (-π) 0)
    (hc.intervalIntegrable 0 π),hl,hu,intervalIntegral.integral_const_mul,integral_sin]
  simp
  ring

private theorem sweep (ht : θ ∈ belt) (p : Circle) :
    (∫ t in -π..π, bump θ (Circle.exp t * p)) = 2*sin θ := by
  let f (t : ℝ) := bump θ (Circle.exp t)
  have hp : Function.Periodic f (2*π) := fun t => congrArg (bump θ) (Circle.periodic_exp t)
  let s := Complex.arg p
  have he : (fun t => bump θ (Circle.exp t * p)) = fun t => f (t+s) := by
    funext t
    rw [show f (t+s) = bump θ (Circle.exp (t+Complex.arg p)) from rfl,
      Circle.exp_add,Circle.exp_arg]
  have hh := hp.intervalIntegral_add_eq (-π+s) (-π)
  rw [show -π+s+2*π = π+s by ring,show -π+2*π = π by ring] at hh
  rw [he,intervalIntegral.integral_comp_add_right,hh]
  exact wave ht

theorem mean (ht : θ ∈ belt) :
    (∫ p, bump θ p ∂orientation) = sin θ / π := by
  let f (p : Circle) (t : ℝ) := bump θ (Circle.exp t * p)
  have : IsFiniteMeasure (volume.restrict (Ioc (-π) π)) :=
    isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
  have hm : Continuous (Function.uncurry f) := by
    exact (bump θ).continuous.comp ((Circle.exp.continuous.comp continuous_snd).mul continuous_fst)
  have hi : Integrable (Function.uncurry f) (orientation.prod (volume.restrict (Ioc (-π) π))) := by
    refine Integrable.of_bound hm.aestronglyMeasurable 1 (.of_forall fun q => ?_)
    change ‖bump θ (Circle.exp q.2 * q.1)‖ ≤ _
    rw [Real.norm_of_nonneg (bump_range _ _).1]
    exact (bump_range _ _).2
  have ha (p : Circle) : (∫ t in Ioc (-π) π, f p t) = 2*sin θ := by
    rw [← intervalIntegral.integral_of_le (neg_le_self pi_pos.le)]
    exact sweep ht p
  have hb (t : ℝ) : (∫ p, f p t ∂orientation) = ∫ p, bump θ p ∂orientation :=
    integral_mul_left_eq_self (bump θ) (Circle.exp t)
  have he := integral_integral_swap hi
  simp only [ha,hb] at he
  rw [integral_const,probReal_univ,one_smul,setIntegral_const,volume_real_Ioc,
    max_eq_left (sub_nonneg.mpr (neg_le_self pi_pos.le)),smul_eq_mul] at he
  rw [eq_div_iff pi_ne_zero]
  linarith only [he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Latitude
