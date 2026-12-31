module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Pencil.Advance
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The buffer rim advances strictly in the part visible inside the physical disks. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Pencil

open Real Set Metric Biarc Filter
open Latitude (widths belt)
open scoped Pointwise RealInnerProductSpace Topology

variable {a r u θ s b v d : ℝ} {w z : ℂ} {x : Space}

theorem inward_bound (r : ℝ) (x : Space) : |inward r x| ≤ ‖x‖ := by
  have he : x 0 ^ 2 + x 2 ^ 2 ≤ ‖x‖^2 := by
    rw [← real_inner_self_eq_norm_sq,Biarc.dot,Matrix.vec3_dotProduct]
    change x 0 ^ 2+x 2 ^ 2 ≤ x 0*x 0+x 1*x 1+x 2*x 2
    linarith only [sq_nonneg (x 1)]
  rw [← sq_le_sq₀ (abs_nonneg _) (norm_nonneg _),sq_abs]
  have hi : inward r x ^ 2 + radial r x ^ 2 = x 0 ^ 2+x 2 ^ 2 := by
    unfold inward radial
    linear_combination (x 0 ^ 2+x 2 ^ 2)*(sin_sq_add_cos_sq r)
  linarith only [he,hi,sq_nonneg (radial r x)]

theorem inward_diff (r : ℝ) (x y : Space) : |inward r x-inward r y| ≤ ‖x-y‖ := by
  rw [show inward r x-inward r y = inward r (x-y) by
    simp only [inward,PiLp.sub_apply]
    ring]
  exact inward_bound r _

private theorem sine_change (hr : r ∈ widths) (hs : s ∈ widths) (he : r < s) :
    85/100*(s-r) ≤ sin s-sin r := by
  obtain ⟨t,ht,hd⟩ := exists_hasDerivAt_eq_slope sin _ he continuous_sin.continuousOn
    (fun x _ => hasDerivAt_sin x)
  have ht' : t ∈ widths := ⟨hr.1.trans ht.1,ht.2.trans hs.2⟩
  rw [← (eq_div_iff (sub_pos.mpr he).ne').mp hd]
  exact mul_le_mul_of_nonneg_right (band ht').cos_range.1 (sub_pos.mpr he).le

theorem rim_move (ha : Small a) (ht : θ ∈ belt) (hr : r ∈ widths)
    (hs : s ∈ widths) (he : r < s) (hz : ‖z‖ ≤ 281/1000)
    (hi : -(a^11) ≤ inward r (stereo (orbit (θ,r) • z))) :
    orbit (θ,s) • z ∈ rim a s := by
  let x := stereo (orbit (θ,r) • z)
  let y := stereo (orbit (θ,s) • z)
  have hx : 7/10 ≤ x 0 := by
    have hu := orbit_range ht hr
    have hv : ‖orbit (θ,r) • z‖ ≤ 7/10 := by
      rw [norm_smul,Real.norm_of_nonneg (by linarith only [hu.1])]
      exact (mul_le_mul hu.2 hz (norm_nonneg _) (by norm_num)).trans (by norm_num)
    rw [show x 0 = _ from stereo_zero _,le_div_iff₀ (by positivity)]
    linarith only [pow_le_pow_left₀ (norm_nonneg _) hv 2]
  have hw := (abs_le.mp ((inward_diff s y x).trans (physical_change ht hr hs he hz))).1
  change -(a^11) < inward s y
  change -(a^11) ≤ inward r x at hi
  unfold inward at *
  rcases le_total 0 (x 2) with h|h
  · have hu : 0 ≤ cos r - cos s := by
      linarith only [(cosine_difference (band hr) (band hs) he).1,he]
    linarith only [hw,hi,he,mul_nonneg hu h,mul_le_mul (sine_change hr hs he) hx
      (by norm_num) (by linarith only [he,sine_change hr hs he])]
  have hu := (band hs).cos_range.1
  have hp := ha.1
  linarith only [hw,mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ cos s by linarith only [hu]) h,
    mul_le_mul (band hs).sin_range.1 hx (by norm_num)
      (by linarith only [(band hs).sin_range.1]),hs.2,hr.1,show 0 ≤ a^11 by positivity]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Pencil
end
