module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.Linarith

/-! The horizontal sides of a strip have the same integral when
there is a Gaussian bound in the horizontal coordinate. Continuity
on the closed strip suffices at the boundary. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist

open Complex Filter MeasureTheory Set
open scoped Topology Interval

variable {F : ℂ → ℂ} {h B : ℝ}

structure Decay (F : ℂ → ℂ) (h B : ℝ) : Prop where
  pos : 0 < h
  cont : ContinuousOn F {z | z.im ∈ Icc 0 h}
  hol : DifferentiableOn ℂ F {z | z.im ∈ Ioo 0 h}
  bound : ∀ z, z.im ∈ Icc 0 h → ‖F z‖ ≤ Real.exp (-(1/2)*z.re^2)*B

namespace Decay

theorem edge (d : Decay F h B) {y : ℝ} (hy : y ∈ Icc 0 h) :
    Integrable (fun x : ℝ => F (x + y*I)) := by
  apply ((integrable_exp_neg_mul_sq (half_pos one_pos)).mul_const B).mono'
  · have hc : Continuous (fun x : ℝ => F (x+y*I)) :=
      d.cont.comp_continuous (continuous_ofReal.add continuous_const) (fun x => by simpa using hy)
    exact hc.aestronglyMeasurable
  exact .of_forall fun x => by simpa using d.bound (x+y*I) (by simpa using hy)

theorem side (d : Decay F h B) {u : ℝ → ℝ} (hu : Tendsto (fun t => |u t|) atTop atTop) :
    Tendsto (fun t => ∫ y : ℝ in 0..h, F (u t + y*I)) atTop (𝓝 0) := by
  have he := Real.tendsto_exp_atBot.comp
    ((tendsto_neg_atTop_atBot.comp ((tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp hu)).atBot_div_const
      (by norm_num : (0:ℝ) < 2))
  have hl := (he.mul_const B).mul_const |h-0|
  simp only [Function.comp_def,zero_mul,sq_abs] at hl
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) (.of_forall fun t => ?_) hl
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro y hy
  rw [uIoc_of_le d.pos.le] at hy
  have hh := d.bound (u t+y*I) (by simpa using (show y ∈ Icc 0 h from ⟨hy.1.le,hy.2⟩))
  simpa [div_eq_mul_inv,mul_comm] using hh

theorem box (d : Decay F h B) (r : ℝ) :
    (∫ x : ℝ in -r..r, F (x + (0:ℝ)*I)) - (∫ x : ℝ in -r..r, F (x + h*I)) +
    I • (∫ y : ℝ in 0..h, F (r+y*I)) - I • (∫ y : ℝ in 0..h, F (-r+y*I)) = 0 := by
  rw [← ofReal_neg]
  apply integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn F ⟨-r,0⟩ ⟨r,h⟩
  · apply d.cont.mono
    intro z hz
    exact (uIcc_of_le d.pos.le ▸ (mem_reProdIm.mp hz).2 : z.im ∈ Icc 0 h)
  apply d.hol.mono
  intro z hz
  have h' : z.im ∈ Ioo (min 0 h) (max 0 h) := (mem_reProdIm.mp hz).2
  rwa [min_eq_left d.pos.le,max_eq_right d.pos.le] at h'

theorem integral (d : Decay F h B) :
    (∫ x : ℝ, F (x+(0:ℝ)*I)) = ∫ x : ℝ, F (x+h*I) := by
  have h₁ := intervalIntegral_tendsto_integral (d.edge (left_mem_Icc.mpr d.pos.le))
    tendsto_neg_atTop_atBot tendsto_id
  have h₂ := intervalIntegral_tendsto_integral (d.edge (right_mem_Icc.mpr d.pos.le))
    tendsto_neg_atTop_atBot tendsto_id
  have hr := d.side (u := id) tendsto_abs_atTop_atTop
  have hl := d.side (u := Neg.neg) (tendsto_abs_atBot_atTop.comp tendsto_neg_atTop_atBot)
  have hm := ((h₁.sub h₂).add (hr.const_smul I)).sub (hl.const_smul I)
  simp only [id_eq,ofReal_neg,d.box,smul_zero,add_zero,sub_zero] at hm
  exact sub_eq_zero.mp (tendsto_nhds_unique hm tendsto_const_nhds)

end Decay
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist
