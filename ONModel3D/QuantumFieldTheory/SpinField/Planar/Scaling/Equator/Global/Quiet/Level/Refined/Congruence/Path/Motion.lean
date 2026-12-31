module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Congruence.Path.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Biarc.Meridian
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Both moves act by the physical rotations in the stereographic
chart. The only possible pole lies outside the working disk. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Congruence.Path

open Metric Set Real
open Refined.Latitude (belt widths)
open scoped ComplexConjugate


open Biarc (triple stereo Turn)
open scoped RealInnerProductSpace

variable {φ : ℂ → ℂ} {f : Aim → Aim} {α : ℝ} {z : ℂ}

theorem center (α : ℝ) : tip α = Latitude.center (tan (α/2)) := by
  funext z
  rw [tip,Latitude.center,show (2:ℂ)-tan (α/2)*z = 2*(1-tan (α/2)*z/2) by ring,
    mul_div_mul_left _ _ two_ne_zero]

theorem regular (ha : |α| ≤ 1/100000) (hz : ‖z‖ ≤ 11) :
    2 - (tan (α/2) : ℂ)*z ≠ 0 := by
  intro he
  have h := congrArg norm (sub_eq_zero.mp he)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs] at h
  norm_num at h
  linarith only [h,mul_le_mul (tan_bound ha) hz (norm_nonneg _) (by norm_num)]

def normal (p : Aim) := triple p.v p.w.re p.w.im

theorem height_dot (p : Aim) (z : ℂ) :
    p.height z = ⟪normal p,stereo z⟫ := by
  rw [Aim.height,Biarc.stereo_inner,normal,Biarc.triple_zero,Biarc.triple_one,
    Biarc.triple_two,Complex.mul_re,Complex.conj_re,Complex.conj_im]
  ring

theorem normal_spin (u : Circle) (p : Aim) :
    normal (spin u p) = (Turn.axial u).act (normal p) := by
  simp only [normal,spin,Turn.axial,Turn.longitude,Biarc.triple_zero,Biarc.triple_one,
    Biarc.triple_two,Complex.mul_re,Complex.mul_im,add_comm]

theorem normal_tilt (p : Aim) (ha : |α| ≤ 1/100000) :
    normal (tilt α p) = (Turn.tilt (tan (α/2))).act (normal p) := by
  have hc : cos α ≠ -1 := by
    have h := pow_le_pow_left₀ (abs_nonneg _) ha 2
    rw [sq_abs] at h
    linarith only [one_sub_sq_div_two_le_cos (x := α),h]
  simp only [normal,tilt,Turn.tilt,Turn.meridian,Biarc.triple_zero,Biarc.triple_one,
    Biarc.triple_two,cos_eq_two_mul_tan_half_div_one_sub_tan_half_sq α hc,
    sin_eq_two_mul_tan_half_div_one_add_tan_half_sq α]

theorem Step.height (s : Step φ f) (p : Aim) (z : ℂ) (hz : ‖z‖ ≤ 11) :
    (f p).height (φ z) = p.height z := by
  rw [height_dot,height_dot]
  cases s with
  | turn u =>
    rw [normal_spin,Path.turn,Biarc.stereo_axial]
    exact (Turn.axial u).inner ..
  | tip ha =>
    rw [normal_tilt p ha,center,Biarc.stereo_center (regular ha hz)]
    exact (Turn.tilt _).inner ..

open UniqueCFT.Geometry.Wedge (Motion conjugate)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {ξ : ℝ → H}

theorem Step.motion (s : Step φ f) (h : Corner.Rotations G ξ) :
    ∃ U : Motion H, U G.vacuum = G.vacuum ∧ (∀ T, U (ξ T) = ξ T) ∧
      ∀ A : Set ℂ, IsOpen A → A ⊆ ball 0 11 → Bornology.IsBounded (φ '' A) →
        conjugate U (planeNet G.net A) = planeNet G.net (φ '' A) := by
  cases s with
  | turn u =>
    obtain ⟨U,hv,hξ,hu⟩ := Biarc.axial_action h u
    exact ⟨U,hv,hξ,fun A ho hs _ => hu A ho (isBounded_ball.subset hs)⟩
  | @tip α ha =>
    rw [center]
    obtain ⟨U,hv,hξ,hu⟩ := Biarc.center_action h (tan (α/2))
    refine ⟨U,hv,hξ,fun A ho hs _ => hu A ho (isBounded_ball.subset hs) (fun z hz => ?_)⟩
    exact regular ha (by simpa only [mem_closedBall,dist_zero_right] using
      (closure_ball_subset_closedBall (closure_mono hs hz)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Congruence.Path
end
