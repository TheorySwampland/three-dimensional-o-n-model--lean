module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Shoulder.Pin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The physical tip is exactly the base of a meridian
frame. Resolve the two possible latitudes using the sign of
the projection onto that meridian. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Shoulder

open Set Real Biarc
open Tip (east northward altitude)
open Bow.Fan (Data along across)
open Terminal (sign)
open scoped RealInnerProductSpace

variable {θ d r b : ℝ} {y : Space}

def factor (θ r : ℝ) (x : ℂ) :=
  4*Level.orbit (θ,r)/(4+‖Level.orbit (θ,r) • x‖^2)

theorem factor_pos (h : Data θ d r) (x : ℂ) : 0 < factor θ r x := by
  have ho := orbit_pos (z := (θ,r)) ⟨h.base,h.radius⟩
  unfold factor
  positivity

theorem projected (θ r b : ℝ) (x : ℂ) :
    east b (scaled θ r x) = factor θ r x * along x b ∧
    northward b (scaled θ r x) = factor θ r x * across x b := by
  simp only [scaled,east,northward,stereo_one,stereo_two,factor,along,across,Complex.smul_re,
    Complex.smul_im,smul_eq_mul]
  constructor <;> ring

theorem azimuth (h : Data θ d r) (e : Bool)
    (hy : ‖y‖ = 1) (hn : northward b y = 0) (ha : altitude d b y = cos r)
    (he : 0 ≤ sign e (east b y)) :
    cos d*east b y - sin d*y 0 = sign e (sin r) := by
  have hh := Tip.east_unit b y hy
  rw [hn,zero_pow two_ne_zero,add_zero] at hh
  have hs : (cos d*east b y - sin d*y 0)^2 = sin r^2 := by
    have hz := congrArg (fun x : ℝ => x^2) ha
    dsimp only [altitude] at hz
    linear_combination (y 0^2+east b y^2)*sin_sq_add_cos_sq d +
      hh - hz - sin_sq_add_cos_sq r
  have hc : 0 ≤ cos d := by linarith only [h.cosine]
  have hp := sin_nonneg_of_nonneg_of_le_pi h.turn.1.le
    (by linarith only [h.turn.2,pi_gt_three])
  have hw : |y 0| ≤ 1 := by
    rw [← sq_le_sq₀ (abs_nonneg _) zero_le_one,sq_abs]
    linarith only [hh,sq_nonneg (east b y)]
  have hu : |sin d*y 0| ≤ 1/1000 := by
    rw [abs_mul,abs_of_nonneg hp]
    exact (mul_le_of_le_one_right hp hw).trans ((sin_le h.turn.1.le).trans h.turn.2)
  have hr := (Tip.radius_bounds h.radius).1
  cases e
  · change 0 ≤ -east b y at he
    change _ = -sin r
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp hs).resolve_left (by
      linarith only [mul_nonpos_of_nonneg_of_nonpos hc (neg_nonneg.mp he),hr,(abs_le.mp hu).1])
  change 0 ≤ east b y at he
  exact (sq_eq_sq_iff_eq_or_eq_neg.mp hs).resolve_right (by
    linarith only [mul_nonneg hc he,hr,(abs_le.mp hu).2])

def meridian (e : Bool) (d r b : ℝ) :=
  Tip.seamFrame (show (1:ℝ)^2 = 1 by norm_num) (d+sign e r) b

theorem meridian_base (h : Data θ d r) (e : Bool) (hy : ‖y‖ = 1)
    (hn : northward b y = 0) (ha : altitude d b y = cos r)
    (he : 0 ≤ sign e (east b y)) : (meridian e d r b).base = y := by
  have ht := azimuth h e hy hn ha he
  have hi := Biarc.chord (meridian e d r b).norm_base hy
  rw [meridian,Tip.seam_dot] at hi
  have hm : altitude (d+sign e r) b y = 1 := by
    unfold altitude at ha ⊢
    cases e
    · change _ = -sin r at ht
      change cos (d+ -r)*y 0+sin (d+ -r)*east b y = 1
      rw [cos_add,sin_add,cos_neg,sin_neg]
      linear_combination cos r*ha - sin r*ht + sin_sq_add_cos_sq r
    change _ = sin r at ht
    change cos (d+r)*y 0+sin (d+r)*east b y = 1
    rw [cos_add,sin_add]
    linear_combination cos r*ha + sin r*ht + sin_sq_add_cos_sq r
  rw [hm,sub_self] at hi
  symm
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (by
    unfold meridian
    linarith only [hi])))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Shoulder
end
