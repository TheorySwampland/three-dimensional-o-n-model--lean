module

public import UniqueCFT.Entropy.Loop.Annulus
public import UniqueCFT.Entropy.Inner.Far.Frame
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The two differences of the three-quarter sweeps lie on opposite
sides of the common diagonal. Their separation leaves a strip where
the overlap agrees with the entire annulus. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Price.Pole

open Set Metric Real
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open ArcLoop (Gap long₁ long₂ long₁_eq long₂_eq)

variable {d r : ℝ} {z w : ℂ}

def frame (z : ℂ) := rotation (Circle.exp (-(π/4))) z

private theorem unroll (z : ℂ) : rotation (Circle.exp (π/4)) (frame z) = z := by
  rw [frame,rotation_apply,rotation_apply,← mul_assoc,← Circle.coe_mul,
    ← Circle.exp_add,add_neg_cancel]
  simp

private theorem project (h : dist (frame z) w < r) :
    |z.re - √2/2*(w.re-w.im)| < r := by
  rw [dist_eq_norm] at h
  have h₁ := (Inner.Far.along_le_norm (π/4) (frame z-w)).trans_lt h
  rw [← Inner.Far.rotation_along,map_sub,unroll,Complex.sub_re,
    Inner.Far.rotation_along,Inner.Far.along,cos_pi_div_four,sin_pi_div_four,
    ← mul_sub] at h₁
  exact h₁

private theorem width (hr : 0 < r) (hd : 2*r ≤ d) {v : ℝ} (hv : d ≤ v) :
    r+1/8*r ≤ √2/2*v := by
  have hc : 9/16 ≤ √2/2 := by
    have h := Real.sqrt_nonneg 2
    nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),h]
  have hp : 0 ≤ v := by linarith only [hr,hd,hv]
  linarith only [hd,hv,mul_le_mul_of_nonneg_right hc hp]

theorem right (hr : 0 < r) (hd : 2*r ≤ d)
    (hz : frame z ∈ long₂ d r \ long₁ d r) : 1/8*r ≤ z.re := by
  have hd' := (mul_pos zero_lt_two hr).trans_le hd
  have h : frame z ∈ swept r (quarter (d/2) 1 (-1)) := by
    rw [long₁_eq hd',long₂_eq hd'] at hz
    simp only [arc,neg_neg,swept_union,mem_union,mem_sdiff] at hz
    tauto
  obtain ⟨w,⟨hw,hx,hy⟩,hp⟩ := mem_swept.mp h
  rw [show 2*(d/2) = d by ring] at hw
  rw [one_mul] at hx
  rw [neg_one_mul] at hy
  have hv : d ≤ w.re-w.im := by
    rw [← hw]
    refine (Complex.norm_le_abs_re_add_abs_im w).trans_eq ?_
    rw [abs_of_nonneg hx,abs_of_nonpos (neg_nonneg.mp hy),sub_eq_add_neg]
  linarith only [width hr hd hv,(abs_lt.mp (project hp)).1]

theorem left (hr : 0 < r) (hd : 2*r ≤ d)
    (hz : frame z ∈ long₁ d r \ long₂ d r) : z.re ≤ -(1/8*r) := by
  have hd' := (mul_pos zero_lt_two hr).trans_le hd
  have h : frame z ∈ swept r (quarter (d/2) (-1) 1) := by
    rw [long₁_eq hd',long₂_eq hd'] at hz
    simp only [arc,neg_neg,swept_union,mem_union,mem_sdiff] at hz
    tauto
  obtain ⟨w,⟨hw,hx,hy⟩,hp⟩ := mem_swept.mp h
  rw [show 2*(d/2) = d by ring] at hw
  rw [one_mul] at hy
  rw [neg_one_mul] at hx
  have hv : d ≤ -w.re+w.im := by
    rw [← hw]
    refine (Complex.norm_le_abs_re_add_abs_im w).trans_eq ?_
    rw [abs_of_nonneg hy,abs_of_nonpos (neg_nonneg.mp hx)]
  linarith only [width hr hd hv,(abs_lt.mp (project hp)).2]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Price.Pole
end
