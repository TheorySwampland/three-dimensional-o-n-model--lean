module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Terminal.Net
import Mathlib.Tactic.Linarith

/-! Each circle meets a disk in at most four graphs with bounded slope. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal

open Set Metric
open Refined.Boundary (Net)

variable {E F : Set ℂ} {s a b t r R x y u v : ℝ} {z w c p : ℂ}


private theorem slope (h : x^2+y^2 = u^2+v^2) (hy : |x| ≤ y) (hv : |u| ≤ v) :
    |y-v| ≤ |x-u| := by
  rcases (add_nonneg ((abs_nonneg _).trans hy) ((abs_nonneg _).trans hv)).eq_or_lt with he|he
  · rw [show y-v = 0 by linarith only [hy,hv,he,abs_nonneg x,abs_nonneg u],abs_zero]
    exact abs_nonneg _
  apply le_of_mul_le_mul_right _ he
  have ha : (y-v)*(y+v) = (u-x)*(x+u) := by linarith only [h]
  rw [← abs_of_pos he,← abs_mul,ha,abs_mul,abs_sub_comm u x,abs_of_pos he]
  exact mul_le_mul_of_nonneg_left ((abs_add_le ..).trans (add_le_add hy hv)) (abs_nonneg _)

private theorem squares (hz : z ∈ sphere c r) :
    (z.re-c.re)^2 + (z.im-c.im)^2 = r^2 := by
  rw [← mem_sphere.mp hz,dist_eq_norm,Complex.sq_norm,Complex.normSq_apply,
    Complex.sub_re,Complex.sub_im,pow_two,pow_two]

theorem sphere_net (c p : ℂ) (r : ℝ) (hs : 0 < s) (hr : s ≤ R) :
    ShortAt (sphere c r ∩ closedBall p R) s (20*R) := by
  let T := sphere c r ∩ closedBall p R
  have hx (z : ℂ) (hz : z ∈ T) : |z.re-p.re| ≤ R := by
    rw [← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans ((dist_eq_norm ..).symm.trans_le (mem_closedBall.mp hz.2))
  have hy (z : ℂ) (hz : z ∈ T) : |z.im-p.im| ≤ R := by
    rw [← Complex.sub_im]
    exact (Complex.abs_im_le_norm _).trans ((dist_eq_norm ..).symm.trans_le (mem_closedBall.mp hz.2))
  have up (e : ℝ) (he : e^2=1) :
      ShortAt (T ∩ {z | |z.re-c.re| ≤ e*(z.im-c.im)}) s (5*R) := by
    refine interval_net (b := p.re) hs hr Complex.re (fun _ h => hx _ h.1) ?_
    intro z hz w hw
    have hd := slope (by rw [mul_pow,mul_pow,he,one_mul,one_mul,
      squares hz.1.1,squares hw.1.1]) hz.2 hw.2
    rw [← mul_sub,sub_sub_sub_cancel_right,sub_sub_sub_cancel_right,abs_mul,
      show |e| = 1 by rw [←Real.sqrt_sq_eq_abs,he,Real.sqrt_one],one_mul] at hd
    rw [dist_eq_norm]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    rw [Complex.sub_re,Complex.sub_im]
    linarith only [hd]
  have side (e : ℝ) (he : e^2=1) :
      ShortAt (T ∩ {z | |z.im-c.im| ≤ e*(z.re-c.re)}) s (5*R) := by
    refine interval_net (b := p.im) hs hr Complex.im (fun _ h => hy _ h.1) ?_
    intro z hz w hw
    have hd := slope (by rw [mul_pow,mul_pow,he,one_mul,one_mul,
      add_comm, squares hz.1.1,add_comm _ ((w.re-c.re)^2),squares hw.1.1]) hz.2 hw.2
    rw [← mul_sub,sub_sub_sub_cancel_right,sub_sub_sub_cancel_right,abs_mul,
      show |e| = 1 by rw [←Real.sqrt_sq_eq_abs,he,Real.sqrt_one],one_mul] at hd
    rw [dist_eq_norm]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    rw [Complex.sub_re,Complex.sub_im]
    linarith only [hd]
  have h₁ := (up 1 (by norm_num)).union (up (-1) (by norm_num)) hs
  have h₂ := (side 1 (by norm_num)).union (side (-1) (by norm_num)) hs
  refine (h₁.union h₂ hs).mono ?_ (by linarith only)
  intro z hz
  simp only [mem_union,mem_inter_iff,mem_ofPred_eq,one_mul,neg_one_mul]
  rcases le_total |z.re-c.re| |z.im-c.im| with h|h
  · left
    rw [show |z.im-c.im| = max (z.im-c.im) (-(z.im-c.im)) from abs_eq_max_neg,le_max_iff] at h
    exact h.imp (fun hu => ⟨hz,hu⟩) (fun hu => ⟨hz,hu⟩)
  right
  rw [show |z.re-c.re| = max (z.re-c.re) (-(z.re-c.re)) from abs_eq_max_neg,le_max_iff] at h
  exact h.imp (fun hu => ⟨hz,hu⟩) (fun hu => ⟨hz,hu⟩)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal
end
