module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Slit.Curve
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Normalization places the moving columns and distant readings
in fixed planar balls, with a uniform physical gap. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Slit

open Set Real Metric
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Arm.Opening.Guard (spot spot_le le_spot)

variable {f : Curve} {t d w s : ℝ}

private theorem reciprocal_radius (t d : ℝ) : exp (-t) * (exp t*d) = d := by
  rw [← mul_assoc,← exp_add,neg_add_cancel,exp_zero,one_mul]

theorem column_normalize (hd : 0 < d) {z : ℂ} (hz : z ∈ Column f w (exp t*d)) :
    exp (-t) • z ∈ Column f w d := by
  let α := exp (-t)
  let R := exp t*d
  have hα : 0 < α := exp_pos _
  have hR : 0 < R := mul_pos (exp_pos t) hd
  have hrec : α*R = d := reciprocal_radius t d
  have harg : α*z.im/d = z.im/R := by
    rw [← hrec]
    field_simp [hα.ne',hR.ne']
  have hline : f.line d (α*z.im) = α * f.line R z.im := by
    rw [Curve.line,Curve.line,harg,← mul_assoc,hrec]
  obtain ⟨hRe,hIm⟩ := hz
  constructor
  · change |(α • z).re-f.line d (α • z).im| ≤ w*d
    simp only [Complex.smul_re,Complex.smul_im,smul_eq_mul,hline,← mul_sub,abs_mul,abs_of_pos hα]
    have h := mul_le_mul_of_nonneg_left hRe hα.le
    change α*|z.re-f.line R z.im| ≤ α*(w*R) at h
    rwa [mul_left_comm α w,hrec] at h
  · change |(α • z).im| ≤ 2*d
    rw [Complex.smul_im,smul_eq_mul,abs_mul,abs_of_pos hα]
    have h := mul_le_mul_of_nonneg_left hIm hα.le
    change α*|z.im| ≤ α*(2*R) at h
    rwa [mul_left_comm α (2:ℝ),hrec] at h

theorem column_ball (hd : 0 < d) (hw : w < 1) {z : ℂ} (hz : z ∈ Column f w d) :
    z ∈ closedBall (0:ℂ) (4*d) := by
  have hx := (abs_sub_abs_le_abs_sub z.re (f.line d z.im)).trans hz.1
  have hl := f.line_bound hd.le z.im
  have hy : |z.im| ≤ 2*d := hz.2
  have hw' := mul_le_mul_of_nonneg_right hw.le hd.le
  rw [mem_closedBall,dist_zero_right]
  exact (Complex.norm_le_abs_re_add_abs_im z).trans (by linarith only [hx,hl,hy,hw',hd])

private theorem spot_zero_le {ω : Circle × ℂ} (hω : ω.2 ∈ cell) : ‖spot ω 0‖ ≤ 2 := by
  have he : (![(0 : Site) 1,(0 : Site) 2] : Sweep.Site) = 0 := by
    ext i
    fin_cases i <;> rfl
  rw [spot,he,position,map_zero,zero_add,LinearIsometryEquiv.norm_map]
  exact norm_le_two_of_mem_cell hω

theorem spot_normalize_bound (hR : 1 ≤ exp t*d)
    {ω : Circle × ℂ} (hω : ω.2 ∈ cell) {y : Site} (hy : ‖y‖ ≤ 8*(exp t*d)) :
    ‖exp (-t) • spot ω y‖ ≤ 18*d := by
  have h := spot_le ω y 0
  rw [sub_zero] at h
  have h' : ‖spot ω y‖ ≤ 18*(exp t*d) := by
    linarith only [hy,h,hR,spot_zero_le hω,norm_sub_norm_le (spot ω y) (spot ω 0)]
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (exp_pos _)]
  exact (mul_le_mul_of_nonneg_left h' (exp_pos _).le).trans_eq (by
    rw [mul_left_comm (exp (-t)) (18:ℝ),reciprocal_radius])

theorem spot_normalize_gap {ω : Circle × ℂ} {x y : Site} (hxy : x 0 = y 0)
    (hs : s*(exp t*d) ≤ ‖x-y‖) :
    s*d ≤ dist (exp (-t) • spot ω x) (exp (-t) • spot ω y) := by
  rw [dist_smul₀,Real.norm_eq_abs,abs_of_pos (exp_pos _),dist_eq_norm]
  have h := mul_le_mul_of_nonneg_left (hs.trans (le_spot ω hxy)) (exp_pos (-t)).le
  rwa [mul_left_comm (exp (-t)) s,reciprocal_radius] at h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Slit
end
