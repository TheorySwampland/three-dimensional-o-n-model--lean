module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Wing.Collar.Mark
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The height and radius of a point near the slit determine it
to microscopic precision once the arm has been selected. Apply
the unit sphere identity to the difference of tangent squares. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Wing.Collar

open Real Set Metric Biarc
open scoped RealInnerProductSpace

variable {f : Frame} {x y : Space} {a w b e : ℝ}

theorem distance_bound (hw : w ∈ Ioc (0:ℝ) 1) (hb : 0 < b)
    (ha : |a| ≤ 11) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hx' : ‖x-f.base‖ ≤ w) (hy' : ‖y-f.base‖ ≤ w)
    (hd : |‖y-f.base‖-‖x-f.base‖| ≤ 51*b)
    (hs : |f.score a y-f.score a x| ≤ 4096*b)
    (he : |e| = 1) (ht : w/2 ≤ e*coord f x) (ht' : 0 ≤ e*coord f y) :
    ‖y-x‖ < 10^8*b := by
  have hp := hw.1
  have h₁ : |⟪f.base,y⟫-⟪f.base,x⟫| ≤ 51*b*w := by
    have hh := mul_le_mul hd (add_le_add hy' hx')
      (by positivity) (by positivity)
    have hi : ⟪f.base,y⟫-⟪f.base,x⟫ =
        -((‖y-f.base‖-‖x-f.base‖)*(‖y-f.base‖+‖x-f.base‖))/2 := by
      linarith only [chord f.norm_base hx,chord f.norm_base hy]
    rw [hi,abs_div,abs_neg,abs_mul,abs_of_nonneg
      (add_nonneg (norm_nonneg _) (norm_nonneg _)),abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith only [hh]
  have h₂ : |⟪f.normal,y⟫-⟪f.normal,x⟫| ≤ 5000*b := by
    have hh := mul_le_mul ha h₁ (abs_nonneg _) (by norm_num)
    rw [← abs_mul] at hh
    rw [f.score_eq,f.score_eq] at hs
    exact abs_le.mpr (by constructor <;> linarith only
      [(abs_le.mp hs).1,(abs_le.mp hs).2,(abs_le.mp hh).1,(abs_le.mp hh).2,
       mul_le_mul_of_nonneg_left hw.2 hb.le,hb])
  have h₃ : |⟪f.base,y⟫+⟪f.base,x⟫| ≤ 2 := by
    have hi := abs_real_inner_le_norm f.base x
    have hj := abs_real_inner_le_norm f.base y
    rw [f.norm_base,hx] at hi
    rw [f.norm_base,hy] at hj
    exact (abs_add_le _ _).trans (by linarith only [hi,hj])
  have h₄ : |⟪f.normal,y⟫+⟪f.normal,x⟫| ≤ 2*w := by
    have hh (z : Space) : |⟪f.normal,z⟫| ≤ ‖z-f.base‖ := by
      have hi := abs_real_inner_le_norm f.normal (z-f.base)
      rwa [inner_sub_right,f.nb,sub_zero,f.norm_normal,one_mul] at hi
    exact (abs_add_le _ _).trans (by linarith only [hh y,hh x,hy',hx'])
  have h₅ : |⟪f.tangent,y⟫-⟪f.tangent,x⟫| ≤ 30000*b := by
    have hi := mul_le_mul h₁ h₃ (abs_nonneg _) (by positivity)
    have hj := mul_le_mul h₂ h₄ (abs_nonneg _) (by positivity)
    rw [← abs_mul] at hi hj
    have hh : |(⟪f.tangent,y⟫-⟪f.tangent,x⟫)*(⟪f.tangent,y⟫+⟪f.tangent,x⟫)| ≤
        11000*b*w := by
      have hu := f.coordinates y
      have hv := f.coordinates x
      rw [real_inner_self_eq_norm_sq,hy] at hu
      rw [real_inner_self_eq_norm_sq,hx] at hv
      exact abs_le.mpr (by constructor <;> linarith only [hu,hv,(abs_le.mp hi).1,
        (abs_le.mp hi).2,(abs_le.mp hj).1,(abs_le.mp hj).2,mul_nonneg hb.le hp.le])
    have ht₀ : w/2 ≤ |⟪f.tangent,y⟫+⟪f.tangent,x⟫| := by
      unfold coord at ht ht'
      have hh := le_abs_self (e*(⟪f.tangent,y⟫+⟪f.tangent,x⟫))
      rw [abs_mul,he,one_mul] at hh
      linarith only [hh,ht,ht']
    rw [abs_mul] at hh
    apply le_of_mul_le_mul_right _ hp
    linarith only [hh,mul_le_mul_of_nonneg_left ht₀
      (abs_nonneg (⟪f.tangent,y⟫-⟪f.tangent,x⟫)),mul_nonneg hb.le hp.le]
  have hi := f.coordinates (y-x)
  rw [inner_sub_right,inner_sub_right,inner_sub_right,real_inner_self_eq_norm_sq] at hi
  have hu := pow_le_pow_left₀ (abs_nonneg _) (h₁.trans
    (show 51*b*w ≤ 51*b from mul_le_of_le_one_right (by positivity) hw.2)) 2
  have hv := pow_le_pow_left₀ (abs_nonneg _) h₂ 2
  have ht := pow_le_pow_left₀ (abs_nonneg _) h₅ 2
  rw [sq_abs] at hu hv ht
  rw [← sq_lt_sq₀ (norm_nonneg _) (by positivity)]
  linarith only [hi,hu,hv,ht,sq_pos_of_pos hb]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Wing.Collar
end
