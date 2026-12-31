module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Latitude.Projection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Extremal heights on the rotating circle give concentric
caps at the two shifted angular radii. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow

open Set Real Latitude
open Corner.Shape (angle)

variable {z : ℝ × ℝ} {d r : ℝ} {x : ℂ}

theorem direction (d φ : ℝ) (x : ℂ) :
    height d φ x =
      cos (angle x)*cos d + sin (angle x)*sin d*cos (φ-x.arg) := by
  rw [height,cos_angle,sin_angle,cos_sub]
  conv_lhs => rw [← Complex.norm_mul_cos_arg x,← Complex.norm_mul_sin_arg x]
  ring

theorem vertical (x : ℂ) : height 0 0 x = cos (angle x) := by
  simp [direction]

theorem reaches (x : ℂ) :
    ∃ φ ∈ Icc (0:ℝ) (2*π), cos (φ-x.arg) = 1 := by
  rcases le_total 0 x.arg with h|h
  · exact ⟨x.arg,⟨h,by linarith only [Complex.arg_le_pi x,pi_pos]⟩,by rw [sub_self,cos_zero]⟩
  exact ⟨x.arg+2*π,⟨by linarith only [Complex.neg_pi_lt_arg x,pi_pos],
    by linarith only [h]⟩,by rw [add_sub_cancel_left,cos_two_pi]⟩

theorem high (hd : d ∈ Icc (0:ℝ) (1/100)) (x : ℂ) (r : ℝ) :
    (∃ φ ∈ Icc (0:ℝ) (2*π), cos r < height d φ x) ↔ cos r < cos (angle x-d) := by
  rw [cos_sub]
  constructor
  · rintro ⟨φ,_,hh⟩
    rw [direction] at hh
    exact hh.trans_le (add_le_add le_rfl (mul_le_of_le_one_right
      (mul_nonneg (sin_nonneg_of_nonneg_of_le_pi (angle_range x).1 (angle_range x).2.le)
        (sin_nonneg_of_nonneg_of_le_pi hd.1 (by linarith only [hd.2,pi_gt_three])))
      (cos_le_one _)))
  intro hh
  obtain ⟨φ,hφ,he⟩ := reaches x
  exact ⟨φ,hφ,by rwa [direction,he,mul_one]⟩

theorem low (hd : d ∈ Icc (0:ℝ) (1/100)) (x : ℂ) (r : ℝ) :
    (∀ φ ∈ Icc (0:ℝ) (2*π), cos r < height d φ x) ↔ cos r < cos (angle x+d) := by
  rw [cos_add]
  constructor
  · intro h
    have hh := h (x.arg+π) ⟨by linarith only [Complex.neg_pi_lt_arg x],
      by linarith only [Complex.arg_le_pi x]⟩
    rwa [direction,add_sub_cancel_left,cos_pi,mul_neg_one,← sub_eq_add_neg] at hh
  intro hh φ _
  rw [direction]
  have hi := mul_le_mul_of_nonneg_left (neg_one_le_cos (φ-x.arg))
    (mul_nonneg (sin_nonneg_of_nonneg_of_le_pi (angle_range x).1 (angle_range x).2.le)
      (sin_nonneg_of_nonneg_of_le_pi hd.1 (by linarith only [hd.2,pi_gt_three])))
  linarith only [hi,hh]

private theorem below {a : ℝ} (ha : a ∈ Icc (0:ℝ) π) (hr : r ∈ Icc (0:ℝ) π) :
    cos r < cos a ↔ a < r := by
  constructor
  · exact fun h => lt_of_not_ge fun he =>
      h.not_ge (cos_le_cos_of_nonneg_of_le_pi hr.1 ha.2 he)
  exact fun h => cos_lt_cos_of_nonneg_of_le_pi ha.1 hr.2 h

theorem upper_eq (hr : z.2 ∈ widths) (hd : d ∈ Icc (0:ℝ) (1/100)) :
    upper z d 0 (2*π) = polar z (z.2+d) := by
  ext y
  let w := Level.orbit z • y
  change (∃ φ ∈ Icc (0:ℝ) (2*π), cos z.2 < height d φ w) ↔ cos (z.2+d) < height 0 0 w
  have hx := angle_range w
  have ha : |angle w-d| ∈ Icc 0 π := ⟨abs_nonneg _,abs_le.mpr
    ⟨by linarith only [hx.1,hd.2,pi_gt_three],by linarith only [hx.2,hd.1]⟩⟩
  have h₁ : z.2 ∈ Icc 0 π := ⟨(widths_pos hr).le,by linarith only [hr.2,pi_gt_three]⟩
  have h₂ : z.2+d ∈ Icc 0 π := ⟨add_nonneg h₁.1 hd.1,
    by linarith only [hr.2,hd.2,pi_gt_three]⟩
  rw [high hd,vertical,← cos_abs (angle w-d),below ha h₁,below ⟨hx.1,hx.2.le⟩ h₂,abs_lt]
  exact ⟨fun h => by linarith only [h.2],fun h =>
    ⟨by linarith only [hx.1,hr.1,hd.2],by linarith only [h]⟩⟩

theorem lower_eq (hr : z.2 ∈ widths) (hd : d ∈ Icc (0:ℝ) (1/100)) :
    lower z d 0 (2*π) = polar z (z.2-d) := by
  ext y
  let w := Level.orbit z • y
  change (∀ φ ∈ Icc (0:ℝ) (2*π), cos z.2 < height d φ w) ↔ cos (z.2-d) < height 0 0 w
  have hx := angle_range w
  have h₁ : z.2 ∈ Icc 0 π := ⟨(widths_pos hr).le,by linarith only [hr.2,pi_gt_three]⟩
  have h₂ : z.2-d ∈ Icc 0 π := ⟨by linarith only [hr.1,hd.2],
    by linarith only [h₁.2,hd.1]⟩
  rw [low hd,vertical,below ⟨hx.1,hx.2.le⟩ h₂]
  rcases le_total (angle w+d) π with hu|hu
  · rw [below ⟨add_nonneg hx.1 hd.1,hu⟩ h₁]
    constructor <;> intro h <;> linarith only [h]
  have hh : 2*π-(angle w+d) ∈ Icc 0 π :=
    ⟨by linarith only [hx.2,hd.2,pi_gt_three],by linarith only [hu]⟩
  rw [← cos_two_pi_sub (angle w+d),below hh h₁]
  exact iff_of_false (by linarith only [hx.2,hd.2,hr.2,pi_gt_three])
    (by linarith only [hu,h₁.2])

theorem full (F : Set ℂ → ℝ) (hr : z.2 ∈ widths) (hd : d ∈ Icc (0:ℝ) (1/100)) :
    budget F z d 0 (2*π) = F (polar z (z.2+d)) - F (polar z (z.2-d)) := by
  have he : cap z d (2*π) = cap z d 0 := by
    ext y
    simp only [cap,disk,mem_ofPred_eq,height,sin_zero,cos_zero,sin_two_pi,cos_two_pi]
  rw [budget,upper_eq hr hd,lower_eq hr hd,join,he,union_self,sub_add_cancel]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow
end
