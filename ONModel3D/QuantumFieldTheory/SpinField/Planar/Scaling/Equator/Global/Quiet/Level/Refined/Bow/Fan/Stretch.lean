module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Fan.Growth
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Rate of change of a physical radial distance on the chart.
Both the dilation and the angular projection have controlled slopes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Fan

open Real Set
open Latitude (widths belt)
open Congruence (Aim)

variable {θ r s : ℝ}

theorem zoom (ht : θ ∈ belt) (hr : r ∈ widths) :
    Level.orbit (θ,r) ∈ Icc (1:ℝ) 3 := by
  have hh := Latitude.sum_pos ht hr
  have hv := abs_le.mp (Aim.cos_bound ht)
  change 2*sin θ/(cos r+cos θ) ∈ _
  exact ⟨(le_div_iff₀ hh).mpr (by linarith only [hv.2,Aim.sin_lower ht,cos_le_one r]),
    (div_le_iff₀ hh).mpr (by linarith only [hv.1,Aim.cos_width hr,sin_le_one θ])⟩

theorem zoom_change (ht : θ ∈ belt) (hr : r ∈ widths) (hs : s ∈ widths) (he : r < s) :
    Level.orbit (θ,s) - Level.orbit (θ,r) ∈ Icc ((s-r)/20) (6*(s-r)) := by
  have hd := Latitude.sum_pos ht hr
  have hl := Latitude.sum_pos ht hs
  have hi : Level.orbit (θ,s) - Level.orbit (θ,r) =
      Level.orbit (θ,r) * (cos r - cos s) / (cos s + cos θ) := by
    change 2*sin θ/(cos s+cos θ) - 2*sin θ/(cos r+cos θ) =
      2*sin θ/(cos r+cos θ) * (cos r - cos s) / (cos s+cos θ)
    field_simp
    ring
  have hp := sub_pos.mpr (cos_lt_cos_of_nonneg_of_le_pi (Latitude.widths_pos hr).le
    (by linarith only [hs.2,pi_gt_three]) he)
  have hv := abs_le.mp (Aim.cos_bound ht)
  have hu := abs_le.mp (abs_cos_sub_cos_le r s)
  rw [abs_of_neg (sub_neg.mpr he),neg_sub] at hu

  rw [hi]
  constructor
  · have hm (x : ℝ) (hx : x ∈ widths) : 1/5 ≤ sin x := by
      have hh := sin_lower (show x ∈ Icc 0 (π/2) from ⟨(Latitude.widths_pos hx).le,
        by linarith only [hx.2,pi_gt_three]⟩)
      linarith only [hh,hx.1]
    have hh := mul_le_mul (sine_rise hr hs he) (add_le_add (hm s hs) (hm r hr))
      (by norm_num) (by linarith only [sine_rise hr hs he,he])
    have hg := mul_le_mul_of_nonneg_left (add_le_add (cos_le_one r) (cos_le_one s)) hp.le
    rw [le_div_iff₀ hl]
    linarith only [hh,hg,mul_le_mul_of_nonneg_right (zoom ht hr).1 hp.le,
      sin_sq_add_cos_sq s,sin_sq_add_cos_sq r,he,
      mul_le_mul_of_nonneg_right (add_le_add (cos_le_one s) hv.2) (sub_nonneg.mpr he.le)]
  rw [div_le_iff₀ hl]
  linarith only [mul_le_mul (zoom ht hr).2 hu.2 hp.le (by norm_num),he,
    mul_le_mul_of_nonneg_right (add_le_add (Aim.cos_width hs) hv.1) (sub_nonneg.mpr he.le)]

theorem turn_rate {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (he : a < b) :
    arctan b - arctan a ∈ Icc ((b-a)/2) (b-a) := by
  obtain ⟨t,ht,hd⟩ := exists_hasDerivAt_eq_slope arctan _ he continuous_arctan.continuousOn
    (fun x _ => hasDerivAt_arctan x)
  have hv : 1/(1+t^2) ∈ Icc (1/2:ℝ) 1 := by
    have hu := pow_le_pow_left₀ (ha.trans ht.1.le) (ht.2.le.trans hb) 2
    constructor
    · rw [le_div_iff₀ (by positivity)]
      linarith only [hu]
    rw [div_le_iff₀ (by positivity)]
    linarith only [sq_nonneg t]
  rw [hd] at hv
  exact ⟨by linarith only [(le_div_iff₀ (sub_pos.mpr he)).mp hv.1],
    by linarith only [(div_le_iff₀ (sub_pos.mpr he)).mp hv.2]⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Fan
end
