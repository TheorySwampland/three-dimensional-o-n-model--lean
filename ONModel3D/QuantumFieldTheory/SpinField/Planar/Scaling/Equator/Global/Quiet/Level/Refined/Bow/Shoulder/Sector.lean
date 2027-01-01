module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Contact.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Arc
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Restrict a circular wave to a narrow meridian sector.
At its outer endpoints the value lies below the initial value.
On a quadrant the lowest value is attained at the outer endpoint. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Shoulder

open Real Set Metric
open Bow.Fan (along across)
open Bow.Contact (Panel)

structure Sector (P Q u : ℝ) : Prop where
  angle : u ∈ Ioc 0 π
  large : 1/20 ≤ P
  small : |Q| ≤ u/1000

variable {θ d b k u β w l P Q t : ℝ} {x : ℂ}

theorem coordinates (h : Panel θ d u β w l) (hx : dist x (k • Fan.unit b) ≤ 4*l) :
    |along x b-k| ≤ 1/100 ∧ |across x b| ≤ u/1000 := by
  have ha := (Contact.along_bound x _ b).trans hx
  have hb := (Contact.across_bound x _ b).trans hx
  rw [Fan.along_ray,sub_self,cos_zero,mul_one] at ha
  rw [Fan.across_ray,sub_self,sin_zero,mul_zero,sub_zero] at hb
  exact ⟨by linarith only [ha,h.visible,h.scene.angle.2,pi_lt_four],
    by linarith only [hb,h.visible,h.length]⟩

theorem forward (h : Panel θ d u β w l) (hk : 2/25 ≤ k)
    (hx : dist x (k • Fan.unit b) ≤ 4*l) : Sector (along x b) (across x b) u := by
  obtain ⟨ha,hb⟩ := coordinates h hx
  exact ⟨h.scene.angle,by linarith only [(abs_le.mp ha).1,hk],hb⟩

theorem backward (h : Panel θ d u β w l) (hk : 2/25 ≤ k)
    (hx : dist x (-k • Fan.unit b) ≤ 4*l) : Sector (-along x b) (-across x b) u := by
  obtain ⟨ha,hb⟩ := coordinates h hx
  exact ⟨h.scene.angle,by linarith only [(abs_le.mp ha).2,hk],by rwa [abs_neg]⟩

theorem plus_wave (x : ℂ) (b t : ℝ) :
    along x (b+t) = wave (along x b) (across x b) t := by
  rw [wave,along,along,across,cos_add,sin_add]
  ring

theorem minus_wave (x : ℂ) (b t : ℝ) :
    along x (b-t) = wave (along x b) (-across x b) t := by
  rw [wave,along,along,across,cos_sub,sin_sub]
  ring

theorem negate (P Q t : ℝ) : wave (-P) (-Q) t = -wave P Q t := by
  unfold wave
  ring

namespace Sector

theorem flip (s : Sector P Q u) : Sector P (-Q) u :=
  ⟨s.angle,s.large,by rw [abs_neg]; exact s.small⟩

theorem end_le (s : Sector P Q u) : wave P Q u ≤ P := by
  have hu := s.angle
  have hs := Bow.sin_lower (show u/2 ∈ Icc 0 (π/2) from
    ⟨(half_pos hu.1).le,div_le_div_of_nonneg_right hu.2 two_pos.le⟩)
  have hi : u^2/8 ≤ 1-cos u := by
    have he : cos u = 1-2*sin (u/2)^2 := by
      conv_lhs => rw [← show 2*(u/2) = u by ring,cos_two_mul]
      linarith only [sin_sq_add_cos_sq (u/2)]
    linarith only [he,pow_le_pow_left₀ (half_pos (half_pos hu.1)).le hs 2]
  have ha := mul_le_mul s.large hi (div_nonneg (sq_nonneg _) (by norm_num))
    ((by norm_num : (0:ℝ) ≤ 1/20).trans s.large)
  have hb := mul_le_mul (abs_le.mp s.small).2 (Real.sin_le hu.1.le)
    (sin_nonneg_of_nonneg_of_le_pi hu.1.le hu.2) (div_nonneg hu.1.le (by norm_num))
  rw [wave]
  linarith only [ha,hb,sq_nonneg u]

theorem least (s : Sector P Q u) (hu : u ≤ π/2) (ht : t ∈ Icc 0 u) :
    wave P Q u ≤ wave P Q t := by
  rcases le_total 0 Q with hq|hq
  · have ha := smaller (a := -P) s.angle ht hq
    have he (v : ℝ) : wave (-P) Q (-v) = -wave P Q v := by
      rw [wave,wave,cos_neg,sin_neg]
      ring
    rwa [he,he,max_eq_right (neg_le_neg s.end_le),neg_le_neg_iff] at ha
  have hs := sin_le_sin_of_le_of_le_pi_div_two
    (show -(π/2) ≤ t by linarith only [ht.1,pi_pos]) hu ht.2
  refine add_le_add (mul_le_mul_of_nonneg_left
    (cos_le_cos_of_nonneg_of_le_pi ht.1 s.angle.2 ht.2) ?_) (mul_le_mul_of_nonpos_left hs hq)
  linarith only [s.large]

end Sector

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Shoulder
end
