module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Definition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Choose the small circle so that the spherical distance between
neighboring centers is the given distance divided by the number of
intervals. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow

open Real Set
open Latitude (belt)

variable {θ h t D : ℝ} {k : ℕ}

theorem sin_lower (ht : t ∈ Icc (0:ℝ) (π/2)) : t/2 ≤ sin t := by
  refine le_trans ?_ (Real.mul_le_sin ht.1 ht.2)
  have hh := Real.pi_lt_four
  have hp := Real.pi_pos
  field_simp
  linarith only [mul_le_mul_of_nonneg_right hh.le ht.1]

theorem arcsin_bounds (ht : t ∈ Ioo (0:ℝ) 1) : arcsin t ∈ Icc t (2*t) := by
  have hi : arcsin t ∈ Icc (0:ℝ) (π/2) :=
    ⟨(arcsin_pos.mpr ht.1).le,(arcsin_lt_pi_div_two.mpr ht.2).le⟩
  have hh := sin_lower hi
  have hl := sin_le hi.1
  rw [sin_arcsin (neg_one_lt_zero.trans ht.1).le ht.2.le] at hh hl
  exact ⟨hl,by linarith only [hh]⟩

theorem distance_bounds (ht : θ ∈ belt) (hh : h ∈ Ioc (0:ℝ) (1/1000)) :
    distance θ h ∈ Icc (h/4) (2*h) := by
  have hp : 1/2 ≤ sin θ := by
    have ha : |π/2-θ| ≤ 1/50 := abs_le.mpr
      ⟨by linarith only [ht.2],by linarith only [ht.1]⟩
    have hi := pow_le_pow_left₀ (abs_nonneg _) ha 2
    rw [sq_abs] at hi
    have hj := one_sub_sq_div_two_le_cos (x := π/2-θ)
    rw [cos_pi_div_two_sub] at hj
    linarith only [hi,hj]
  have hu := sin_lower (show h/2 ∈ Icc (0:ℝ) (π/2) from
    ⟨(half_pos hh.1).le,by linarith only [hh.2,pi_gt_three]⟩)
  have h₁ := mul_le_mul hp hu (by linarith only [hh.1]) (Latitude.sin_pos_belt ht).le
  have h₂ := (mul_le_of_le_one_left (by linarith only [hu,hh.1] : 0 ≤ sin (h/2))
    (sin_le_one θ)).trans (sin_le (half_pos hh.1).le)
  have hi := arcsin_bounds (show sin θ*sin (h/2) ∈ Ioo (0:ℝ) 1 from
    ⟨by linarith only [h₁,hh.1],by linarith only [h₂,hh.2]⟩)
  unfold distance
  exact ⟨by linarith only [h₁,hi.1],by linarith only [h₂,hi.2]⟩

theorem chord (hk : 1 ≤ k) :
    2/(2:ℝ)^k ≤ sin (π/(2:ℝ)^k) ∧ sin (π/(2:ℝ)^k) ≤ 4/(2:ℝ)^k := by
  have hh : 2 ≤ (2:ℝ)^k := by
    simpa only [pow_one] using
      pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hk
  have hp := Real.pi_pos
  have hu : π/(2:ℝ)^k ≤ π/2 := div_le_div_of_nonneg_left hp.le (by norm_num) hh
  refine ⟨le_trans ?_ (mul_le_sin (by positivity) hu),
    (sin_le (by positivity)).trans (div_le_div_of_nonneg_right pi_lt_four.le (by positivity))⟩
  field_simp
  exact le_rfl

theorem ratio_bounds (hh : h ∈ Ioc (0:ℝ) (1/1000)) (hd : D ∈ Icc (h/4) (2*h))
    (hk : 1 ≤ k) :
    sin (D/(2*(2:ℝ)^k))/sin (π/(2:ℝ)^k) ∈ Icc (h/100) (h/2) := by
  have hn : 0 < (2:ℝ)^k := by positivity
  have hp : 0 < D := by linarith only [hd.1,hh.1]
  have hv := (chord hk).1
  have hu := (chord hk).2
  have hs : 0 < sin (π/(2:ℝ)^k) := lt_of_lt_of_le (by positivity) hv
  have ho : 1 ≤ (2:ℝ)^k := one_le_pow₀ (by norm_num)
  have hl := sin_lower (show D/(2*(2:ℝ)^k) ∈ Icc (0:ℝ) (π/2) from
    ⟨by positivity,(div_le_self hp.le (by linarith only [ho])).trans
        (by linarith only [hd.2,hh.2,pi_gt_three])⟩)
  constructor
  · rw [le_div_iff₀ hs]
    refine (mul_le_mul_of_nonneg_left hu (by linarith only [hh.1])).trans (le_trans ?_ hl)
    field_simp
    linarith only [hd.1,hh.1]
  rw [div_le_iff₀ hs]
  refine (sin_le (by positivity)).trans (le_trans ?_
    (mul_le_mul_of_nonneg_left hv (half_pos hh.1).le))
  field_simp
  linarith only [hd.2]

theorem tilt_bounds (ht : θ ∈ belt) (hh : h ∈ Ioc (0:ℝ) (1/1000)) (hk : 1 ≤ k) :
    tilt (distance θ h) k ∈ Icc (h/100) h := by
  have hi := ratio_bounds hh (distance_bounds ht hh) hk
  have hj := arcsin_bounds (Icc_subset_Ioo (by linarith only [hh.1]) (by linarith only [hh.2]) hi)
  exact ⟨hi.1.trans hj.1,hj.2.trans (by linarith only [hi.2])⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow
end
