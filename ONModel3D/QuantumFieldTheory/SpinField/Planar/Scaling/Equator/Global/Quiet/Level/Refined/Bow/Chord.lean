module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Angle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Tree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The two applications of rigidity use a common normalized chord.
At a fixed depth the chord depends on latitude but is independent of
the angular radius of the moving caps. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow

open Real Set
open Latitude (belt)

def span (θ h : ℝ) (j : ℕ) := distance θ h/(2:ℝ)^j

variable {θ h : ℝ} {k : ℕ}

theorem span_size (ht : θ ∈ belt) (hh : h ∈ Ioc (0:ℝ) (1/1000)) (j : ℕ) :
    span θ h j ∈ Icc (h/(4*(2:ℝ)^j)) (2*h/(2:ℝ)^j) := by
  have hp : 0 < (2:ℝ)^j := by positivity
  obtain ⟨hl,hu⟩ := distance_bounds ht hh
  rw [show h/(4*(2:ℝ)^j) = h/4/(2:ℝ)^j by ring]
  exact ⟨div_le_div_of_nonneg_right hl hp.le,div_le_div_of_nonneg_right hu hp.le⟩

theorem span_bounds (ht : θ ∈ belt) (hh : h ∈ Ioc (0:ℝ) (1/1000)) (j : ℕ) :
    span θ h j ∈ Ioc 0 (2*h) := by
  have hp := hh.1
  obtain ⟨hl,hu⟩ := span_size ht hh j
  exact ⟨lt_of_lt_of_le (by positivity) hl,hu.trans
    (div_le_self (by positivity) (one_le_pow₀ (by norm_num)))⟩

theorem span_half (θ h : ℝ) (j : ℕ) : span θ h (j+1) = span θ h j/2 := by
  rw [span,span,pow_succ]
  ring

theorem normal_chord (p : ℝ) : sin (p/2)*|sin ((π-0)/2)| = sin (p/2) := by
  rw [sub_zero,sin_pi_div_two,abs_one,mul_one]

theorem initial_chord (ht : θ ∈ belt) (hh : h ∈ Ioc (0:ℝ) (1/1000)) (s : ℝ) :
    sin θ*|sin ((s-(s+h))/2)| = sin (span θ h 0/2) := by
  have hp := sin_pos_of_pos_of_lt_pi (half_pos hh.1) (by linarith only [hh.2,pi_gt_three])
  have hs := Latitude.sin_pos_belt ht
  rw [show (s-(s+h))/2 = -(h/2) by ring,sin_neg,abs_neg,abs_of_pos hp,
    span,pow_zero,div_one,distance,mul_div_cancel_left₀ _ two_ne_zero]
  exact (sin_arcsin (neg_one_lt_zero.le.trans (mul_pos hs hp).le)
    ((mul_le_of_le_one_left hp.le (sin_le_one θ)).trans (sin_le_one _))).symm

theorem last_chord (ht : θ ∈ belt) (hh : h ∈ Ioc (0:ℝ) (1/1000)) (hk : 1 ≤ k) (i : ℕ) :
    sin (tilt (distance θ h) k)*|sin ((mark k i-mark k (i+1))/2)| =
      sin (span θ h k/2) := by
  have hp : 0 < sin (π/(2:ℝ)^k) := lt_of_lt_of_le (by positivity) (chord hk).1
  have hi := ratio_bounds hh (distance_bounds ht hh) hk
  rw [← neg_sub (mark k (i+1)),width,show -(2*π/(2:ℝ)^k)/2 = -(π/(2:ℝ)^k) by ring,
    sin_neg,abs_neg,abs_of_pos hp,tilt,sin_arcsin (by linarith only [hi.1,hh.1])
      (by linarith only [hi.2,hh.2]),div_mul_cancel₀ _ hp.ne',span,
      show distance θ h/(2:ℝ)^k/2 = distance θ h/(2*(2:ℝ)^k) by ring]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow
end
