module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Orbit.Tips
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Biarc.Quadratic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A spherical half space widened past the meridian supplies
one invariant neighborhood for the complete sweep. Its exterior
stays away from the two chips and every transverse disk. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Orbit

open Set Metric Biarc
open Pivot (reserve reserve_apart)
open Refined.Cell (Seam)

def fan (r : ℝ) := {z : ℂ | -r < stereo z 1}

def observer (r s g : ℝ) := reserve (fan r) bottom roof (tips s g)

variable {r s g t : ℝ} {z : ℂ}

theorem fan_open (r : ℝ) : IsOpen (fan r) := by
  simp only [fan,stereo_one]
  exact isOpen_lt continuous_const (Continuous.div (continuous_const.mul Complex.continuous_re)
    (continuous_const.add (continuous_norm.pow 2)) (fun _ => by positivity))

theorem fan_zero (hr : 0 < r) : 0 ∈ fan r := by simp [fan,stereo_one,hr]

theorem fan_rim {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} (m : Seamless M) (hr : 0 < r) :
    Seam M (frontier (fan r)) := by
  refine (quadratic_seam m hr.ne' 4 0 (4*r)).mono m ?_ isClosed_frontier
  intro z hz
  have hi : Continuous (fun z : ℂ => stereo z 1) := by
    simp only [stereo_one]
    exact Continuous.div (continuous_const.mul Complex.continuous_re)
      (continuous_const.add (continuous_norm.pow 2)) (fun _ => by positivity)
  have hh : -r = stereo z 1 := frontier_lt_subset_eq continuous_const hi hz
  rw [stereo_one,eq_div_iff (by positivity)] at hh
  change r*‖z‖^2+4*z.re+0*z.im+4*r = 0
  linarith only [hh]

theorem fan_inv (r : ℝ) (z : ℂ) : J z ∈ fan r ↔ z ∈ fan r := by
  simp only [fan,mem_ofPred_eq,J_stereo]

theorem fan_right (hr : 0 < r) (hz : 0 ≤ z.re) : z ∈ fan r := by
  change -r < stereo z 1
  rw [stereo_one]
  exact (neg_lt_zero.mpr hr).trans_le (by positivity)

theorem fan_contains (hr : 0 < r) : ball (0:ℂ) r ⊆ fan r := by
  intro z hz
  change -r < stereo z 1
  rw [stereo_one,lt_div_iff₀ (by positivity)]
  linarith only [mem_ball_zero_iff.mp hz,(abs_le.mp (Complex.abs_re_le_norm z)).1,
    mul_nonneg hr.le (sq_nonneg ‖z‖)]

theorem positive_re (ht : 0 < t) (hz : z ∈ ball (t:ℂ) (t/100)) : 0 ≤ z.re := by
  have hi := Complex.abs_re_le_norm (z-(t:ℂ))
  rw [← dist_eq_norm,Complex.sub_re,Complex.ofReal_re] at hi
  linarith only [(abs_le.mp hi).1,mem_ball.mp hz,ht]

theorem observer_open (r s g : ℝ) : IsOpen (observer r s g) :=
  Pivot.reserve_open bottom_open

theorem observer_zero (hr : 0 < r) : 0 ∉ observer r s g := by
  rintro (h|h)
  · exact h (subset_closure (fan_zero hr))
  exact lt_irrefl (0:ℝ) h.1.1

theorem observer_frame (hr : 0 < r) (ht : 0 < t) :
    Disjoint (observer r s g) (ball (t:ℂ) (t/100)) := by
  refine disjoint_left.mpr ?_
  rintro z (h|h) hz
  · exact h (subset_closure (fan_right hr (positive_re ht hz)))
  have hi := (bottom_shallow (‖z‖+1)).right (by linarith)
    (show 0 ∈ Pivot.short by norm_num [Pivot.short]) turn_short turn_short.1 (positive_re ht hz)
  rw [Pivot.swing_zero] at hi
  exact h.1.2 (subset_closure (hi h.1.1))

theorem observer_tip (hr : 0 < r) (hg : 0 < g) (hgs : g ≤ s) (hgr : g/4 ≤ r) :
    Disjoint (observer r s g) (ball 0 (g/4)) := by
  refine disjoint_left.mpr ?_
  rintro z (h|h) hz
  · exact h (subset_closure (fan_contains hr (ball_subset_ball hgr hz)))
  exact h.2 (subset_closure (.inl (Pivot.cone_inside hg hgs hz)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Orbit
end
