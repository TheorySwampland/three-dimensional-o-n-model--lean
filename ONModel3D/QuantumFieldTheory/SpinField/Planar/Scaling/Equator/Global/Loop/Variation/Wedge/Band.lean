module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Variation.Wedge.Moment
import Mathlib.Tactic.Linarith

/-! The change of the angular moment on one radial band pays for
the unweighted corner integral times the inner radius. All terms use
the same orientation average and the same two radial endpoints. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Variation.Wedge

open Filter MeasureTheory Real Set
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Shoulder.Corner

variable {S : Finset Sweep.Site → ℝ} {M a b : ℝ}

theorem corner_interval (hs : StripEntropy S M) (a b : ℝ) (hab : a ≤ b) :
    IntervalIntegrable (Lo S angle) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  exact Integrable.of_bound (measurable_Lo S angle).aestronglyMeasurable M
    (.of_forall fun _ => by rw [Real.norm_eq_abs]; exact Inner.Polygon.rootCost_bound hs.site _ _)

theorem band (hs : StripEntropy S M) (he : ExteriorDecay S)
    (ha : 0 ≤ a) (hab : a ≤ b) :
    π/6 * (a * ∫ x in a..b, Lo S angle x) ≤ moment S b - moment S a := by
  have hp := angle_mem.2.le
  have h₁ := intervalIntegral.integral_mono_on hab ((corner_interval hs a b hab).const_mul a)
    (integrable_radial hs angle ha hab) (fun x hx => mul_le_mul_of_nonneg_right hx.1
      (Lo_nonneg hs.submod hs.site he _ _))
  rw [intervalIntegral.integral_const_mul] at h₁
  have hi := integrable_angle hs ha hab (right_mem_Icc.mpr pi_div_two_pos.le)
  have hj := integrable_angle hs ha hab (Ioo_subset_Icc_self angle_mem)
  have hm := intervalIntegral.integral_mono_on hp
    (intervalIntegrable_const (c := a * ∫ x in a..b, Lo S angle x)) (hj.symm.trans hi)
    (fun _ hθ => h₁.trans (radial_mono hs ha hab (Ioo_subset_Icc_self angle_mem)
      ⟨angle_mem.1.le.trans hθ.1, hθ.2⟩ hθ.1))
  rw [intervalIntegral.integral_const, smul_eq_mul,
    show π/2 - angle = π/6 by unfold angle; ring] at hm
  rw [moment_sub hs ha hab, ← intervalIntegral.integral_add_adjacent_intervals hj (hj.symm.trans hi)]
  exact hm.trans (le_add_of_nonneg_left
    (intervalIntegral.integral_nonneg_of_forall angle_mem.1.le (radial_nonneg hs he ha hab)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Variation.Wedge
