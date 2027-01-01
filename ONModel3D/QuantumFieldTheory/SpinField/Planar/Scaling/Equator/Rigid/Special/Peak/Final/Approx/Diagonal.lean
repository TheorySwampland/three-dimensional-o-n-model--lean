module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Approx.Integral
import Mathlib.Tactic.Linarith

/-! On each vertical line the probability density recovers
the diagonal value with the same uniform error. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final

open Filter MeasureTheory Real Set Metric
open Source.Motion
open Equator.Quiet.Profile.Insertion (kernel)
open QFTInfra.Foundation (Point)
open scoped Topology

namespace Approx

variable {A C h : ℝ} {F : Point 2 → Point 2 → ℝ} {b : Point 2 → ℝ}
    {q : Point 2 → Point 2} {y z p : Point 2}

namespace Data

variable (d : Data A h F b q)
include d

theorem line (hc : 1 ≤ C) (hf : UniformForm C) (z : Point 2) :
    |(∫ y, sample F b q h y z) - F z z| ≤
      16*C*A^4*√h * volume.real (closedBall (0:Point 2) 768) := by
  let S := closedBall (0:Point 2) 768
  have hs : IsCompact S := isCompact_closedBall _ _
  have hi : (∫ p in S, fiber F b q h z p) = ∫ y, sample F b q h y z := by
    rw [← d.normalized]
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp => (d.zero z ?_).1
    exact le_of_not_ge (by simpa only [S,mem_closedBall,dist_zero_right] using hp)
  have hj : (∫ p in S, central F z p) = F z z := by
    have hu : (∫ p, central F z p) = F z z := by
      unfold central
      rw [integral_mul_const,Source.Insertion.kernel_unit one_pos,one_mul]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero (f := central F z)
      fun p hp => (d.zero z ?_).2).trans hu
    exact le_of_not_ge (by simpa only [S,mem_closedBall,dist_zero_right] using hp)
  have hm : Continuous (central F z) :=
    (Equator.Quiet.Profile.Insertion.kernel_smooth 1).continuous.mul continuous_const
  rw [← hi,← hj,← integral_sub ((d.continuous_fiber z).continuousOn.integrableOn_compact hs)
    (hm.continuousOn.integrableOn_compact hs),← Real.norm_eq_abs]
  exact norm_setIntegral_le_of_norm_le_const hs.measure_lt_top fun p _ =>
    (Real.norm_eq_abs _).le.trans (d.bound hc hf z p)

theorem beyond (hz : 2*A < ‖z‖) : (∫ y, sample F b q h y z) - F z z = 0 := by
  have hi (y : Point 2) : sample F b q h y z = 0 :=
    by_contra fun he => hz.not_ge (d.support he).2.2
  have hj : F z z = 0 := by
    by_contra he
    linarith only [hz,d.compact z z he,d.radius]
  simp [hi,hj]

end Data

end Approx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end
