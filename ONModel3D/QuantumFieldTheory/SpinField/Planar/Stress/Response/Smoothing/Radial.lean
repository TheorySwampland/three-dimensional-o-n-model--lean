module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Smoothing.Difference
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Geometry.Radius

/-! A radial probability density supported in the unit ball of physical
space. Its radial coordinate is Euclidean although the test space uses
the supremum norm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Smoothing

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation
open OrderedPhase.Wick (axisDerivative exists_test_lipschitz_bound)
open StatisticalMechanics.Stiffness.Joint (compact_axisDerivative)
open scoped Topology ContDiff
open QFTInfra.CFT


def profile : ContDiffBump (0 : ℝ) := ⟨1/2, 1, by norm_num, by norm_num⟩

def bump (x : Point 2) : ℝ := profile (radius x ^ 2)

private theorem smooth_bump : ContDiff ℝ ∞ bump := by
  unfold bump
  simp only [Geometry.radius_sq, dotProduct]
  exact profile.contDiff.comp (show ContDiff ℝ ∞ (fun x : Point 2 => ∑ i, x i * x i) by fun_prop)

private theorem bump_support : tsupport bump ⊆ Metric.closedBall 0 1 := by
  refine closure_minimal ?_ Metric.isClosed_closedBall
  intro x hx
  have hh : radius x ^ 2 < 1 := by
    by_contra! h
    exact hx (profile.zero_of_le_dist (by
      rw [dist_zero_right, Real.norm_of_nonneg (sq_nonneg _)]
      exact h))
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  rw [Real.norm_eq_abs]
  have h := Finset.single_le_sum (f := fun j => (x j) ^ 2) (fun j _ => sq_nonneg _)
    (Finset.mem_univ i)
  rw [radius, Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))] at hh
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

private theorem compact_bump : HasCompactSupport bump :=
  (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) bump_support

private theorem bump_mass : 0 < ∫ x, bump x := by
  refine smooth_bump.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero
    compact_bump (fun _ => profile.nonneg) (x := 0) ?_
  rw [bump, profile.one_of_mem_closedBall (by
    simp only [radius, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero, Real.sqrt_zero]
    exact Metric.mem_closedBall_self profile.rIn_pos.le)]
  exact one_ne_zero

/-- A fixed radial bump of mass one. -/
def density (x : Point 2) : ℝ := (∫ y, bump y)⁻¹ * bump x

theorem smooth_density : ContDiff ℝ ∞ density := contDiff_const.mul smooth_bump

theorem density_support : tsupport density ⊆ Metric.closedBall 0 1 :=
  (show tsupport density ⊆ tsupport bump from tsupport_mul_subset_right).trans bump_support

theorem compact_density : HasCompactSupport density :=
  (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) density_support

theorem density_nonneg (x : Point 2) : 0 ≤ density x :=
  mul_nonneg (inv_nonneg.mpr bump_mass.le) profile.nonneg

theorem density_mass : (∫ x, density x) = 1 := by
  unfold density
  rw [integral_const_mul, inv_mul_cancel₀ bump_mass.ne']

theorem density_radial {x y : Point 2} (h : radius x = radius y) : density x = density y := by
  unfold density bump
  rw [h]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Smoothing
end
