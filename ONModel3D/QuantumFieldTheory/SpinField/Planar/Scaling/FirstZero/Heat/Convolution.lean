module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Heat.Definition

/-! Completing the square translates the squared Gaussian density by
half of the displacement. Its integral is strictly positive, so the
normalizing constant may be kept implicit. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Heat

open Critical Critical.Interaction MeasureTheory QFTInfra.Foundation
open Collision (radius_eq_length)
open Collision.Radial (density)
open NonGaussian.Harmonic.Magnetic (length_sq)

private theorem complete (t : ℝ) (x y : Point 2) :
    -(radius (t • (x + y)) ^ 2) / 2 + -(radius (t • y) ^ 2) / 2 =
      -(radius (t • (y + (1/2 : ℝ) • x)) ^ 2) / 2 +
      -(radius (t • (y + (1/2 : ℝ) • x)) ^ 2) / 2 + -(t^2 * radius x ^ 2) / 4 := by
  simp only [radius_eq_length, length_sq, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
    Finset.mul_sum, ← Finset.sum_neg_distrib, Finset.sum_div, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem product {p : RealTest} (hp : GaussianProbe p) (r : Spacing) (x y : Point 2) :
    density r p (x + y) * density r p y =
      density r p (y + (1/2 : ℝ) • x) ^ 2 * weight r.val x := by
  have hd (u : Point 2) : density r p u = (r.val ^ 3 * (2 * Real.pi) ^ (-(3 : ℝ) / 2)) *
      Real.exp (-(radius (r.val • u) ^ 2) / 2) := by
    change r.val ^ 3 * p (r.val • u) = _
    rw [hp, mul_assoc]
  rw [hd, hd, hd, mul_mul_mul_comm, ← Real.exp_add, complete, Real.exp_add, Real.exp_add, weight]
  ring

theorem convolution {p : RealTest} (hp : GaussianProbe p) (r : Spacing) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : Point 2,
      (∫ y, density r p (x + y) * density r p y) = c * weight r.val x := by
  have hi : Integrable (fun y => density r p y ^ 2) := by
    simp only [sq]
    exact ((density r p).memLp 2).integrable_mul ((density r p).memLp 2)
  have hd (y : Point 2) : 0 < density r p y := by
    change 0 < r.val ^ 3 * p (r.val • y)
    rw [hp]
    exact mul_pos (pow_pos r.property _)
      (mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.exp_pos _))
  refine ⟨∫ y, density r p y ^ 2, ?_, fun x => ?_⟩
  · rw [integral_pos_iff_support_of_nonneg (fun _ => sq_nonneg _) hi,
      Function.support_eq_univ (fun y => (pow_pos (hd y) 2).ne')]
    exact Measure.measure_univ_pos.mpr (NeZero.ne _)
  · simp_rw [product hp r x]
    rw [integral_mul_const, integral_add_right_eq_self (fun y => density r p y ^ 2)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Heat
