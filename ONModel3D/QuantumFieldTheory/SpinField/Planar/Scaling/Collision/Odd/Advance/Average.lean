module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd.Propagation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Zone
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd.Price
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Profile

/-! Pull the reciprocal shell shape inside the ordinary average.
The shell ratio then turns the error on a marked site into a quadratic
error for one step, uniformly over the exterior data. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd

open Filter NonGaussian QFTInfra.Foundation
open Harmonic.Spatial (point)
open Collision.Ring (Stack shell factor)

variable {ν : State} {z : UnitFn} {Δ C M T η H ε r h : ℝ} {S : Stack} {e : Point 2}

theorem Push.between (hP : Push ν z Δ C M T η H ε S r h e) :
    ∀ᶠ n : ℕ in atTop, ∀ w ∈ (shell Δ 0 e r).sites n, Between n r w := by
  have hr := hP.new.centered.pos
  have hd : 0 < (shell Δ 0 e r).width := div_pos hr (by norm_num)
  filter_upwards [(shell Δ 0 e r).in_region hd] with n hn w hw
  have hs := Ring.shell_dist hP.unit hr (hn w hw)
  rw [dist_zero_left] at hs
  exact ⟨hr, by linarith only [hr, hs.1], by linarith only [hr, hs.2]⟩

theorem shell_sum_div (Δ r : ℝ) (e : Point 2) (n : ℕ) (F : Site → ℝ) (t : ℝ) :
    (shell Δ 0 e r).sum n F / t =
      mean (shell Δ 0 e r) n (fun w => F w / t / powerKernel Δ 0 (point n w)) := by
  rw [Ring.Zone.sum, div_eq_mul_inv, ← Ring.avg_mul, mean]
  refine congrArg (Ring.avg n _ _) (funext fun w => ?_)
  simp only [shell, div_eq_mul_inv]
  rw [mul_assoc, mul_comm]

theorem Push.advance (hP : Push ν z Δ C M T η H ε S r h e) {n d : ℕ}
    {F G : Site → ℝ} {a b t : ℝ} (ht : 0 < t)
    (hs : |a - (b + -h * (shell Δ 0 e r).sum n F)| ≤ price d T * (M * |-h|)^2 * t)
    (hm : ∀ w ∈ (shell Δ 0 e r).sites n,
      |F w / t / powerKernel Δ 0 (point n w) - G w| ≤
        32 * price d T * (factor Δ ε / factor Δ r)) :
    |a / t - (b / t - h * mean (shell Δ 0 e r) n G)| ≤ remainder d T M * h^2 := by
  let D := shell Δ 0 e r
  have hp : 0 ≤ price d T := zero_le_one.trans (price_one d hP.old.nonneg)
  have he : |D.sum n F / t - mean D n G| ≤ 32 * price d T * h := by
    unfold D
    rw [shell_sum_div, mean, mean, ← Ring.avg_sub]
    exact (Ring.abs_avg_le_of_forall hm).trans
      (mul_le_mul_of_nonneg_left hP.ratio (mul_nonneg (by norm_num) hp))
  calc
    _ = |(a - (b + -h * D.sum n F)) / t - h * (D.sum n F / t - mean D n G)| := by
      unfold D
      congr 1
      ring
    _ ≤ |(a - (b + -h * D.sum n F)) / t| + |h * (D.sum n F / t - mean D n G)| :=
      abs_sub _ _
    _ ≤ price d T * (M * |-h|)^2 + h * (32 * price d T * h) := by
      rw [abs_div, abs_of_pos ht, abs_mul, abs_of_pos hP.pos]
      exact add_le_add ((div_le_iff₀ ht).mpr hs) (mul_le_mul_of_nonneg_left he hP.pos.le)
    _ = _ := by
      rw [remainder, abs_neg, abs_of_pos hP.pos]
      ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd
