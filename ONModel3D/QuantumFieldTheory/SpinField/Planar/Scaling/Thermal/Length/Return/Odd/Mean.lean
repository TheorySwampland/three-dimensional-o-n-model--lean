module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Odd.Ready
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd.Advance.Average
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd.Price
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Profile

/-! The shell ratio turns the marked error into a quadratic
error for a single insertion. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Odd

open Collision Filter NonGaussian QFTInfra.Foundation
open Harmonic.Spatial (point)
open Collision.Ring (Stack)
open Collision.Odd (Between mean price price_one shell_sum_div_at remainder)

variable {ν : Path} {z : UnitFn} {Γ : Ring.Gauge} {Δ C M T η H ε r h : ℝ} {S : Stack} {e : Point 2}

theorem PushAt.between (hP : PushAt ν z Γ C M T η H ε S r h e) :
    ∀ᶠ n : ℕ in Γ.net, ∀ w ∈ (Γ.shell 0 e r).sites n, Between n r w := by
  have hr := hP.new.centered.pos
  have hd : 0 < (Γ.shell 0 e r).width := div_pos hr (by norm_num)
  filter_upwards [((Γ.shell 0 e r).in_region hd).filter_mono Γ.late] with n hn w hw
  have hs := Ring.shell_dist_at hP.unit hr (hn w hw)
  rw [dist_zero_left] at hs
  exact ⟨hr, by linarith only [hr, hs.1], by linarith only [hr, hs.2]⟩

theorem PushAt.advance (hP : PushAt ν z Γ C M T η H ε S r h e) {n d : ℕ}
    {F G : Site → ℝ} {a b t : ℝ} (ht : 0 < t)
    (hs : |a - (b + -h * (Γ.shell 0 e r).sum n F)| ≤ price d T * (M * |-h|)^2 * t)
    (hm : ∀ w ∈ (Γ.shell 0 e r).sites n,
      |F w / t / Γ.kernel 0 (point n w) - G w| ≤
        32 * price d T * (Γ.rate ε / Γ.rate r)) :
    |a / t - (b / t - h * mean (Γ.shell 0 e r) n G)| ≤ remainder d T M * h^2 := by
  let D := Γ.shell 0 e r
  have hp : 0 ≤ price d T := zero_le_one.trans (price_one d hP.old.nonneg)
  have he : |D.sum n F / t - mean D n G| ≤ 32 * price d T * h := by
    unfold D
    rw [shell_sum_div_at, mean, mean, ← Ring.avg_sub]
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

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Odd
