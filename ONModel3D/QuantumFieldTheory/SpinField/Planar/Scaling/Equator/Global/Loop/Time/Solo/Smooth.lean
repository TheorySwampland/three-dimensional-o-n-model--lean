module

public import UniqueCFT.Selection.Loop.Envelope

/-! Linear combinations of readings integrated against the time kernel. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Solo

open MeasureTheory
open UniqueCFT.Selection UniqueCFT.Selection.Loop

variable {α t : ℝ} {f g : ℝ → ℝ}

theorem smooth_mono (ha : 0 < α) (hf : Weighted α f t) (hg : Weighted α g t)
    (h : ∀ u, f u ≤ g u) : smooth α f t ≤ smooth α g t :=
  integral_mono hf hg fun v => mul_le_mul_of_nonneg_left (h _) (timeKernel_nonneg ha v)

theorem smooth_scale (α c t : ℝ) (f : ℝ → ℝ) :
    smooth α (fun u => c * f u) t = c * smooth α f t := by
  unfold smooth
  simp_rw [mul_left_comm (timeKernel α _) c]
  exact integral_const_mul _ _

theorem smooth_sum (hf : Weighted α f t) (hg : Weighted α g t) :
    smooth α (fun u => f u + g u) t = smooth α f t + smooth α g t := by
  unfold smooth
  simp_rw [mul_add]
  exact integral_add hf hg

theorem smooth_diff (hf : Weighted α f t) (hg : Weighted α g t) :
    smooth α (fun u => f u - g u) t = smooth α f t - smooth α g t := by
  unfold smooth
  simp_rw [mul_sub]
  exact integral_sub hf hg

theorem weighted_diff (hf : Weighted α f t) (hg : Weighted α g t) :
    Weighted α (fun u => f u - g u) t := by
  simpa only [Weighted,Pi.sub_def,mul_sub] using Integrable.sub hf hg

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Solo
end
