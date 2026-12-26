module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.History.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.History.Peak
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.History.Ratio
import Mathlib.Tactic.Linarith

/-! Increasing the smoothing exponent cannot decrease the running maximum
of the loss. At an index realizing the density envelope the old charge
envelope bounds the new one from above. This permits changing the exponent
up to a small fixed distance from three while retaining the whole gain. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.History

open NonGaussian NonGaussian.Budget NonGaussian.Threshold Filter

variable {ν : State} {ρ σ : ℝ}

theorem saved_mono_exponent (ν : State) (h : ρ ≤ σ) (j : ℕ) :
    saved ν ρ j ≤ saved ν σ j := by
  refine peak_le_iff.mpr fun i hi => ?_
  obtain ⟨k,hk,_,he⟩ := smooth_at (density ν) ρ i
  refine le_trans ?_ (le_peak (loss ν σ) (hk.trans hi))
  unfold loss
  linarith only [he, smooth_slide (charge ν) ρ hk, smooth_anti (charge ν) h k,
    le_smooth (density ν) σ k]

private theorem smooth_density_le (hν : IsFreeBoundaryState betaChi ν) (hs : σ < 3)
    (j : ℕ) : smooth (density ν) σ j ≤ density ν j + (3-σ) * j := by
  have hm : Monotone (mass ν) := dyadicLog_mono (boxSum_pos hν) (boxSum_mono hν)
  refine smooth_le_iff.mpr fun i hi => ?_
  unfold density
  linarith only [hm hi, mul_nonneg (sub_nonneg.mpr hs.le) (Nat.cast_nonneg (α := ℝ) i)]

theorem power_of_gain (hν : IsFreeBoundaryState betaChi ν) (hρ : 0 ≤ ρ) (hr : ρ < 3)
    (hg : HasGain (saved ν ρ)) : PowerBound ν := by
  obtain ⟨δ,C,hδ,hg⟩ := hg
  let σ := max ρ (3-δ/2)
  have hle : ρ ≤ σ := le_max_left _ _
  have hs : σ < 3 := max_lt hr (by linarith only [hδ])
  obtain ⟨D,_,hd⟩ := saved_le hν (hρ.trans hle) hs
  refine powerBound_of_dyadic_log (D := C+D) hν (show 0 < δ/2 by linarith only [hδ])
    (Eventually.of_forall fun j => ?_)
  change charge ν j - density ν j ≤ _
  have hj := (saved_mono_exponent ν hle j).trans (hd j)
  unfold loss at hj
  have he := mul_le_mul_of_nonneg_right (show 3-δ/2 ≤ σ from le_max_right _ _)
    (Nat.cast_nonneg (α := ℝ) j)
  linarith only [hg j, hj, he, le_smooth (charge ν) σ j, smooth_density_le hν hs j]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.History
