module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Cover.Interpolation.Terminal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Common.Stokes.Rate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Root.Margin
import Mathlib.Tactic.Linarith

/-! The width of a physical report fits inside the common exclusion
hole, even on the reciprocal integer mesh. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Cover.Interpolation

open Critical Filter Finset QFTInfra.Foundation
open Ward.Detector (point)
open scoped Topology ContDiff

open Stress.Fixed.Construction
open Equator.Peak.Wall (terminal)
open Response (mesh)
open Mesh (Parameters)
open Speed (spacing error)

variable {α κ ξ σ A : ℝ}

theorem eventually_width (hp : Parameters α κ) (hA : 0 ≤ A)
    (hξ : 0 < ξ) (hξ₁ : ξ < 1) (hσ : 0 < σ) (hδ : ξ < 1/200 * (α/20) * κ) :
    ∀ᶠ t in atTop,
      let b := mesh (terminal t)
      let w := Response.Local.width A (reportScale α κ (terminal t))
      let m := Contact.width ξ (2*σ) t
      128*w ≤ b.val*m ∧ w ≤ 1/4 ∧ b.val ≤ w := by
  have hτ : 0 < 2*σ := by positivity
  have he := Common.Stokes.negligible hp hξ hδ zero_lt_one
    (by norm_num : (0:ℝ) < 512) A 1 0 (2*σ)
  filter_upwards [he,Common.Stokes.scale hp hA,Contact.physical_width hξ hξ₁ hτ,
    eventually_ge_atTop (0:ℝ)] with t ht hs hw ht₀
  intro b w m
  have hh : 512*w ≤ error ξ t ^ (2*σ) := by
    simpa only [w,Response.Local.width,Real.rpow_one,Real.rpow_zero,mul_one] using ht
  have hl := Real.rpow_le_one (Speed.error_pos ξ t).le (Speed.error_le_one ht₀ ξ) hτ.le
  refine ⟨?_,by linarith only [hh,hl],hs.width_le⟩
  have hu : error ξ t^(2*σ) / 4 < b.val*m :=
    hw.1.trans_le (mul_le_mul_of_nonneg_right (reciprocal ht₀).1 (Nat.cast_nonneg _))
  linarith only [hu,hh]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Cover.Interpolation
end
