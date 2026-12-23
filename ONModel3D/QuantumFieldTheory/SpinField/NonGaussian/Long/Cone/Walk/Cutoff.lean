module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Walk.Final

/-! The explicit rate in height/cone.md. The inverse radial scale times a cutoff which equals one on the cone and vanishes near the origin satisfies all requirements of the walk estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Walk

open MeasureTheory Set Metric
open scoped ENNReal NNReal RealInnerProductSpace

variable {U : Space → ℝ≥0∞} {e : Space} {r B : ℝ} {χ : Space → ℝ}

def cutoffRate (U : Space → ℝ≥0∞) (B : ℝ) (χ : Space → ℝ) (z : Space) : ℝ≥0 :=
  Real.toNNReal (B^4 / size U ‖z‖ * χ z)

theorem Decreasing.size_mono (h : Decreasing U) : Monotone (size U) :=
  fun _ t hs => ENNReal.toReal_mono (h.finite t) (h.mono hs)

theorem shell_of_cutoff (hU : Decreasing U) (hB : 0 < B) (hr : 0 < r) (he : ‖e‖ = 1)
    (hm : Measurable χ) (h₀ : ∀ z, 0 ≤ χ z) (h₁ : ∀ z, χ z ≤ 1) (hz : ∀ z, ‖z‖ ≤ r → χ z = 0)
    (hc : ∀ z, 2*r ≤ ‖z‖ → ‖z‖ ≤ 1 → 2*‖z‖/B ≤ ⟪e,z⟫ → χ z = 1) :
    Shell U B r e (cutoffRate U B χ) := by
  have hs : Measurable fun z : Space => size U ‖z‖ := hU.size_mono.measurable.comp measurable_norm
  have hn (z : Space) : 0 ≤ B^4 / size U ‖z‖ := div_nonneg (by positivity) ENNReal.toReal_nonneg
  have hv (z : Space) : (cutoffRate U B χ z : ℝ) = B^4 / size U ‖z‖ * χ z :=
    Real.coe_toNNReal _ (mul_nonneg (hn z) (h₀ z))
  refine ⟨⟨((measurable_const.div hs).mul hm).real_toNNReal,Real.toNNReal (B^4 / size U r),
    fun z => Real.toNNReal_le_toNNReal ?_⟩,he,fun z _ => ?_,fun z hl hu ha => ?_⟩
  · rcases le_total ‖z‖ r with h | h
    · rw [hz z h,mul_zero]
      exact div_nonneg (by positivity) ENNReal.toReal_nonneg
    · refine (mul_le_of_le_one_right (hn z) (h₁ z)).trans ?_
      exact div_le_div_of_nonneg_left (by positivity) (hU.scale.pos hr) (hU.size_mono h)
  · rw [hv]
    exact mul_le_of_le_one_right (hn z) (h₁ z)
  · rw [hv,hc z hl hu ha,mul_one]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Walk
end
