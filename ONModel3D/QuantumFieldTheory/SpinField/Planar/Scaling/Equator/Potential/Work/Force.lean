module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith

/-! Local physical comparisons for the half-angle work identity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential

open Filter MeasureTheory Set
open scoped Topology

namespace Work

/-- Comparing the first moment with the horizontal force does not
require dividing by the sine at the contact point. -/
theorem turn_weight {u θ : ℝ} (hu : u ≤ Real.pi / 2) (hθ : θ ∈ Icc 0 u) :
    1 - Real.cos θ ≤ u * Real.sin θ := by
  have hc := Real.cos_nonneg_of_mem_Icc (x := θ)
    ⟨(neg_nonpos.mpr (half_pos Real.pi_pos).le).trans hθ.1, hθ.2.trans hu⟩
  have hs := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1
    (hθ.2.trans (hu.trans (half_le_self Real.pi_pos.le)))
  have h₁ := mul_le_mul_of_nonneg_right ((Real.sin_le hθ.1).trans hθ.2) hs
  have h₂ := mul_le_of_le_one_right hc (Real.cos_le_one θ)
  linarith only [h₁, h₂, Real.sin_sq_add_cos_sq θ]

/-- The change of the pressure density is nonnegative on the fixed
left arc. Its cosine-weighted work loss is bounded by the change in
the normalized force reading. -/
theorem loss_of_force {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {θ p : Ω → ℝ} {R r u w w' U Q : ℝ} (hR : 0 ≤ R) (hr : 0 ≤ r)
    (hu : 0 < u) (hsmall : u ≤ Real.pi / 2)
    (hp : ∀ᵐ z ∂μ, θ z ∈ Icc 0 u ∧ 0 ≤ p z)
    (hi : Integrable (fun z => Real.sin (θ z) * p z) μ)
    (hw : w - w' = R / u * ∫ z, (1 - Real.cos (θ z)) * p z ∂μ)
    (hf : U - Q = Real.pi * (R + r) * ∫ z, Real.sin (θ z) * p z ∂μ) :
    Real.pi * (w - w') ≤ U - Q := by
  have ht : (∫ z, (1 - Real.cos (θ z)) * p z ∂μ) ≤
      u * ∫ z, Real.sin (θ z) * p z ∂μ := by
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg ?_ (hi.const_mul u) ?_
    · exact hp.mono fun z hz => mul_nonneg (sub_nonneg.mpr (Real.cos_le_one _)) hz.2
    · filter_upwards [hp] with z hz
      exact (mul_le_mul_of_nonneg_right (turn_weight hsmall hz.1) hz.2).trans_eq (mul_assoc _ _ _)
  have hs : 0 ≤ ∫ z, Real.sin (θ z) * p z ∂μ := integral_nonneg_of_ae (hp.mono fun z hz =>
    mul_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hz.1.1
      (hz.1.2.trans (hsmall.trans (half_le_self Real.pi_pos.le)))) hz.2)
  have hm := mul_le_mul_of_nonneg_left ht (div_nonneg hR hu.le)
  rw [← mul_assoc, div_mul_cancel₀ _ hu.ne'] at hm
  rw [hw, hf, mul_assoc Real.pi]
  exact mul_le_mul_of_nonneg_left
    (hm.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hr) hs)) Real.pi_pos.le

/-- Eliminate the entropy changes in the two isolated sectors and
the unequal-turn shape J. D is the common disk increment. The two
radial integrals R and S carry the factor π/2. -/
theorem change_of_entropy {v P D E F J R S w : ℝ} (hv : 0 < v)
    (hP : v * P = v * D / 2 + Real.pi * (F - J))
    (hE : Real.pi * E = 2 * v * (D / 2 - R))
    (hF : Real.pi * F = v * (D / 2 - S))
    (hJ : J = E - 2 * v * w) :
    P = 2 * R - S + 2 * Real.pi * w := by
  apply mul_left_cancel₀ hv.ne'
  rw [hJ] at hP
  linarith only [hP, hE, hF]

end Work

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential
end
