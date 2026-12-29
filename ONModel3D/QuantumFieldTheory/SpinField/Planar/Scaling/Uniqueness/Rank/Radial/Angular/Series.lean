module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Weighted
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Alternating
import Mathlib.MeasureTheory.Function.L2Space
import MaximalCorrelation.Covariance

/-! The integral of a bounded operator family is independent of its
chosen integrable majorant. A positive quadratic reading with zero
constant coefficient has zero linear coefficient. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular

open Filter MeasureTheory
open scoped Topology InnerProductSpace

variable {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [MeasurableSpace X] {μ : Measure X} {A : X → H →L[ℝ] H}

def Averaged (μ : Measure X) (A : X → H →L[ℝ] H) := ∃ g, Average μ A g

namespace Averaged

variable (h : Averaged μ A)

def total : H →L[ℝ] H := h.choose_spec.map

theorem total_apply (v : H) : h.total v = ∫ x, A x v ∂μ := rfl

include h in
theorem apply_integrable (v : H) : Integrable (fun x => A x v) μ :=
  h.choose_spec.apply_integrable v

theorem entry [CompleteSpace H] (u v : H) :
    ⟪u,h.total v⟫_ℝ = ∫ x, ⟪u,A x v⟫_ℝ ∂μ :=
  (integral_inner (h.apply_integrable v) u).symm

end Averaged

def series (D U V : H →L[ℝ] H) (t : ℝ) := D + (2*t) • U + t^2 • V

theorem series_inner (D U V : H →L[ℝ] H) (t : ℝ) (x y : H) :
    ⟪x,series D U V t y⟫_ℝ =
      ⟪x,D y⟫_ℝ + 2 * ⟪x,U y⟫_ℝ * t + ⟪x,V y⟫_ℝ * t^2 := by
  simp only [series,add_apply,smul_apply,inner_add_right,real_inner_smul_right]
  ring

theorem series_zero {D U V : H →L[ℝ] H} {x y : H}
    (h : ∀ t, 0 ≤ ⟪x,series D U V t y⟫_ℝ) (hz : ⟪x,D y⟫_ℝ = 0) :
    ⟪x,U y⟫_ℝ = 0 := by
  have hs : ⟪x,U y⟫_ℝ^2 ≤ ⟪x,V y⟫_ℝ * ⟪x,D y⟫_ℝ := by
    apply QFTInfra.LatticeMaximalCorrelation.sq_le_of_quadratic
    intro t
    have ht := h t
    rw [series_inner] at ht
    linarith only [ht]
  rw [hz,mul_zero] at hs
  exact sq_eq_zero_iff.mp (le_antisymm hs (sq_nonneg _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular
end
