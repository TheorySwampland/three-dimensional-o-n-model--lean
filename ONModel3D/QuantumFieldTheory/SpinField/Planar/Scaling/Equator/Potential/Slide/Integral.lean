module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Slide.Half
import Mathlib.Tactic.Linarith

/-! The finite jump estimates persist under the physical probability
and time integrations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential

open Filter MeasureTheory Set
open scoped Topology

namespace Slide

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  {F F' : Ω → ℝ → ℝ → ℝ} {g : ℝ → ℝ → ℝ} {x y d x' d' w : Ω → ℝ}
  {B t b : ℝ} {a : ℕ}

/-- The time and shoulder tests can be coupled. The pointwise error
has a common radial budget over all labels in their support. -/
theorem integrated_force (hb : 0 < b) (hB : 4 * b ≤ B)
    (h : ∀ᵐ z ∂μ, Secant (F z) g B t (x z) (y z) (d z) ∧ x z ∈ band a ∧ y z ∈ band a) :
    |∫ z, d z * (F z b b - mean (F z) b) ∂μ| ≤ μ.real univ * cost g a b t := by
  rw [mul_comm, ← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le_const
  filter_upwards [h] with z hz
  rw [Real.norm_eq_abs]
  exact (hz.1.force_error hz.2.1 hz.2.2 hb hB).trans
    (le_add_of_nonneg_right (jump_nonneg _ _ _ _))

theorem integrated_work (hb : 0 < b) (hB : 8 * b ≤ B)
    (h : ∀ᵐ z ∂μ, Secant (F z) g B t (x z) (y z) (d z) ∧
      Secant (F' z) g B t (x' z) (y z) (d' z) ∧ x z ∈ band a ∧ x' z ∈ band a ∧
      y z ∈ band a ∧ w z = offset (F z) b (d z) - offset (F' z) b (d' z)) :
    |∫ z, w z ∂μ| ≤ 2 * μ.real univ * cost g a b t := by
  rw [mul_right_comm, ← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le_const
  filter_upwards [h] with z hz
  obtain ⟨hf, hf', hx, hx', hy, he⟩ := hz
  rw [Real.norm_eq_abs]
  refine (work_le hf hf' hx hx' hy hb hB he).trans ?_
  unfold cost
  linarith only [jump_nonneg g a b t]

end Slide

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential
end
