module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Point.Joint

/-! A reflected Cauchy estimate passes a zero limit from the inner
square to the full reading. The outer square need only stay bounded. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud

open Filter
open scoped Topology

theorem tendsto_zero_of_cauchy {ι : Type*} {L : Filter ι} {f g u : ι → ℝ}
    (hg : Tendsto g L (𝓝 0)) (hu : ∃ C : ℝ, ∀ᶠ a in L, |u a| ≤ C)
    (hf : ∀ᶠ a in L, f a ^ 2 ≤ g a * u a) : Tendsto f L (𝓝 0) := by
  obtain ⟨C, hC⟩ := hu
  have ht : Tendsto (fun a => Real.sqrt (|g a| * C)) L (𝓝 0) := by
    simpa only [abs_zero, zero_mul, Real.sqrt_zero] using (hg.abs.mul_const C).sqrt
  refine squeeze_zero_norm' ?_ ht
  filter_upwards [hf, hC] with a ha hb
  rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  refine ha.trans ((le_abs_self _).trans ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left hb (abs_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud
