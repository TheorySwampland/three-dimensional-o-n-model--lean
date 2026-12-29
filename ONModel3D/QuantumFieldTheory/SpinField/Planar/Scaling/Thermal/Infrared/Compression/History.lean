module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Length
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Cut

/-! A fixed enlargement stays inside the mass cutoff on a tail of the
heated rows. The estimate is simultaneous in the integer radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Compression

open Filter Critical NonGaussian StatisticalMechanics.PhaseDiagram
open scoped Topology

variable {β : ℕ → ℝ} {a : ℕ → Spacing} {η c C : ℝ}

theorem history (hg : Reheat.Growth η c C) (hc : 0 < c)
    (hβ : ∀ i, β i ∈ Set.Icc (betaChi/2) betaChi)
    (hm : Tendsto (fun i => (a i).val⁻¹ * m (β i)) atTop (𝓝 0)) :
    ∀ A : ℝ, 0 < A → ∀ᶠ i in atTop, ∀ r : ℕ, (r:ℝ) ≤ A * (a i).val⁻¹ →
      Charge.Regular (boxSum (XY.freeState (β i))) (3/2+η) c⁻¹ r := by
  intro A _
  have hh := hm.const_mul A
  rw [mul_zero] at hh
  filter_upwards [hh.eventually_le_const zero_lt_one] with i hi r hr
  refine hg.history hc (hβ i) ?_
  exact (mul_le_mul_of_nonneg_right hr (m_nonneg (Length.in_band (hβ i)))).trans
    ((mul_assoc _ _ _).trans_le hi)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Compression
end
