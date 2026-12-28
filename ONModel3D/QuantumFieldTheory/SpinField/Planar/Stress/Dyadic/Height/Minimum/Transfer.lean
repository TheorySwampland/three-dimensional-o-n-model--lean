module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Minimum.Refresh
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Window

/-! # Integrating the selected part of a height table

The remaining coefficients are held fixed during the one-dimensional
estimate. The majorant may depend on those outside coefficients. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Height.Minimum

open MeasureTheory StatisticalMechanics
open scoped ENNReal

theorem amplitude_le_one : amplitude ≤ 1 := by
  have hn : (box 5).Nonempty :=
    ⟨0, Critical.mem_box_norm.mpr (by simp)⟩
  exact inv_le_one_of_one_le₀ (by exact_mod_cast Finset.card_pos.mpr hn)

/-- The extension function agrees with the original observable when
the selected heights are filled from a unit table. -/
theorem transfer (S : Finset Site) (hS : S.Nonempty)
    {F B : Table → ℝ≥0∞} {G : Table → (↥S → ℝ) → ℝ≥0∞}
    (hf : Measurable F) (hg : ∀ b, Measurable (G b))
    (he : ∀ b v, F (refill S b v) = G b (fun j => amplitude * (v j).val))
    (hb : ∀ b, ∀ i : ↥S, ∀ d ∈ cube {j : ↥S // j ≠ i},
      (∫⁻ t in Set.Icc (0 : ℝ) 1, G b (dose i amplitude d t)) ≤ B b) :
    (∫⁻ b, F b ∂uniform) ≤ ∫⁻ b, S.card * (ENNReal.ofReal amplitude⁻¹ * B b) ∂uniform := by
  obtain ⟨i,hi⟩ := hS
  have : Nonempty ↥S := ⟨⟨i,hi⟩⟩
  rw [refresh S hf]
  refine lintegral_mono fun b => ?_
  simp_rw [he b]
  simpa only [Fintype.card_coe] using uniform_le (hg b) amplitude_pos amplitude_le_one (hb b)

theorem transfer_const (S : Finset Site) (hS : S.Nonempty)
    {F : Table → ℝ≥0∞} {G : Table → (↥S → ℝ) → ℝ≥0∞}
    (hf : Measurable F) (hg : ∀ b, Measurable (G b)) {B : ℝ≥0∞}
    (he : ∀ b v, F (refill S b v) = G b (fun j => amplitude * (v j).val))
    (hb : ∀ b, ∀ i : ↥S, ∀ d ∈ cube {j : ↥S // j ≠ i},
      (∫⁻ t in Set.Icc (0 : ℝ) 1, G b (dose i amplitude d t)) ≤ B) :
    (∫⁻ b, F b ∂uniform) ≤ S.card * (ENNReal.ofReal amplitude⁻¹ * B) := by
  refine (transfer S hS (B := fun _ => B) hf hg he hb).trans_eq ?_
  simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Height.Minimum
end
