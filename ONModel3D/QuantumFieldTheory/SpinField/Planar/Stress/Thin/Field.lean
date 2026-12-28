module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Field.Insert
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Field.Even

/-! # Uniform local pinning estimates and half-turn cancellation -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin

open StatisticalMechanics StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge
open LayerBridge.Twist MeasureTheory Filter NonGaussian
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {s : ℕ} {i j : Site} {A B : ℝ}

namespace Field

theorem sym_pos (ν : ProbabilityMeasure (SpinConfiguration 2)) (s : ℕ) (i : Site)
    (σ : SpinConfiguration 2) : 0 ≤ sym ν s i σ :=
  add_nonneg (pin_pos _ _ _ _ _ _).le (pin_pos _ _ _ _ _ _).le

theorem H_sym_le (hs : 1 ≤ s) (hb : PinBounded ν B) (i j : Site) :
    (∫ σ, H ν s i σ * sym ν s j σ ∂ν.toMeasure) ≤ B * 2 := by
  rw [← integral_sym ν s j, ← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun σ =>
    mul_nonneg (pin_pos _ _ _ _ _ _).le (sym_pos ν s j σ)) ?_ ?_
  · exact ((continuous_sym ν s j).integrable_of_hasCompactSupport
      (.of_compactSpace _)).const_mul B
  · exact ae_of_all _ fun σ => mul_le_mul_of_nonneg_right
      (hb s hs _ _ (by exact le_rfl) 1 σ) (sym_pos ν s j σ)

theorem even_upper (hν : IsFreeBoundaryState betaChi ν) (hs : 1 ≤ s)
    (hb : PinBounded ν B) (hB : 0 < B)
    (h : ∀ i j : Site, i ≠ j → ∀ Ω, Angle.UniformCross Ω (block s i) (block s j)
      (A / (1 + ‖i - j‖))) (i j : Site) :
    (∫ σ, (sym ν s i σ - 2) * (sym ν s j σ - 2) ∂ν.toMeasure) ≤
      (8 * A^2 * B + 4 * B) / (1 + ‖i-j‖)^2 := by
  rw [even_eq hν]
  have hu := H_sym_le hs hb i j
  by_cases hij : i = j
  · rw [hij] at hu ⊢
    rw [sub_self, norm_zero, add_zero, one_pow, div_one]
    linarith only [hu, mul_nonneg (sq_nonneg A) hB.le]
  have he := paired hν hs hij (h i j hij)
  rw [mul_comm (2 : ℝ)] at he
  have hd := linearize (integral_nonneg fun σ =>
    mul_nonneg (pin_pos _ _ _ _ _ _).le (sym_pos ν s j σ)) (by positivity) he hu
  calc
    _ ≤ 2 * ((1 + 2 * (A / (1 + ‖i-j‖))^2 * B) * 2) - 4 :=
      sub_le_sub (mul_le_mul_of_nonneg_left hd zero_le_two) le_rfl
    _ = 8 * A^2 * B / (1 + ‖i-j‖)^2 := by rw [div_pow]; ring
    _ ≤ _ := div_le_div_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (sq_nonneg _)

end Field

open Thin.Field

/-- One constant works at every block radius, with the original
normalization for both the field and its half-turn. -/
theorem field_bounds (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℕ, 1 ≤ s → Laplace.Bounds ν.toMeasure (H ν s) (Hπ ν s) C := by
  obtain ⟨A, hA, hu⟩ := pair_uniformCross hν ht
  obtain ⟨B, hB, hb⟩ := pin_bound hν ht
  let C := max B (max (2 * A * B) (8 * A^2 * B + 4 * B))
  have hBC : B ≤ C := le_max_left _ _
  have hC : 0 < C := hB.trans_le hBC
  refine ⟨C, hC, ?_⟩
  intro s hs
  refine ⟨hC.le, fun i => (continuous_H ν s i).measurable,
    fun i => (continuous_Hπ ν s i).measurable,
    fun i σ => ⟨(pin_pos _ _ _ _ _ _).le, (hb s hs _ _ (by exact le_rfl) 1 σ).trans hBC⟩,
    fun i σ => ⟨(pin_pos _ _ _ _ _ _).le, (hb s hs _ _ (by exact le_rfl) (-1) σ).trans hBC⟩,
    fun i => integral_pin _ _ _ _ _, ?_, ?_⟩
  · intro i J hi
    have hiC : 2 * A * B ≤ C := le_trans (le_max_left _ _) (le_max_right _ _)
    refine (one_more hν hs hi hb hA (hu s hs i)).trans ?_
    exact mul_le_mul_of_nonneg_right (add_le_add_right
      (mul_le_mul_of_nonneg_right hiC (by positivity)) _)
      (integral_nonneg fun σ => Finset.prod_nonneg fun _ _ => (pin_pos _ _ _ _ _ _).le)
  · intro i j
    have heC : 8 * A^2 * B + 4 * B ≤ C := le_trans (le_max_right _ _) (le_max_right _ _)
    exact (even_upper hν hs hb hB (hu s hs) i j).trans
      (div_le_div_of_nonneg_right heC (sq_nonneg _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin
end
