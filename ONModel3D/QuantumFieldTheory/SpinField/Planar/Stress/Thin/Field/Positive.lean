module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Field
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Field.Harmonic

/-! # Positivity of the even covariance and its absolute decay -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin

open StatisticalMechanics StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge
open LayerBridge.Twist MeasureTheory Filter NonGaussian
open scoped Topology

namespace Field

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {s : ℕ}
    {i j : Site} {S T Ω : Finset Site}

theorem paired_finite_lower (hd : Disjoint S T) (Ω : Finset Site) :
    2 ≤ marginal (region Ω S ∪ region Ω T) (W Ω)
        (fixAngles (region Ω S) (fun _ => 1) (fun _ => 1)) /
        (p Ω S * p Ω T) +
      marginal (region Ω S ∪ region Ω T) (W Ω)
        (fixAngles (region Ω S) (fun _ => 1) (fun _ => -1)) /
        (p Ω S * p Ω T) := by
  have hp : 0 < p Ω S * p Ω T := mul_pos (p_pos _ _) (p_pos _ _)
  rw [← add_div, le_div_iff₀ hp, marginal, marginal, ← add_div]
  have hD := region_disjoint (Ω := Ω) hd
  have hJ : 0 ≤ (fun _ : ↥(XY.Current.internalBonds Ω) => betaChi) :=
    fun _ => NonGaussian.Threshold.betaChi_pos.le
  have h := Tube.marginal_product_le (x := Angle.start Ω) (y := Angle.stop Ω) hD hJ
  refine (mul_le_mul_of_nonneg_left h zero_le_two).trans ?_
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (total_pos (continuous_W Ω) (W_pos Ω)).le
  apply Tube.paired_mass (continuous_W Ω)
  intro z
  unfold W
  rw [graphWeight_eq]
  exact Harmonic.joint_max _ _ z _ hJ

theorem paired_lower (hν : IsFreeBoundaryState betaChi ν) (hs : 1 ≤ s) (hij : i ≠ j) :
    2 ≤ ∫ σ, H ν s i σ * sym ν s j σ ∂ν.toMeasure := by
  have hd := outer_pairwise hs hij
  have ht (a : Circle) := tendsto_angled_pair hν hs hs (S := block s i) (T := block s j)
    (by exact le_rfl) (by exact le_rfl) hd 1 a
  simp only [sym, mul_add]
  rw [integral_add (((continuous_H _ _ _).fun_mul (continuous_H _ _ _)).integrable_of_hasCompactSupport
    (.of_compactSpace _)) (((continuous_H _ _ _).fun_mul
      (continuous_Hπ _ _ _)).integrable_of_hasCompactSupport (.of_compactSpace _))]
  exact ge_of_tendsto ((ht 1).add (ht (-1)))
    (Eventually.of_forall fun m => paired_finite_lower (block_pairwise hs hij) (box m))

theorem even_nonneg (hν : IsFreeBoundaryState betaChi ν) (hs : 1 ≤ s) (i j : Site) :
    0 ≤ ∫ σ, (sym ν s i σ - 2) * (sym ν s j σ - 2) ∂ν.toMeasure := by
  by_cases hij : i = j
  · subst j
    exact integral_nonneg fun _ => mul_self_nonneg _
  rw [even_eq hν]
  linarith only [paired_lower hν hs hij]

end Field

/-- Absolute covariance bound for the average over the two opposite directions. -/
theorem even_abs {ν : ProbabilityMeasure (SpinConfiguration 2)} (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℕ, 1 ≤ s → ∀ i j : Site,
      |∫ σ, ((H ν s i σ + Hπ ν s i σ) / 2 - 1) * ((H ν s j σ + Hπ ν s j σ) / 2 - 1)
        ∂ν.toMeasure| ≤ C / (1 + ‖i-j‖)^2 := by
  obtain ⟨C, hC, hb⟩ := field_bounds hν ht
  refine ⟨C / 4, by positivity, ?_⟩
  intro s hs i j
  have he (σ) : ((H ν s i σ + Hπ ν s i σ) / 2 - 1) * ((H ν s j σ + Hπ ν s j σ) / 2 - 1) =
      (Field.sym ν s i σ - 2) * (Field.sym ν s j σ - 2) / 4 := by
    unfold Field.sym
    ring
  simp only [he, integral_div]
  rw [abs_of_nonneg (div_nonneg (Field.even_nonneg hν hs i j) (by norm_num)), div_right_comm C 4]
  exact div_le_div_of_nonneg_right ((hb s hs).even_le i j) (by norm_num)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin
end
