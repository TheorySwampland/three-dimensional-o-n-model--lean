module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Evidence
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Signal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Control

/-! The two spin laws in a local table share the same exponential rate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Posterior

open MeasureTheory NonGaussian Critical

variable {ν μ : ProbabilityMeasure (SpinConfiguration 2)}
    {s : Finset Site} {w : Site → ℝ} {B : ℝ} {r : ℕ}

theorem controlled_field (hν : IsFreeBoundaryState betaChi ν)
    (hB : Signal.variance ν s w ≤ B) (hs : s ⊆ box r)
    (hμ : Mesh.Grid.Input ν r μ) (i : Fin 2) :
    Controlled μ (Signal.rate B) (max 2 B) (Signal.field s w i) := by
  have hf := Signal.continuous_field s w i
  have hg : Continuous fun σ => Real.exp (Signal.rate B * (Signal.field s w i σ)^2) :=
    (continuous_const.mul (hf.pow 2)).rexp
  refine ⟨hf.measurable, (hf.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _),
    ?_, hg.integrable_of_hasCompactSupport (.of_compactSpace _), ?_⟩
  · apply le_trans _ (hB.trans (le_max_right _ _))
    rcases hμ with rfl | ⟨k, hk, rfl⟩
    · simpa using Signal.integral_even_le hν s w i 1
    · have ht : s ⊆ box (4 * k) := hs.trans (Cut.box_subset (by omega))
      simpa [freeCube] using Signal.integral_even_volume_le hν ht w i 1
  · apply le_trans _ (le_max_left _ _)
    rcases hμ with rfl | ⟨k, hk, rfl⟩
    · exact Signal.integral_exp_sq hν hB i
    · exact Signal.integral_exp_sq_freeCube hν hB (hs.trans (Cut.box_subset hk)) i

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Posterior
end
