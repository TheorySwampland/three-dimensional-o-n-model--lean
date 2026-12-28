module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Variation.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Variation.Quadratic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Cell.Local

/-! Magnetic cell predictions supply the letter tests for both density
estimates. The set of opposite spins need not be finite. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Variation

open Critical MeasureTheory Filter Scaling
open Cell (read mean information)
local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {A B : Set Site} {b : ℕ → Cut} {j : ℕ}
    {F : Ω → Field 2} {η : ℝ}

theorem physical (hF : Measurable F) (he : 0 < η)
    (h : ∀ Y : Ω → ℝ, Measurable Y → (∀ σ, Y σ ∈ Set.Icc (0:ℝ) 1) → DependsOn Y B →
      (∫ σ, ((ν.toMeasure[Y | information A]) σ - mean ν b j F Y (read b j (F σ))) ^ 2
        ∂ν.toMeasure) < η ^ 2) :
    Predict ν.toMeasure (information A) (information B) (fun σ => read b j (F σ)) η := by
  intro D hd
  have hm := measurable_flag (m := information B) hd
  have ht : DependsOn (flag D) B := by
    rw [Cell.information_eq] at hm
    exact StatisticalMechanics.CenterPlane.dependsOn_of_observed hm
  have hi := integrable_flag ν.toMeasure (Cell.information_le B _ hd)
  have hr := (Cell.measurable_read b j).comp hF
  refine quadratic (integrable_condExp.sub (integrable_average ν.toMeasure hr _)) ?_
    he (h _ (hm.mono (Cell.information_le B) le_rfl) (flag_mem _) ht)
  have hp := condExp_nonneg (m := information A) (f := flag D)
    (μ := ν.toMeasure) (.of_forall fun x => (flag_mem D x).1)
  have hq := condExp_mono (m := information A) hi (integrable_const (1:ℝ))
    (.of_forall fun x => (flag_mem D x).2)
  rw [condExp_const (Cell.information_le A)] at hq
  filter_upwards [hp,hq] with σ hσ hσ'
  change |(ν.toMeasure[flag D | information A]) σ -
    mean ν b j F (flag D) (read b j (F σ))| ≤ 1
  obtain ⟨h₀,h₁⟩ := Cell.mean_mem ν b j F (flag_mem D) (read b j (F σ))
  exact abs_sub_le_iff.mpr
    ⟨(sub_le_self _ h₀).trans hσ',(sub_le_self _ hσ).trans h₁⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Variation
