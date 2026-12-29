module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.CellError
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.WallError

/-! Convert the product-space density estimate to a change of
the actual angular reading, leaving the other patch fixed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat

open Filter MeasureTheory StatisticalMechanics
open Recovery.Block
open Recovery.Cell (information information_le measurable_local)

variable {α : Type} {u : Spin → α} {A D E : Set Site} {X Y : Reading}

variable [Fintype α] [mα : MeasurableSpace α] [MeasurableSingletonClass α]
    {K : Spin × Spin → ℝ} {ε : ℝ}

theorem cell_cost (hu : Measurable[information A] u)
    (hk : Compact.Joint vacuum (information A) (information D) K)
    (he : (∫ q, |K q - Variation.project vacuum u K q| ∂vacuum.prod vacuum) ≤ ε)
    (hx : Valid X) (hd : DependsOn X (A ∪ D)) :
    Cost D X (refreshCell A u X) ε := by
  classical
  intro U hv hU
  let F : Spin × Spin → ℝ := fun q => X (paste A q) * U q.2
  have h₁ : Measurable F := (hx.1.comp (paste_measurable A)).mul (hv.1.comp measurable_snd)
  have h₂ : Measurable[(information A).prod (information D)] F := by
    refine Compact.Wall.measurable_pair h₁ (fun τ σ η h => ?_) (fun σ τ η h => ?_)
    · exact congrArg (fun z => X z * U τ) (dependsOn_keep A τ h)
    refine congrArg₂ (· * ·) (hd ?_) (hU h)
    intro x hi
    by_cases ha : x ∈ A
    · simp [paste,keep,ha]
    simp [paste,keep,ha,h x (hi.resolve_left ha)]
  have h₃ (q) : F q ∈ Set.Icc (0:ℝ) 1 :=
    ⟨mul_nonneg (hx.2 _).1 (hv.2 _).1,
      (mul_le_of_le_one_right (hx.2 _).1 (hv.2 _).2).trans (hx.2 _).2⟩
  have h₄ (σ) : F (σ,σ) = X σ * U σ := by
    refine congrArg (fun z => X z * U σ) ?_
    funext x
    by_cases h : x ∈ A <;> simp [paste,keep,h]
  have h₅ (σ) : Variation.project vacuum u F (σ,σ) = refreshCell A u X σ * U σ := by
    rw [refreshCell_eq,div_mul_eq_mul_div,← integral_mul_const]
    rfl
  have h := cell_error hu hk he h₂ h₃
  simp_rw [h₄,h₅] at h
  exact h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat
end
