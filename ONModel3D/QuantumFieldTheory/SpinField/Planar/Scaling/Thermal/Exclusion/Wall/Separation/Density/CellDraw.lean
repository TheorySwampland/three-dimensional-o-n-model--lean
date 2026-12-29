module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Hole
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Variation.Resample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Cell.Local

/-! For a fixed magnetic record, draw the spins in a patch from
their unweighted conditional distribution. A cell with zero
vacuum mass contributes zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat

open Filter MeasureTheory StatisticalMechanics
open Recovery.Block
open Recovery.Cell (information information_le measurable_local)

variable {α : Type} {u : Spin → α} {A D E : Set Site} {X Y : Reading}

def refreshCell (A : Set Site) (u : Spin → α) (X : Reading) (σ : Spin) :=
  Variation.project vacuum u (X ∘ paste A) (σ,σ)

theorem refreshCell_eq (A : Set Site) (u : Spin → α) (X : Reading) (σ : Spin) :
    refreshCell A u X σ = (∫ τ in Variation.cell u (u σ), X (paste A (τ,σ)) ∂vacuum) /
      vacuum.real (Variation.cell u (u σ)) := rfl

theorem refreshCell_on (hu : DependsOn u A) (hx : DependsOn X D) :
    DependsOn (refreshCell A u X) (A ∪ D) := by
  classical
  intro σ τ h
  rw [refreshCell_eq,refreshCell_eq,(hu.mono Set.subset_union_left) h]
  refine congrArg (· / _) (integral_congr_ae (.of_forall fun η => hx ?_))
  intro x hx
  by_cases ha : x ∈ A
  · simp [paste,keep,ha]
  simp [paste,keep,ha,h x (.inr hx)]

variable [Fintype α] [mα : MeasurableSpace α] [MeasurableSingletonClass α]

theorem refreshCell_valid (A : Set Site) (hu : Measurable u) (hx : Valid X) :
    Valid (refreshCell A u X) := by
  have hm : Measurable (X ∘ paste A) := hx.1.comp (paste_measurable A)
  have hd : Measurable (refreshCell A u X) :=
    (Variation.measurable_project vacuum le_rfl hm).comp
      ((show Measurable[inferInstance, MeasurableSpace.comap u mα] (@id Spin) from
        measurable_id'' hu.comap_le).prodMk measurable_id)
  refine ⟨hd,fun σ => ⟨?_,?_⟩⟩
  · rw [refreshCell_eq]
    exact div_nonneg (integral_nonneg fun τ => (hx.2 _).1) measureReal_nonneg
  exact (le_abs_self _).trans (Variation.abs_project vacuum u
    (F := X ∘ paste A) (fun _ => hx.abs _) (σ,σ))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat
end
