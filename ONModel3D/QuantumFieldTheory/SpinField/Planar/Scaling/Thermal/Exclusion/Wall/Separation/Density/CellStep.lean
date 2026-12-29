module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.CellCost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.CellExchange
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.LocalStep

/-! Insert the projected density of a rectangular observation
in the local comparison on an intermediate separating shell. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat

open Filter MeasureTheory StatisticalMechanics
open Recovery.Block
open Recovery.Cell (information information_le measurable_local)

variable {α : Type} {u : Spin → α} {A D E : Set Site} {X Y : Reading}

variable [Fintype α] [mα : MeasurableSpace α] [MeasurableSingletonClass α]
    {K : Spin × Spin → ℝ} {ε : ℝ} {I : Finset Site}

theorem cell_step (ha : A ⊆ I) (hu : Measurable[information A] u)
    (hk : Compact.Joint vacuum (information A) (information (rim I)) K)
    (he : (∫ q, |K q - Variation.project vacuum u K q| ∂vacuum.prod vacuum) ≤ ε) :
    LocalStep I (A ∪ rim I) (refreshCell A u) ε := by
  have hd : DependsOn u A := by
    rw [Recovery.Cell.information_eq] at hu
    exact CenterPlane.dependsOn_of_observed hu
  have hh : (I : Set Site)ᶜ ⊆ Aᶜ := Set.compl_subset_compl.mpr ha
  refine ⟨fun _ hx => refreshCell_valid _ (hu.mono (information_le _) le_rfl) hx,
    fun _ hx => (refreshCell_on hd hx).mono (Set.union_subset Set.subset_union_left Set.Subset.rfl),
    fun _ hx hs => cell_cost hu hk he hx hs,?_⟩
  intro J hj Y X hy hY hx
  exact cell_exchange (ha.trans Set.subset_union_left) hd
    ((hj.trans (rim_out _)).trans hh) hy (hY.mono hh) hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat
end
