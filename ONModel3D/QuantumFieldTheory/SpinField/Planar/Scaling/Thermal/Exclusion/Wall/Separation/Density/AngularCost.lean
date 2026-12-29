module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.RedrawLaw
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.LogLoss
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.RatioInformation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.Seam

/-! Conditional information of a seam controls the full angular
replacement defect in its surrounding box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat.LocalInfo

open Filter MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open NonGaussian.Threshold (free_at_chi)
open PhaseDiagram.XY (freeState)
open Equator.Prior.Volume (haar integrable)
open scoped Topology

variable {S J T A B : Finset Site} {X Y Z R : Reading} {ε : ℝ}

open Stress.Fixed.Construction.Displacement.Report (Layer.cmi)

theorem defect (hs : Disjoint S (J ∪ T)) (he : 0 < ε)
    (hi : Layer.cmi (freeState betaChi) J S T ≤ ε^2/4) :
    Defect S J T ε := by
  intro X hx hd
  have h : DependsOn X (((J ∪ T) ∪ S : Finset Site) : Set Site) := by
    refine hd.mono ?_
    simp only [Finset.coe_union]
    rw [Set.union_assoc,Set.union_comm (S : Set Site)]
  rw [redraw_ratio Finset.subset_union_left hs hx h]
  apply log_loss (ratio_continuous ..) (ratio_pos J S (J ∪ T))
    (ratio_mass Finset.subset_union_left hs) _ he hx
  rw [ratio_information]
  exact hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat.LocalInfo
end
