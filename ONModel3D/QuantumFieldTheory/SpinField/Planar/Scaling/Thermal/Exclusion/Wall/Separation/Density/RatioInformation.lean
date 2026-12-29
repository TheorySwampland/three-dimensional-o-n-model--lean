module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.Likelihood
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.Layer.Ramp.Definition

/-! The mean of the negative log likelihood of this angular redraw
is exactly the true-spin conditional information. -/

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

open Stress.Fixed.Construction.Displacement.Report (Layer.cmi Layer.marginalEntropy)

theorem ratio_information (J S T : Finset Site) :
    -(∫ σ, Real.log (ratio J S (J ∪ T) σ) ∂vacuum) = Layer.cmi (freeState betaChi) J S T := by
  have hl (A : Finset Site) :
      Integrable (fun σ => Real.log (density A σ)) vacuum :=
    Equator.Prior.Volume.integrable ((continuous A).log fun σ => (positive A σ).ne') vacuum
  have he : (J ∪ T) ∪ S = (J ∪ S) ∪ T := by
    rw [Finset.union_assoc,Finset.union_assoc,Finset.union_comm T S]
  have hv (σ) : Real.log (ratio J S (J ∪ T) σ) =
      Real.log (density (J ∪ S) σ) - Real.log (density J σ) +
      Real.log (density (J ∪ T) σ) - Real.log (density (J ∪ S ∪ T) σ) := by
    rw [ratio,Real.log_div (mul_pos (div_pos (positive _ _) (positive _ _))
      (positive _ _)).ne' (positive _ _).ne',
      Real.log_mul (div_pos (positive _ _) (positive _ _)).ne' (positive _ _).ne',
      Real.log_div (positive _ _).ne' (positive _ _).ne',he]
  have hm (A : Finset Site) : Layer.marginalEntropy (freeState betaChi) A =
      -(∫ σ, Real.log (density A σ) ∂vacuum) := rfl
  simp only [hv,Layer.cmi,hm]
  have h₀ := (hl (J ∪ S)).sub' (hl J)
  have h₁ : Integrable (fun σ => Real.log (density (J ∪ S) σ) - Real.log (density J σ) +
      Real.log (density (J ∪ T) σ)) vacuum := h₀.add (hl _)
  rw [integral_sub h₁ (hl _),integral_add h₀ (hl _),integral_sub (hl _) (hl _)]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat.LocalInfo
end
