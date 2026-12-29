module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.RedrawProducts

/-! Drawing the missing spins from their vacuum conditional law has
the explicit density ratio on the full local observation. -/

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

theorem redraw_ratio (hj : J ⊆ A) (hs : Disjoint S A) (hx : Valid X)
    (hd : DependsOn X ((A ∪ S : Finset Site) : Set Site)) :
    (∫ σ, average (S : Set Site)ᶜ J X σ ∂vacuum) =
      ∫ σ, ratio J S A σ * X σ ∂vacuum := by
  let R := ratio J S A
  let μ := vacuum.withDensity (fun σ => ENNReal.ofReal (R σ))
  have hc : Continuous R := ratio_continuous J S A
  have hp (σ) : 0 ≤ R σ := (ratio_pos J S A σ).le
  have hi := Equator.Prior.Volume.integrable hc vacuum
  have hm : IsFiniteMeasure μ := by
    refine isFiniteMeasure_withDensity ?_
    rw [← ofReal_integral_eq_lintegral_ofReal hi (.of_forall hp)]
    exact ENNReal.ofReal_ne_top
  have hu (Y : Reading) : (∫ σ, Y σ ∂μ) = ∫ σ, R σ * Y σ ∂vacuum := by
    rw [show μ = vacuum.withDensity (fun σ => ENNReal.ofReal (R σ)) from rfl,
      integral_withDensity_eq_integral_toReal_smul hc.measurable.ennreal_ofReal
        (.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (.of_forall fun σ => ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (hp σ),smul_eq_mul]
  exact (redraw_products (μ := μ) (J := J) (fun Y Z hy hz hY hZ =>
    (hu _).trans (product_test hj hs hy hY hz hZ)) hx hd).symm.trans (hu X)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat.LocalInfo
end
