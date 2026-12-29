module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.ProductMean
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.ZeroProjection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Replica

/-! The predicted angular reading and the explicit Haar likelihood
give the same integral on every product of local readings. -/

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

open Stress.Fixed (IsBoundedObservable)
open Equator.Prior.Volume (mean_depends')

theorem product_test (hj : J ⊆ A) (hs : Disjoint S A)
    (hx : Valid X) (hX : DependsOn X (A : Set Site))
    (hy : Valid Y) (hY : DependsOn Y (S : Set Site)) :
    (∫ σ, ratio J S A σ * (X σ * Y σ) ∂vacuum) =
      ∫ σ, X σ * predictOld J Y σ ∂vacuum := by
  have hw := mean_bound J (weight_bound J S hy)
  have hv : IsBoundedObservable X := ⟨hx.1,1,hx.abs⟩
  have hp := predictOld_valid J hx
  have hq := predictOld_valid J hy
  have hd := predictOld_on J X
  have h₁ := product_mean (Finset.Subset.refl J) (hs.mono_right hj) hp hd hy hY
  simp only [ratio_self,Pi.one_apply,one_mul] at h₁
  rw [product_mean hj hs hx hX hy hY,projected_integral (hx.int vacuum) hw.1
    (mean_depends' _ J) ((hv.mul hw).integrable (freeState betaChi)),← h₁,
    ← inner_predict hx hq (predictOld_on J Y)]
  simp_rw [mul_comm (predictOld J X _)]
  exact (inner_predict hy hp hd).symm

theorem ratio_mass (hj : J ⊆ A) (hs : Disjoint S A) :
    (∫ σ, ratio J S A σ ∂vacuum) = 1 := by
  have hv : Valid (fun _ => (1:ℝ)) := ⟨measurable_const,fun _ => ⟨zero_le_one,le_rfl⟩⟩
  simpa only [predictOld,integral_const,probReal_univ,one_smul,mul_one] using
    product_test hj hs hv (fun _ _ _ => rfl) hv (fun _ _ _ => rfl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat.LocalInfo
end
