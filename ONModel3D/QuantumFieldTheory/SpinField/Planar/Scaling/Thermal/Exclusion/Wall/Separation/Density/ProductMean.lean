module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.Likelihood

/-! Integrating the likelihood ratio replaces the observation
of S by its conditional average at J, even when more angular
information is retained in A. -/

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
open Equator.Prior.Volume (mean_depends' mean_inter integral_mean_mul_of)
open Equator.Prior

theorem product_mean (hj : J ⊆ A) (hs : Disjoint S A)
    (hx : Valid X) (hX : DependsOn X (A : Set Site))
    (hy : Valid Y) (hY : DependsOn Y (S : Set Site)) :
    (∫ σ, ratio J S A σ * (X σ * Y σ) ∂vacuum) =
      ∫ σ, X σ * Volume.mean J (weight J S Y) σ ∂vacuum := by
  let W := weight J S Y
  have hw : IsBoundedObservable W := weight_bound J S hy
  have hw' := mean_bound J hw
  have hd : DependsOn (fun σ => ratio J S A σ * (X σ * Y σ))
      ((A ∪ S : Finset Site) : Set Site) := by
    intro σ τ he
    exact congrArg₂ (· * ·) (ratio_depends hj he) (congrArg₂ (· * ·)
      ((hX.mono (Finset.coe_subset.mpr Finset.subset_union_left)) he)
      ((hY.mono (Finset.coe_subset.mpr Finset.subset_union_right)) he))
  have he : DependsOn (fun σ => X σ * Volume.mean J W σ) (A : Set Site) :=
    fun _ _ h => congrArg₂ (· * ·) (hX h)
      ((mean_depends' W J).mono (Finset.coe_subset.mpr hj) h)
  have hu : DependsOn (fun σ => density A σ * X σ) (A : Set Site) :=
    fun _ _ h => congrArg₂ (· * ·) (local_density A h) (hX h)
  have h₁ : A ∩ (J ∪ S) = J := by
    ext x
    rw [Finset.mem_inter,Finset.mem_union]
    exact ⟨fun h => h.2.resolve_right (Finset.disjoint_right.mp hs h.1),
      fun h => ⟨hj h,Or.inl h⟩⟩
  have h₂ : Volume.mean A W = Volume.mean J W := by
    rw [show W = weight J S Y from rfl,mean_inter (weight_depends J hY) A,h₁]
  have hv : IsBoundedObservable X := ⟨hx.1,1,hx.abs⟩
  have h₃ := integral_mean_mul_of
    ((hw.mul ((IsBoundedObservable.of_continuous (continuous A)).mul hv)).integrable
      ⟨haar,inferInstance⟩) hu
  rw [h₂] at h₃
  rw [integral_density ((ratio_continuous J S A).measurable.fun_mul (hx.1.fun_mul hy.1)) hd,
    integral_density (hx.1.fun_mul hw'.1) he]
  refine Eq.trans ?_ (h₃.symm.trans ?_)
  · refine integral_congr_ae (.of_forall fun σ => ?_)
    dsimp only [ratio,W,weight]
    rw [← mul_assoc,mul_div_cancel₀ _ (positive (A ∪ S) σ).ne']
    ring
  refine integral_congr_ae (.of_forall fun σ => ?_)
  dsimp only
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat.LocalInfo
end
