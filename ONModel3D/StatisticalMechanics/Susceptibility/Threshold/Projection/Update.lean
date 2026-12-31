module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Projection.Definition
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Determinant.Wall
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Tail.Joining.Outside
import ONModel3D.StatisticalMechanics.LayerBridge.Exterior.Kernel

/-! The L² projection and the Gibbs update agree for any infinite volume
Gibbs state at the specified temperature. Nested updates agree pointwise,
which allows their use in a different finite reference law as well. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Projection

open MeasureTheory CenterPlane Synchronous
open Determinant (predict)
open QuantumFieldTheory.SpinField
open Planar.Scaling.Thermal.Bond (ball)
open Planar.Scaling.Thermal.Detect (gibbsAverage)
open LayerBridge.Exterior (updates_kernel)

variable {ν : State} {β : ℝ} {A B : Finset Site}

theorem predict_apply (β : ℝ) (A : Finset Site) (X : Reading) (σ : SpinConfiguration 2) :
    predict β A X σ = resample β A X σ :=
  integral_updateLaw _ _ _ _

theorem predict_tower (β : ℝ) (h : A ⊆ B) (X : Reading) :
    predict β B (predict β A X) = predict β B X := by
  ext σ
  exact ((updates_kernel β h σ).integral
    (X.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))).symm

theorem predict_exterior (β : ℝ) (A : Finset Site) (X : Reading) :
    DependsOn (predict β A X) (A : Set Site)ᶜ := by
  have h : ⇑(predict β A X) = resample β A X := funext (predict_apply β A X)
  rw [h]
  exact dependsOn_of_observed (Critical.Tail.Joining.measurable_resample_outside β A X)

theorem predict_condExp (hg : IsGibbsState β ν) (A : Finset Site) (X : Reading) :
    ⇑(predict β A X) =ᵐ[ν.toMeasure] ν.toMeasure[⇑X | observed 2 (A : Set Site)ᶜ] :=
  Filter.EventuallyEq.trans (Filter.Eventually.of_forall (predict_apply β A X))
    (Critical.Tail.Joining.resample_condExp hg _ _)

theorem project_vec (hg : IsGibbsState β ν) (A : Finset Site) (X : Reading) :
    (outside ν A).starProjection (vec ν X) = vec ν (predict β A X) := by
  have hx : MemLp X 2 ν.toMeasure :=
    X.continuous.memLp_of_hasCompactSupport (.of_compactSpace _)
  have hu := hx.condExpL2_ae_eq_condExp (𝕜 := ℝ) (observed_le 2 (A : Set Site)ᶜ)
  have hv : vec ν X = hx.toLp X :=
    Lp.ext ((vec_ae ν X).trans hx.coeFn_toLp.symm)
  rw [hv]
  exact Lp.ext (hu.trans ((predict_condExp hg A X).symm.trans (vec_ae ν _).symm))

theorem P_vec (hg : IsGibbsState β ν) (r : ℝ) (X : Reading) :
    P ν r (vec ν X) = vec ν (predict β (ball r) X) :=
  project_vec hg _ _

theorem D_eq (hg : IsGibbsState β ν) (X : Reading) (r : ℝ) :
    D ν X r = (eLpNorm (gibbsAverage β (ball r) X) 2 ν.toMeasure).toReal := by
  rw [D, P_vec hg, Lp.norm_def, eLpNorm_congr_ae (vec_ae ν _)]
  rfl

theorem P_nested (hg : IsGibbsState β ν) {r : ℝ} (h : A ⊆ ball r) (X : Reading) :
    P ν r (vec ν (predict β A X)) = P ν r (vec ν X) := by
  rw [P_vec hg, predict_tower β h, P_vec hg]

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Projection
end
