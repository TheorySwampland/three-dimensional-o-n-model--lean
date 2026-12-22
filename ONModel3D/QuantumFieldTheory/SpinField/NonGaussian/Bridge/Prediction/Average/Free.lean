module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Average.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Face.Result
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Free

/-! The fixed-spin average on the free graph agrees with conditional expectation under the finite free law. Tests only need to depend on the measured lattice sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction

open MeasureTheory Filter StatisticalMechanics StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.LayerBridge.Capacity
open scoped Topology ComplexConjugate InnerProductSpace ENNReal
open StatisticalMechanics.CenterPlane
open Face (signal prediction overlap continuous_signal)
variable {β : ℝ} (hβ : 0 ≤ β) (Λ S : Finset Site)

theorem free_density (η : Pattern 2 Λ) :
    density (freeGraph hβ Λ) 1 η = weight β Λ 0 η := by
  have hi := XY.Current.angleWeight_internal .blue β (Finset.Subset.refl Λ) (XY.points ↥Λ η)
  rw [XY.Current.interaction_internal] at hi
  rw [density_eq,Graph.weaken_one,freeGraph_charge]
  exact hi.trans (XY.free_weight β (Finset.Subset.refl Λ) η).symm

theorem free_integral {F : SpinConfiguration 2 → ℝ} (hc : Continuous F) :
    (∫ σ, F σ ∂(XY.freeLaw β Λ).toMeasure) =
      (∫ η, F (fillRegion Λ XY.aligned η) * density (freeGraph hβ Λ) 1 η
        ∂LeeYang.prior ↥Λ 2) / vacuum (freeGraph hβ Λ) 1 := by
  rw [← integral_density]
  simp only [free_density]
  exact integral_volumeLaw β Λ 0 XY.aligned ⟨F,hc⟩

def observedSites := Finset.univ.filter (fun x : ↥Λ => x.val ∈ S)

@[simp] theorem mem_observedSites (x : ↥Λ) : x ∈ observedSites Λ S ↔ x.val ∈ S := by
  simp [observedSites]

def estimate (i : Fin 2) (a : ↥Λ) (σ : SpinConfiguration 2) :=
  mean (freeGraph hβ Λ) (observedSites Λ S) (coord i a) fun x => σ x.val

variable (i : Fin 2) (a b : ↥Λ)

theorem estimate_cont : Continuous (estimate hβ Λ S i a) :=
  (mean_cont _ _ (coord_cont i a)).comp (continuous_pi fun x => continuous_apply x.val)

theorem estimate_depends : DependsOn (estimate hβ Λ S i a) (S : Set Site) :=
  fun _ _ h => mean_congr _ _ fun x hx => h x.val ((mem_observedSites _ _ x).mp hx)

theorem estimate_fill (η : Pattern 2 Λ) :
    estimate hβ Λ S i a (fillRegion Λ XY.aligned η) =
      mean (freeGraph hβ Λ) (observedSites Λ S) (coord i a) η := by
  exact mean_congr _ _ fun x _ => by simp [fillRegion]

theorem signal_fill (η : Pattern 2 Λ) :
    signal i a.val (fillRegion Λ XY.aligned η) = coord i a η := by
  simp [signal,coord,fillRegion]

theorem prediction_eq :
    prediction (XY.freeLaw β Λ) S i a.val =ᵐ[(XY.freeLaw β Λ).toMeasure] estimate hβ Λ S i a := by
  have hc := estimate_cont hβ Λ S i a
  refine condExp_eq_of_tests ((continuous_signal i _).integrable_of_hasCompactSupport
    (.of_compactSpace _)) (hc.integrable_of_hasCompactSupport (.of_compactSpace _))
    (measurable_observed hc.measurable (estimate_depends hβ Λ S i a)) ?_
  intro H hH
  rw [free_integral hβ Λ ((continuous_signal i a.val).fun_mul H.continuous),
    free_integral hβ Λ (hc.fun_mul H.continuous)]
  simp only [signal_fill,estimate_fill]
  refine congrArg (· / _) (mean_projection (freeGraph hβ Λ) (observedSites Λ S)
    (coord_cont i a) (H.continuous.comp (continuous_fill Λ XY.aligned)) ?_)
  intro η ξ
  apply hH
  intro x hx
  by_cases h : x ∈ Λ
  · have hm : (⟨x,h⟩ : ↥Λ) ∈ observedSites Λ S := (mem_observedSites _ _ _).mpr hx
    simp only [fillRegion,dite_eq_left h,splice,ite_eq_left hm]
  simp [fillRegion,h]

theorem overlap_free :
    overlap (XY.freeLaw β Λ) S i a.val b.val =
      (∫ η, mean (freeGraph hβ Λ) (observedSites Λ S) (coord i a) η * coord i b η *
        density (freeGraph hβ Λ) 1 η ∂LeeYang.prior ↥Λ 2) / vacuum (freeGraph hβ Λ) 1 := by
  rw [Face.overlap_eq]
  refine Eq.trans (integral_congr_ae ((prediction_eq hβ Λ S i a).mul
    (EventuallyEq.rfl (f := signal i b.val)))) ?_
  simp only [Pi.mul_apply]
  rw [free_integral hβ Λ ((estimate_cont hβ Λ S i a).fun_mul (continuous_signal i b.val))]
  simp only [signal_fill,estimate_fill]

theorem signal_free :
    (∫ σ, signal i a.val σ * signal i b.val σ ∂(XY.freeLaw β Λ).toMeasure) =
      (∫ η, coord i a η * coord i b η * density (freeGraph hβ Λ) 1 η ∂LeeYang.prior ↥Λ 2) /
        vacuum (freeGraph hβ Λ) 1 := by
  rw [free_integral hβ Λ ((continuous_signal i a.val).fun_mul (continuous_signal i b.val))]
  simp only [signal_fill]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction
end
