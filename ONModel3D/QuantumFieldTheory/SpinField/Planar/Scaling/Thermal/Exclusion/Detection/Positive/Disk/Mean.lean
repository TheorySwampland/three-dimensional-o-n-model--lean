module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Finite

/-! Haar averaging over an embedded core is self-adjoint on
continuous tests of any larger window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk

open Filter MeasureTheory StatisticalMechanics PhaseDiagram Function
open scoped Classical InnerProductSpace Topology
open Wall (Observable vacuum)
open Transfer (plane)
open Rank (Patch element coord bottom)
open FixedCenter.Large.Projection (lift inner_lift)

variable {h : ℕ}

namespace Gibbs

variable {I J : Type} [Fintype I] [Fintype J] (j : I ↪ J)

def substitute : C(Config J × Config I,Config J) :=
  ⟨fun p => PhaseDiagram.overwrite j p.1 p.2,by
    refine continuous_pi fun x => ?_
    by_cases hx : x ∈ Set.range j
    · obtain ⟨i,rfl⟩ := hx
      simp only [overwrite_at]
      exact (continuous_apply i).comp continuous_snd
    simp only [overwrite_outside _ _ _ hx]
    exact (continuous_apply x).comp continuous_fst⟩

omit [Fintype J] in
theorem twice (σ : Config J) (x y : Config I) :
    substitute j (substitute j (σ,x),y) = substitute j (σ,y) := by
  funext i
  by_cases hi : i ∈ Set.range j
  · obtain ⟨a,rfl⟩ := hi
    simp [substitute]
  simp [substitute,overwrite_outside j _ _ hi]

def mean (f : Test J) : Test J :=
  ⟨fun σ => ∫ x, f (substitute j (σ,x)) ∂prior I,
    continuous_integral (f := fun σ x => f (substitute j (σ,x)))
      (f.continuous.comp (substitute j).continuous)⟩

theorem mean_at (f : Test J) (σ : Config J) (x : Config I) :
    mean j f (substitute j (σ,x)) = mean j f σ := by
  unfold mean
  simp only [ContinuousMap.coe_mk,twice]

theorem mean_positive {f : Test J} (hf : ∀ x, 0 < f x) (σ : Config J) :
    0 < mean j f σ :=
  strict (f.continuous.comp ((substitute j).continuous.comp
    (continuous_const.prodMk continuous_id))) (fun _ => hf _)

theorem mean_balance (f g : Test J) :
    (∫ σ, f σ * mean j g σ ∂prior J) = ∫ σ, mean j f σ * g σ ∂prior J := by
  have hi (a b : Test J) : Integrable (fun σ => a σ * b σ) (prior J) :=
    (a.continuous.mul b.continuous).integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [← sub_eq_zero,← integral_sub (hi ..) (hi ..)]
  refine integral_spinProduct_zero_of_overwrite j ((hi ..).sub (hi ..)) fun σ => ?_
  have ht (a b : Test J) :
      Integrable (fun x => a (substitute j (σ,x)) * b (substitute j (σ,x))) (prior I) :=
    ((a.continuous.mul b.continuous).comp ((substitute j).continuous.comp
      (continuous_const.prodMk continuous_id))).integrable_of_hasCompactSupport
        (.of_compactSpace _)
  change (∫ x, f (substitute j (σ,x)) * mean j g (substitute j (σ,x)) -
      mean j f (substitute j (σ,x)) * g (substitute j (σ,x)) ∂prior I) = 0
  rw [integral_sub (ht ..) (ht ..)]
  simp only [mean_at,integral_mul_const,integral_const_mul]
  exact sub_self _

end Gibbs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk
end
