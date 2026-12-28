module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Density.Test
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.Layer.Ramp.Wall
import ONModel3D.StatisticalMechanics.LayerBridge.Update

/-! A one-sided finite-energy comparison. The exterior test keeps
its exact marginal. Dropping the boundary bonds of the other window
costs only the size of a set covering its exterior neighbors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Density

open MeasureTheory Finset StatisticalMechanics NonGaussian
open LayerBridge (integral_update_le_gate gateDensity gated_self)
open LayerBridge.Surface (InRegion updates_iff)
open Stress.Fixed.Construction.Displacement.Report.Layer.Ramp (neighbors)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {U V W J Λ : Finset Site}

theorem in_region (σ : SpinConfiguration 2) (hi : neighborhood U ⊆ Λ) :
    InRegion betaChi U (volumeLaw betaChi Λ 0 σ) := by
  intro D hd
  exact updates_iff.mpr (integral_resample_of_interior betaChi ((neighbors hd).trans hi) 0 σ)

def free (W : Finset Site) : Density W where
  f := ⟨fun x => weight betaChi W 0 x / ∫ y, weight betaChi W 0 y ∂reference 2 W,
    (continuous_weight betaChi W 0).div_const _⟩
  pos _ := div_pos (Real.exp_pos _) (partition_pos _ _ _)
  mass := by
    change (∫ x, weight betaChi W 0 x / (∫ y, weight betaChi W 0 y ∂reference 2 W)
      ∂reference 2 W) = 1
    rw [integral_div, div_self (partition_pos _ _ _).ne']

theorem update_product (hd : Disjoint V W) (hj : neighborhood W ⊆ W ∪ J)
    (F : C(Pattern 2 V, ℝ)) (G : C(Pattern 2 W, ℝ))
    (hF : ∀ x, 0 ≤ F x) (hG : ∀ y, 0 ≤ G y) (σ : SpinConfiguration 2) :
    (∫ τ, observe F τ * observe G τ ∂(updateLaw betaChi W σ).toMeasure) ≤
      Real.exp (12 * |betaChi| * J.card) * observe F σ *
        ∫ y, G y * (free W).f y ∂reference 2 W := by
  have hf (η : Pattern 2 W) : observe F (fillRegion W σ η) = observe F σ := by
    apply congrArg F
    funext i
    exact dite_eq_right (disjoint_left.mp hd i.property)
  have hg (η : Pattern 2 W) : observe G (fillRegion W σ η) = G η := by
    apply congrArg G
    funext i
    exact dite_eq_left i.property
  have he (η : Pattern 2 W) : gateDensity betaChi W W σ η = (free W).f η := by
    simp only [gateDensity, gated_self]
    rfl
  refine (integral_update_le_gate betaChi (Subset.refl W) hj (observe F * observe G)
    (fun _ => mul_nonneg (hF _) (hG _)) σ).trans_eq ?_
  simp only [ContinuousMap.mul_apply, hf, hg, he, mul_assoc, integral_const_mul]

theorem energy_tests (hν : InRegion betaChi (V ∪ W) ν)
    (hd : Disjoint V W) (hj : neighborhood W ⊆ W ∪ J) :
    Tests ν (marginal (hν V subset_union_left).window) (free W)
      (12 * |betaChi| * J.card) := by
  intro F G hF hG
  let c := Real.exp (12 * |betaChi| * J.card)
  let z := ∫ y, G y * (free W).f y ∂reference 2 W
  have hi := (observe F).continuous.integrable_of_hasCompactSupport
    (μ := ν.toMeasure) (.of_compactSpace _)
  have ht := ((observe F).continuous.mul (observe G).continuous).integrable_of_hasCompactSupport
    (μ := ν.toMeasure) (.of_compactSpace _)
  have hu := hν W subset_union_right
  refine (hu.integral ht).trans_le ?_
  refine (integral_mono (hu.integrable ht) ((hi.const_mul c).mul_const z)
    (update_product hd hj F G hF hG)).trans_eq ?_
  rw [integral_mul_const, integral_const_mul, integral_windowDensity (hν V subset_union_left).window]
  rfl

theorem energy (hν : InRegion betaChi (V ∪ W) ν)
    (hd : Disjoint V W) (hj : neighborhood W ⊆ W ∪ J) :
    Nonempty (Split ν V W (12 * |betaChi| * J.card)) :=
  of_tests hd (hν _ (Subset.refl _)).window (energy_tests hν hd hj)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Density
end
