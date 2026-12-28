module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Cluster.Relabel

/-! # Exact single-end recovery from the active FK record -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Cluster

open NonGaussian Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Gap.Arm
open StatisticalMechanics StatisticalMechanics.PhaseDiagram MeasureTheory
open LayerBridge.Twist (graphWeight)
open WallGate
open Classical

variable {A U B Ω : Finset Site} {ω : BondState A} {i : Fin 2} {x y : Site}

variable (o : ↥Ω) {F G : (↥Ω → Circle) → ℝ}

theorem integral_rotate (ha : A ⊆ Ω) (U : Finset Site) (ω : BondState A)
    (hF : Continuous F) (hf : ∀ z w : ↥Ω → Circle, (∀ i ∈ region Ω A, z i = w i) → F z = F w) :
    (∫ a, inner o ω a * (∑ u, ∑ v, F (rotate o U ω a u v)) ∂XY.product ↥Ω) =
      (Fintype.card (↥Ω → Bool) : ℝ)^2 * ∫ a, inner o ω a * F a ∂XY.product ↥Ω := by
  refine Eq.trans ?_ (integral_flip (q o U ω 0) (q o U ω 1) ((continuous_inner o ω).mul hF))
  refine integral_congr_ae (Filter.Eventually.of_forall fun a => ?_)
  simp only [inner_flip o ha,← Finset.mul_sum]
  by_cases hk : inner o ω a = 0
  · simp only [hk,zero_mul]
  refine congrArg (inner o ω a * ·) (Fintype.sum_equiv (relabel a 0) _ _ fun u =>
    Fintype.sum_equiv (relabel a 1) _ _ fun v => hf _ _ fun j _ => ?_)
  exact congrFun (rotate_eq_flip o ha U hk u v) j

/-- The independent signs average exactly to the original local integral.
A wall test may be kept fixed while all signs it cannot see are integrated out. -/
theorem integral (ha : A ⊆ Ω) (hu : U ⊆ A) (hb : B ⊆ A) (ω : BondState A)
    (hF : Continuous F) (hG : Continuous G)
    (hf : ∀ z w : ↥Ω → Circle, (∀ i ∈ region Ω U, z i = w i) → F z = F w)
    (hg : ∀ z w : ↥Ω → Circle, (∀ i ∈ region Ω B, z i = w i) → G z = G w) :
    (∫ a, inner o ω a * (∑ u, ∑ v, read o U B ω F a u v * G (rotate o U ω a u v))
      ∂XY.product ↥Ω) = (Fintype.card (↥Ω → Bool) : ℝ)^2 *
        ∫ a, inner o ω a * (F a * G a) ∂XY.product ↥Ω := by
  refine Eq.trans ?_ (integral_rotate o ha U ω (hF.mul hG) ?_)
  · refine integral_congr_ae (Filter.Eventually.of_forall fun a => ?_)
    exact congrArg (inner o ω a * ·) (hide_sum (fun u v => F (rotate o U ω a u v))
      (rotate_reads o U B ω hg a))
  exact fun z w h => congrArg₂ (· * ·) (hf z w fun j hj => h j (region_mono hu hj))
    (hg z w fun j hj => h j (region_mono hb hj))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Cluster
end
