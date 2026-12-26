module

public import ONModel3D.StatisticalMechanics.Cylinder.Projected.Definition
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

/-! Domination with an arbitrary energy index. The summable majorant
reduces the integral exchange to its countable support. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Projected

open MeasureTheory

theorem integral_series {X ι : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {B : ι → ℝ} {f : ι → X → ℂ} {g : X → ℂ}
    (hb : Summable B) (hm : ∀ i, AEStronglyMeasurable (f i) μ)
    (hf : ∀ i x, ‖f i x‖ ≤ B i) (hs : ∀ x, HasSum (fun i => f i x) (g x)) :
    HasSum (fun i => ∫ x, f i x ∂μ) (∫ x, g x ∂μ) := by
  have hz (i : ι) (hi : B i = 0) (x : X) : f i x = 0 :=
    norm_le_zero_iff.mp (hi ▸ hf i x)
  have hm₀ : Function.support (fun i => ∫ x, f i x ∂μ) ⊆ Function.support B := by
    intro i hi he
    exact hi (by simp [hz i he])
  have hf₀ (x : X) : Function.support (fun i => f i x) ⊆ Function.support B :=
    fun i hi he => hi (hz i he x)
  have : Countable (Function.support B) := hb.countable_support
  apply (hasSum_subtype_iff_of_support_subset hm₀).mp
  exact hasSum_integral_of_dominated_convergence
    (F := fun i : Function.support B => f i.val) (fun i _ => B i.val)
    (fun i => hm i.val) (fun i => ae_of_all _ (hf i.val))
    (ae_of_all _ fun _ => hb.subtype _) (integrable_const _)
    (ae_of_all _ fun x => (hasSum_subtype_iff_of_support_subset (hf₀ x)).mpr (hs x))

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Projected
end
