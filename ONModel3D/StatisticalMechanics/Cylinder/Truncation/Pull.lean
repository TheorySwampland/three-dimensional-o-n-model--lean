module

public import ONModel3D.StatisticalMechanics.Cylinder.Truncation.Product

/-! Pull a pair of normalized amplitudes back by a measure-preserving coordinate change. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Truncation

open MeasureTheory Filter Hellinger
open scoped Topology

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
  {a b : X → ℝ} {c d : Y → ℝ} {K J : ℝ}

variable [OpensMeasurableSpace X]

theorem change (T : X → X) (hp : MeasurePreserving T μ μ)
    {f : X → ℝ} (hf : Continuous f) :
    (∫ x, f (T x) ∂μ) = ∫ x, f x ∂μ := by
  conv_rhs => rw [← hp.map_eq, integral_map hp.measurable.aemeasurable hf.aestronglyMeasurable]

theorem pull {T : X → X} (ht : Continuous T) (hp : MeasurePreserving T μ μ)
    (h : Density μ a b K) : Density μ (a ∘ T) (b ∘ T) K := by
  refine ⟨h.ca.comp ht, h.cb.comp ht, fun x => h.pa _, fun x => h.pb _, ?_, ?_,
    hp.integrable_comp_of_integrable h.fourth, ?_⟩
  · exact (change _ hp (f := fun x => a x ^ 2) (h.ca.pow 2)).trans h.na
  · exact (change _ hp (f := fun x => b x ^ 2) (h.cb.pow 2)).trans h.nb
  · exact (change _ hp (f := fun x => a x ^ 4 / b x ^ 2)
      ((h.ca.pow 4).div (h.cb.pow 2) (fun x => (pow_pos (h.pb x) 2).ne'))).trans_le h.bound

theorem flip {T V : X → X} (hv : Continuous V) (hp : MeasurePreserving T μ μ)
    (he : Function.LeftInverse V T) (ha : Continuous a) :
    (∫ x, a x * a (V x) ∂μ) = ∫ x, a x * a (T x) ∂μ := by
  rw [← change T hp (f := fun x => a x * a (V x)) (ha.mul (ha.comp hv))]
  simp only [he _, mul_comm]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Truncation
end
