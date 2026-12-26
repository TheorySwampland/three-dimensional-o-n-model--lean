module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Endpoint.Gaussian
public import ONModel3D.StatisticalMechanics.Stiffness.Mark.Angle

/-! On a product of increments, mean-one factors at all as yet unread
times can be removed. Both integrability and the identity hold for an
arbitrary complex integrable test of the observed prefix. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Endpoint

open MeasureTheory Finset Four.Stream
open scoped ComplexConjugate ENNReal

variable {m : ℕ} {s Δ β t p B : ℝ} {A C D : ℂ}

variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

theorem integral_fresh {f : (Fin m → X) → ℂ} {g : X → ℂ}
    (hf : Integrable f (Measure.pi fun _ => μ)) (hg : Integrable g μ)
    (h1 : (∫ x, g x ∂μ) = 1) (i : Fin m)
    (hi : ∀ w x, f (Function.update w i x) = f w) :
    Integrable (fun w => f w * g (w i)) (Measure.pi fun _ => μ) ∧
    (∫ w, f w * g (w i) ∂Measure.pi fun _ => μ) = ∫ w, f w ∂Measure.pi fun _ => μ := by
  have hp := Stiffness.Mark.measurePreserving_update μ i
  have hk := (measurePreserving_eval (fun _ : Fin m => μ) i).integrable_comp_of_integrable hg
  have hm : AEStronglyMeasurable (fun w => f w * g (w i)) (Measure.pi fun _ => μ) :=
    hf.aestronglyMeasurable.mul hk.aestronglyMeasurable
  constructor
  · apply (hp.integrable_comp hm).mp
    simp only [Function.comp_def, hi, Function.update_self]
    exact hf.mul_prod hg
  rw [← hp.map_eq] at hm
  have he := integral_map hp.measurable.aemeasurable hm
  rw [hp.map_eq] at he
  rw [he]
  simp only [hi, Function.update_self, integral_prod_mul f g, h1, mul_one]

theorem integral_remaining {f : (Fin m → X) → ℂ} {g : X → ℂ}
    (hf : Integrable f (Measure.pi fun _ => μ)) (hg : Integrable g μ)
    (h1 : (∫ x, g x ∂μ) = 1) (S : Finset (Fin m))
    (hfresh : ∀ i ∈ S, ∀ w x, f (Function.update w i x) = f w) :
    Integrable (fun w => f w * ∏ i ∈ S, g (w i)) (Measure.pi fun _ => μ) ∧
    (∫ w, f w * ∏ i ∈ S, g (w i) ∂Measure.pi fun _ => μ) =
      ∫ w, f w ∂Measure.pi fun _ => μ := by
  induction S using Finset.induction_on with
  | empty => simpa only [prod_empty, mul_one, and_true] using hf
  | @insert i S hi ih =>
    obtain ⟨hk, he⟩ := ih fun j hj => hfresh j (mem_insert_of_mem hj)
    have hu (w : Fin m → X) (x : X) :
        f (Function.update w i x) * ∏ j ∈ S, g (Function.update w i x j) =
          f w * ∏ j ∈ S, g (w j) := by
      rw [hfresh i (mem_insert_self _ _)]
      congr 1
      exact prod_congr rfl fun j hj => by
        rw [Function.update_of_ne (ne_of_mem_of_not_mem hj hi)]
    have h := integral_fresh hk hg h1 i hu
    have eq (w : Fin m → X) : (∏ j ∈ insert i S, g (w j)) = (∏ j ∈ S, g (w j)) * g (w i) := by
      rw [prod_insert hi, mul_comm]
    simp only [eq, ← mul_assoc]
    exact ⟨h.1, h.2.trans he⟩

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Endpoint
end
