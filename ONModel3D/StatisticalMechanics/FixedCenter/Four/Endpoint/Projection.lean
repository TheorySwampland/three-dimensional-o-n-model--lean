module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Endpoint.Future

/-! A projection rule for complex weights on a finite mesh. The test at
the selected time only needs to be integrable after multiplication by
its weight, while the full weight is only assumed measurable. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Endpoint

open MeasureTheory Finset Four.Stream
open scoped ComplexConjugate ENNReal

variable {m : ℕ} {s Δ β t p B : ℝ} {A C D : ℂ}

variable {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
  {μ : Measure X} {ν : Measure Y} {ρ : Measure Z}

theorem pull {p : Y → Z} (hp : MeasurePreserving p ν ρ)
    {f : Z → ℂ} (hf : Measurable f) :
    (∫ y, f (p y) ∂ν) = ∫ z, f z ∂ρ := by
  rw [← hp.map_eq]
  exact (integral_map hp.measurable.aemeasurable hf.aestronglyMeasurable).symm

theorem weighted_projection [IsProbabilityMeasure μ]
    {P : (Fin m → X) → Y} {e : Y → Z} {ψ : Y → ℂ} {f : Z → ℂ} {g : X → ℂ}
    (hp : MeasurePreserving P (Measure.pi fun _ => μ) ν)
    (he : MeasurePreserving e ν ρ) (hψ : Measurable ψ)
    (hf : Measurable f) (hi : Integrable f ρ)
    (hg : Integrable g μ) (h1 : (∫ x, g x ∂μ) = 1) (j : Fin m)
    (hprefix : ∀ i : Fin m, ¬i ≤ j → ∀ W x, e (P (Function.update W i x)) = e (P W))
    (hmul : ∀ W, ψ (P W) = f (e (P W)) * ∏ i : Fin m with ¬i ≤ j, g (W i)) :
    Integrable ψ ν ∧ (∫ y, ψ y ∂ν) = ∫ z, f z ∂ρ := by
  have hu := integral_remaining ((he.comp hp).integrable_comp_of_integrable hi) hg h1
    (univ.filter fun i => ¬i ≤ j)
    (fun i hi W x => congrArg f (hprefix i (mem_filter.mp hi).2 W x))
  constructor
  · refine (hp.integrable_comp hψ.aestronglyMeasurable).mp ?_
    exact hu.1.congr (ae_of_all _ fun W => (hmul W).symm)
  rw [← pull hp hψ, ← pull (he.comp hp) hf]
  exact (integral_congr_ae (ae_of_all _ hmul)).trans hu.2

theorem accum_update (j i : Fin m) (hi : ¬i ≤ j) (W : Fin m → ℂ) (x : ℂ) :
    Polar.accum (Function.update W i x) j = Polar.accum W j := by
  unfold Polar.accum
  congr 1
  exact sum_congr rfl fun k hk => Function.update_of_ne
    (show k ≠ i from fun h => hi (h ▸ (mem_filter.mp hk).2)) x W

theorem last_split (j : Fin m) (W : Fin m → ℂ) :
    Polar.last (Polar.accum W) = Polar.accum W j + ∑ i : Fin m with ¬i ≤ j, W i := by
  rw [Polar.last_accum, Polar.accum, add_assoc, sum_filter_add_sum_filter_not]

theorem q_sum {I : Type} (t : ℝ) (A C : ℂ) (S : Finset I) (W : I → ℂ) :
    q t A C (∑ i ∈ S, W i) = ∏ i ∈ S, q t A C (W i) := by
  simp only [q_bend, bend_eq, map_sum, mul_sum, ← sum_add_distrib, Complex.exp_sum]

theorem q_last_split (t : ℝ) (A C : ℂ) (j : Fin m) (W : Fin m → ℂ) :
    q t A C (Polar.last (Polar.accum W)) =
      q t A C (Polar.accum W j) * ∏ i : Fin m with ¬i ≤ j, q t A C (W i) := by
  rw [last_split j, q_add, q_sum]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Endpoint
end
