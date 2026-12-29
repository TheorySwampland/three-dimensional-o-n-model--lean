module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Refresh.Basic

/-! Refreshing a single coordinate leaves the conditional product law unchanged. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Product

open Function MeasureTheory ProbabilityTheory Set

variable {ι C X : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace X]

private theorem update_preserving (μ : ι → Measure X) [∀ i, IsProbabilityMeasure (μ i)] (i : ι) :
    MeasurePreserving (fun w : (ι → X) × X => update w.1 i w.2)
      ((Measure.pi μ).prod (μ i)) (Measure.pi μ) := by
  have hm := measurable_update' (X := fun _ : ι => X) (a := i)
  refine ⟨hm, (Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have he : (fun w : (ι → X) × X => update w.1 i w.2) ⁻¹' univ.pi s =
      (univ.pi (update s i univ)) ×ˢ s i := by
    ext p
    simp only [mem_preimage, mem_pi, mem_univ, true_implies, mem_prod]
    constructor
    · intro h
      refine ⟨fun j => ?_, by simpa using h i⟩
      by_cases hj : j = i
      · subst j
        simp
      · simpa [hj] using h j
    · rintro ⟨h, hi⟩ j
      by_cases hj : j = i
      · subst j
        simpa using hi
      · simpa [hj] using h j
  rw [he, Measure.prod_prod, Measure.pi_pi, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i),
    ← Finset.prod_erase_mul Finset.univ (fun j => μ j (s j)) (Finset.mem_univ i),
    update_self, measure_univ, mul_one]
  congr 1
  exact Finset.prod_congr rfl fun j hj => by rw [update_of_ne (Finset.ne_of_mem_erase hj)]

theorem Chart.refresh_law [MeasurableSpace C] (q : Chart ι C X) (i : ι) :
    q.refresh i q.law = q.law := by
  ext S hS
  rw [q.refresh_apply i q.law hS, Chart.law, Product.law,
    Measure.lintegral_compProd (q.measurable_refresh_slice i hS), Measure.compProd_apply hS]
  apply lintegral_congr
  intro c
  simp only [joint_apply]
  let σ := fun j => q.slot j c
  let _ : ∀ j, IsProbabilityMeasure (σ j) := fun j =>
    inferInstanceAs (IsProbabilityMeasure (q.slot j c))
  have hp := update_preserving σ i
  have hs : MeasurableSet (Prod.mk c ⁻¹' S) := measurable_prodMk_left hS
  change (∫⁻ z, σ i {x | redraw i (c,z) x ∈ S} ∂Measure.pi σ) =
    Measure.pi σ (Prod.mk c ⁻¹' S)
  conv_rhs =>
    rw [← hp.map_eq, Measure.map_apply hp.measurable hs, Measure.prod_apply (hs.preimage hp.measurable)]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Product
