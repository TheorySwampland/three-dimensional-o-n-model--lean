module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Frame.Parts
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Frame.Pair

/-! Inheritance of the four-hole incidence table after splitting one coordinate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Frame

open Set MeasureTheory ProbabilityTheory Filter
open Recovery.Plane.Arm.Product (Chart Refinement joint)
open scoped Classical

variable {C X A Y : Type*} [MeasurableSpace C] [MeasurableSpace X]
    [MeasurableSpace A] [MeasurableSpace Y] [StandardBorelSpace X]
    {q : Chart (Fin 4) C X} {p : Chart (Fin 5) A Y}

variable (r : Refinement q p parts)

omit [StandardBorelSpace X] in
private theorem refined_ae {P : C × (Fin 4 → X) → Prop}
    (h : ∀ᵐ z ∂q.law, P z) :
    ∀ᵐ a ∂p.base, ∀ᵐ x ∂Measure.pi (fun i => p.slot i a), P (r.map (a,x)) := by
  have hr : QuasiMeasurePreserving r.map p.law q.law := ⟨r.measurable_map.aemeasurable,r.ac⟩
  exact Measure.ae_ae_of_ae_compProd (κ := joint p.slot) (μ := p.base) (hr.ae h)

theorem refined_regular (h : Sections q) : ∀ᵐ a ∂p.base, Regular q (r.base a) := by
  have he : MeasurePreserving Prod.fst q.law q.base :=
    ⟨measurable_fst,Measure.fst_compProd _ (joint q.slot)⟩
  have h' := refined_ae r (he.quasiMeasurePreserving.ae (regular_ae q h))
  filter_upwards [h'] with a ha
  exact ha.exists.choose_spec

theorem refined_table (h : Sections q) :
    ∀ᵐ a ∂p.base, ∀ᵐ x ∂Measure.pi (fun i => p.slot i a),
      (a,x) ∈ p.event ↔ table q (r.base a) (numbers q (r.base a) (r.map (a,x)).2) = true := by
  have hm : Measurable (fun z : C × (Fin 4 → X) => table q z.1 (numbers q z.1 z.2)) :=
    (measurable_from_prod_countable_left
      (f := fun w : Table × Quad => w.1 w.2) (fun i => measurable_pi_apply i)).comp
        (((measurable_table q).comp measurable_fst).prodMk (measurable_numbers q))
  have he := refined_ae r ((q.law_ae (q.measurable.iff
    ((measurableSet_singleton true).preimage hm))).mpr (table_match q h))
  have hu := Measure.ae_ae_of_ae_compProd (κ := joint p.slot) (μ := p.base) r.event
  filter_upwards [he,hu] with a ha hv
  filter_upwards [ha,hv] with x hx hy
  exact hy.trans hx

private theorem measurable_positive :
    MeasurableSet {z : C × (Fin 4 → X) | 0 <
      q.slot 0 z.1 {x | label q 0 z.1 x = numbers q z.1 z.2 0}} := by
  let S := {p : (C × (Fin 4 → X)) × X |
    label q 0 p.1.1 p.2 = numbers q p.1.1 p.1.2 0}
  have hs : MeasurableSet S :=
    measurableSet_eq_fun ((measurable_label q 0).comp
      (measurable_fst.fst.prodMk measurable_snd))
      ((measurable_pi_apply 0).comp ((measurable_numbers q).comp measurable_fst))
  exact measurableSet_lt measurable_const
    (Kernel.measurable_kernel_prodMk_left (κ := (q.slot 0).comap Prod.fst measurable_fst) hs)

/-- On the finer chart the old interior label almost surely has positive
mass in the original marginal. No domination in the reverse direction
is needed for this split slot. -/
theorem middle_visible :
    ∀ᵐ a ∂p.base, ∀ᵐ x ∂p.slot 0 a, ∀ᵐ y ∂p.slot 1 a,
      0 < q.slot 0 (r.base a) {v | label q 0 (r.base a) v = middle r a x y} := by
  have hp := refined_ae r ((q.law_ae (measurable_positive (q := q))).mpr
    (.of_forall fun c => (present_ae q c).mono fun _ h => h 0))
  filter_upwards [hp] with a ha
  apply pair_ae (fun i => p.slot i a)
  · have hm : Measurable (fun p : Y × Y => middle r a p.1 p.2) :=
      (measurable_middle r).comp (measurable_const.prodMk measurable_id)
    exact measurableSet_lt measurable_const
      ((measurable_of_countable (fun n : ℕ =>
        q.slot 0 (r.base a) {v | label q 0 (r.base a) v = n})).comp hm)
  · filter_upwards [ha] with x hx
    change 0 < q.slot 0 (r.base a)
      {v | label q 0 (r.base a) v = numbers q (r.base a) (r.map (a,x)).2 0} at hx
    rw [refined_numbers] at hx
    exact hx

end Frame

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
