module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Frame.Table
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Frame.Discrete

/-! Positive marginal labels and the incidence geometry of the support table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Frame

open Set MeasureTheory ProbabilityTheory Filter
open Recovery.Plane.Arm.Product (Chart combine joint)
open scoped Classical

variable {C X : Type*} [MeasurableSpace C] [MeasurableSpace X] [StandardBorelSpace X]
    (q : Chart (Fin 4) C X)

/-- A numbering whose four entries all occur with positive marginal mass. -/
def Present (c : C) (v : Quad) : Prop :=
  ∀ i, 0 < q.slot i c {x | label q i c x = v i}

theorem present_of_table (c : C) (v : Quad) (h : table q c v = true) :
    Present q c v := by
  intro i
  let P := fun j => q.slot j c
  have hpos := (table_iff q c v).mp h
  have hm : MeasurableSet {x | label q i c x = v i} :=
    measurableSet_eq_fun (measurable_slot q c i) measurable_const
  have he := (measurePreserving_eval P i).measure_preimage hm.nullMeasurableSet
  rw [← he]
  exact hpos.trans_le (measure_mono fun y hy => congrFun hy.2 i)

theorem present_ae (c : C) :
    ∀ᵐ x ∂Measure.pi (fun i => q.slot i c), Present q c (numbers q c x) := by
  apply ae_all_iff.mpr
  intro i
  have hp : ∀ᵐ x ∂q.slot i c, ∀ n : ℕ, label q i c x = n →
      0 < q.slot i c {y | label q i c y = n} := by
    refine ae_all_iff.mpr fun n => ?_
    by_cases h : q.slot i c {y | label q i c y = n} = 0
    · exact (measure_eq_zero_iff_ae_notMem.mp h).mono fun _ hx h' => (hx h').elim
    · exact .of_forall fun _ _ => pos_iff_ne_zero.mpr h
  exact (measurePreserving_eval (fun j => q.slot j c) i).quasiMeasurePreserving.ae
    (hp.mono fun _ h => h _ rfl)

/-- Pointwise incidence conditions, after discarding a null set of common records. -/
structure Regular (c : C) : Prop where
  complete : UniqueCompletion (discrete (P := fun i => q.slot i c)
    (ℓ := fun i => label q i c) (table q c))
  rectangle : Rectangular (discrete (P := fun i => q.slot i c)
    (ℓ := fun i => label q i c) (table q c))

theorem regular_ae (h : Sections q) : ∀ᵐ c ∂q.base, Regular q c := by
  have hp : ∀ᵐ c ∂q.base, ∀ i, PositiveFibers (fun k => q.slot k c) (Prod.mk c ⁻¹' q.event) i :=
    ae_all_iff.mpr fun i => h.positive i
  have hs : ∀ᵐ c ∂q.base, ∀ I : Set (Fin 4), I.Nonempty → I ≠ univ →
      SliceAgreement (fun k => q.slot k c) (Prod.mk c ⁻¹' q.event) I := by
    refine ae_all_iff.mpr fun I => ?_
    by_cases hi : I.Nonempty ∧ I ≠ univ
    · exact (h.slices I hi.1 (nonempty_compl.mpr hi.2)).mono fun _ he _ _ => he
    · exact .of_forall fun _ h₁ h₂ => (hi ⟨h₁,h₂⟩).elim
  filter_upwards [hp,hs,singleton_atoms q h,table_match q h] with c hpos hslice hatom ht
  have hm : MeasurableSet (Prod.mk c ⁻¹' q.event) :=
    q.measurable.preimage (measurable_const.prodMk measurable_id)
  exact ⟨discrete_completion (measurable_slot q c) hm ht hpos hatom,
    discrete_rectangular (measurable_slot q c) hm ht hslice⟩

end Frame

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
