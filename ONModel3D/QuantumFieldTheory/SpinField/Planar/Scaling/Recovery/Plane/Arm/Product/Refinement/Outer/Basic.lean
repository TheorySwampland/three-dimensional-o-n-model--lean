module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Refinement

/-! A common intervening kernel transfers old positive labels to the
unsplit slots of a refined record. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Product

open MeasureTheory ProbabilityTheory

variable {I C X I' C' X' : Type*} [MeasurableSpace C] [MeasurableSpace X]
    [MeasurableSpace C'] [MeasurableSpace X'] [Fintype I] [Fintype I']
    {q : Chart I C X} {q' : Chart I' C' X'} {J : I → Set I'}

namespace Records

variable (r : Records q q' J)

theorem base_ac (h : q'.law.map r.map ≪ q.law) : q'.base.map r.base ≪ q.base := by
  have hf : q.law.map Prod.fst = q.base :=
    Measure.fst_compProd q.base (Product.joint q.slot)
  have hf' : q'.law.map Prod.fst = q'.base :=
    Measure.fst_compProd q'.base (Product.joint q'.slot)
  have he : Prod.fst ∘ r.map = r.base ∘ Prod.fst := rfl
  have hm := h.map measurable_fst
  rwa [Measure.map_map measurable_fst r.measurable_map, he,
    ← Measure.map_map r.measurable_base measurable_fst, hf', hf] at hm

omit [Fintype I] in
theorem outer_of_common
    (h : ∀ i, (J i).ncard = 1 → ∃ κ : Kernel C X, IsMarkovKernel κ ∧
      (∀ᵐ c ∂q.base, q.slot i c ≪ κ c) ∧
      (∀ᵐ c' ∂q'.base, κ (r.base c') ≪ (q'.rows (J i) c').map (r.slot i c')))
    (hb : q'.base.map r.base ≪ q.base) : r.Outer := by
  intro i hi
  obtain ⟨κ, _, hκ, hκ'⟩ := h i hi
  have hbase : QuasiMeasurePreserving r.base q'.base q.base := ⟨r.measurable_base.aemeasurable, hb⟩
  filter_upwards [hbase.ae hκ, hκ'] with c hc hc'
  exact hc.trans hc'

end Records

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Product
end
