module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Refinement.Outer.Basic
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.Prod

/-! Matching the two redraw kernels on rectangles identifies their
conditional laws, so domination of the refined redraw preserves old labels. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Product

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

variable {I C X I' C' X' : Type*} [MeasurableSpace C] [MeasurableSpace X]
    [MeasurableSpace C'] [MeasurableSpace X'] [Fintype I'] [MeasurableSpace.CountablyGenerated X]
    {q : Chart I C X} {q' : Chart I' C' X'} {J : I → Set I'}

namespace Records

variable (r : Records q q' J)

theorem common_of_rectangles (i : I) (κ : Kernel C X) (κ' : Kernel C' (J i → X'))
    [IsMarkovKernel κ] [IsMarkovKernel κ']
    (hrect : ∀ (s : Set C') (t : Set X), MeasurableSet s → MeasurableSet t →
      (∫⁻ c' in s, κ' c' ((r.slot i c') ⁻¹' t) ∂q'.base) =
        ∫⁻ c' in s, κ (r.base c') t ∂q'.base)
    (hac : ∀ᵐ c' ∂q'.base, κ' c' ≪ q'.rows (J i) c') :
    ∀ᵐ c' ∂q'.base, κ (r.base c') ≪ (q'.rows (J i) c').map (r.slot i c') := by
  let P := (Kernel.id ×ₖ κ').map (fun z : C' × (J i → X') => r.slot i z.1 z.2)
  let Q := κ.comap r.base r.measurable_base
  let _ : IsMarkovKernel P := Kernel.IsMarkovKernel.map _ (r.measurable_slot i)
  have hP (c' : C') : P c' = (κ' c').map (r.slot i c') := by
    have hm : Measurable (Prod.mk c' : (J i → X') → C' × (J i → X')) :=
      measurable_const.prodMk measurable_id
    dsimp only [P]
    rw [Kernel.map_apply _ (r.measurable_slot i), Kernel.prod_apply, Kernel.id_apply,
      Measure.dirac_prod, Measure.map_map (r.measurable_slot i) hm]
    rfl
  have he : q'.base ⊗ₘ P = q'.base ⊗ₘ Q := by
    apply Measure.ext_prod
    intro s t hs ht
    have happly (c' : C') : P c' t = κ' c' ((r.slot i c') ⁻¹' t) := by
      rw [hP, Measure.map_apply (r.measurable_at i c') ht]
    rw [Measure.compProd_apply_prod hs ht, Measure.compProd_apply_prod hs ht]
    simpa only [happly, Q, Kernel.comap_apply] using hrect s t hs ht
  filter_upwards [Kernel.ae_eq_of_compProd_eq he, hac] with c' hc' hd
  change P c' = κ (r.base c') at hc'
  rw [← hc', hP]
  exact hd.map (r.measurable_at i c')

theorem outer_of_rectangles
    (h : ∀ i, (J i).ncard = 1 →
      ∃ (κ : Kernel C X) (κ' : Kernel C' (J i → X')),
        IsMarkovKernel κ ∧ IsMarkovKernel κ' ∧
        (∀ᵐ c ∂q.base, q.slot i c ≪ κ c) ∧
        (∀ (s : Set C') (t : Set X), MeasurableSet s → MeasurableSet t →
          (∫⁻ c' in s, κ' c' ((r.slot i c') ⁻¹' t) ∂q'.base) =
            ∫⁻ c' in s, κ (r.base c') t ∂q'.base) ∧
        (∀ᵐ c' ∂q'.base, κ' c' ≪ q'.rows (J i) c'))
    (hb : q'.base.map r.base ≪ q.base) : r.Outer := by
  refine r.outer_of_common ?_ hb
  intro i hi
  obtain ⟨κ, κ', hκ, hκ', hOld, hRect, hNew⟩ := h i hi
  let _ : IsMarkovKernel κ := hκ
  let _ : IsMarkovKernel κ' := hκ'
  exact ⟨κ, hκ, hOld, r.common_of_rectangles i κ κ' hRect hNew⟩

end Records

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Product
end
