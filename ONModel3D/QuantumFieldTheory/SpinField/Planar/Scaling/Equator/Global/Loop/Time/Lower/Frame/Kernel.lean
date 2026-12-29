module

public import Mathlib.Probability.Kernel.CompProdEqIff
public import Mathlib.Probability.Kernel.Composition.Prod

/-! Conditional laws under a change of codes. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Frame

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

variable {Φ A B C X : Type*} [MeasurableSpace Φ] [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] [MeasurableSpace X] [MeasurableSpace.CountablyGenerated X]

/-- Two codes of the same common record have matching conditional slot laws. -/
theorem slot_eq (μ : Measure Φ) [IsProbabilityMeasure μ] {c' : Φ → A} {a : Φ → B} {c : Φ → C} {x : Φ → X}
    (hc' : Measurable c') (ha : Measurable a) (hc : Measurable c) (hx : Measurable x)
    (κ' : Kernel A B) [IsMarkovKernel κ'] (κ : Kernel C X) [IsMarkovKernel κ]
    (h' : (μ.map c').compProd κ' = μ.map (fun φ => (c' φ,a φ)))
    (h : (μ.map c).compProd κ = μ.map (fun φ => (c φ,x φ)))
    {f : A → C} {g : C → A} {F : A × B → X} (hf : Measurable f) (hg : Measurable g) (hF : Measurable F)
    (ef : c =ᵐ[μ] f ∘ c') (eg : c' =ᵐ[μ] g ∘ c) (eF : x =ᵐ[μ] fun φ => F (c' φ,a φ)) :
    ∀ᵐ φ ∂μ, κ (c φ) = (κ' (c' φ)).map (fun b => F (c' φ,b)) := by
  let κ₂ : Kernel C X := ((Kernel.id ×ₖ κ').map F).comap g hg
  have : IsMarkovKernel ((Kernel.id ×ₖ κ').map F) := Kernel.IsMarkovKernel.map _ hF
  have : IsMarkovKernel κ₂ := inferInstanceAs (IsMarkovKernel (((Kernel.id ×ₖ κ').map F).comap g hg))
  have : IsProbabilityMeasure (μ.map c) := (Measure.isProbabilityMeasure_map_iff hc.aemeasurable).2 inferInstance
  have : IsProbabilityMeasure (μ.map c') := (Measure.isProbabilityMeasure_map_iff hc'.aemeasurable).2 inferInstance
  have hκ (z : C) : κ₂ z = (κ' (g z)).map (fun b => F (g z,b)) := by
    change ((Kernel.id ×ₖ κ').map F) (g z) = _
    rw [Kernel.map_apply _ hF,Kernel.prod_apply,Kernel.id_apply,Measure.dirac_prod,
      Measure.map_map hF measurable_prodMk_left]
    rfl
  have he : (μ.map c).compProd κ₂ = (μ.map c).compProd κ := by
    rw [h]
    ext S hS
    let S' : Set (A × B) := (fun p => (f p.1,F p)) ⁻¹' S
    have hS' : MeasurableSet S' := ((hf.comp measurable_fst).prodMk hF) hS
    rw [Measure.compProd_apply hS,lintegral_map (Kernel.measurable_kernel_prodMk_left hS) hc,
      Measure.map_apply (hc.prodMk hx) hS]
    calc
      _ = ∫⁻ φ, κ' (c' φ) (Prod.mk (c' φ) ⁻¹' S') ∂μ := by
        refine lintegral_congr_ae ?_
        filter_upwards [ef,eg] with φ h₁ h₂
        have h₂' : g (c φ) = c' φ := h₂.symm
        have hm : Measurable (fun b => F (c' φ,b)) := hF.comp measurable_prodMk_left
        rw [hκ,h₂',Measure.map_apply hm (measurable_prodMk_left hS)]
        congr 1
        ext b
        change (c φ,F (c' φ,b)) ∈ S ↔ (f (c' φ),F (c' φ,b)) ∈ S
        rw [show c φ = f (c' φ) from h₁]
      _ = ((μ.map c').compProd κ') S' := by
        rw [Measure.compProd_apply hS',lintegral_map (Kernel.measurable_kernel_prodMk_left hS') hc']
      _ = μ ((fun φ => (c' φ,a φ)) ⁻¹' S') := by rw [h',Measure.map_apply (hc'.prodMk ha) hS']
      _ = _ := by
        refine measure_congr ?_
        filter_upwards [ef,eF] with φ h₁ h₂
        change (f (c' φ),F (c' φ,a φ)) ∈ S ↔ (c φ,x φ) ∈ S
        rw [h₂,show c φ = f (c' φ) from h₁]
  have hae := ae_of_ae_map hc.aemeasurable (Kernel.ae_eq_of_compProd_eq he)
  filter_upwards [hae,eg] with φ h₁ h₂
  rw [← h₁,hκ,show g (c φ) = c' φ from h₂.symm]

end Frame

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
