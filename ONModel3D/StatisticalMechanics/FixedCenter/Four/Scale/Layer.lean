module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Prod

/-! Split a product table with a Boolean index into two independent
layers. The first integrated pair contains the fixed layer. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Scale

open MeasureTheory
open scoped ENNReal

variable {I J X Y : Type}

def joinRight (a b : I → X) (i : I × Bool) : X := if i.2 then b i.1 else a i.1
def joinLeft (a b : J → Y) (i : Bool × J) : Y := if i.1 then b i.2 else a i.2

variable [Fintype I] [Fintype J] [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [SigmaFinite μ] [SigmaFinite ν]

theorem preserve_right :
    MeasurePreserving (Function.uncurry (joinRight (I := I)))
      ((Measure.pi fun _ => μ).prod (Measure.pi fun _ => μ))
      (Measure.pi fun _ => μ) := by
  let e := (Equiv.prodComm I Bool).trans (Equiv.boolProdEquivSum I)
  have ha := (measurePreserving_piCongrLeft (fun _ : I ⊕ I => μ) e).symm
  have hb := (measurePreserving_sumPiEquivProdPi (fun _ : I ⊕ I => μ)).symm
  convert ha.comp hb using 1
  funext p i
  rcases i with ⟨i,_ | _⟩ <;> rfl

theorem preserve_left :
    MeasurePreserving (Function.uncurry (joinLeft (J := J)))
      ((Measure.pi fun _ => ν).prod (Measure.pi fun _ => ν))
      (Measure.pi fun _ => ν) := by
  have ha := (measurePreserving_piCongrLeft (fun _ : J ⊕ J => ν)
    (Equiv.boolProdEquivSum J)).symm
  have hb := (measurePreserving_sumPiEquivProdPi (fun _ : J ⊕ J => ν)).symm
  convert ha.comp hb using 1
  funext p i
  rcases i with ⟨_ | _,i⟩ <;> rfl

private theorem rearrange {P Q : Type} [MeasurableSpace P] [MeasurableSpace Q]
    (α : Measure P) (β : Measure Q) [SigmaFinite α] [SigmaFinite β]
    {F : (P × P) × (Q × Q) → ℝ≥0∞} (hf : Measurable F) :
    ∫⁻ z, F z ∂(α.prod α).prod (β.prod β) =
      ∫⁻ a, ∫⁻ b, ∫⁻ x, ∫⁻ y, F ((a,x),(b,y)) ∂β ∂α ∂β ∂α := by
  rw [lintegral_prod _ hf.aemeasurable,
    lintegral_prod _ hf.lintegral_prod_right'.aemeasurable]
  refine lintegral_congr fun a => ?_
  have he (x : P) : (∫⁻ z, F ((a,x),z) ∂β.prod β) =
      ∫⁻ b, ∫⁻ y, F ((a,x),(b,y)) ∂β ∂β :=
    lintegral_prod _ (hf.comp measurable_prodMk_left).aemeasurable
  simp only [he]
  apply lintegral_lintegral_swap
  have hm : Measurable fun z : (P × Q) × Q => F ((a,z.1.1),(z.1.2,z.2)) := by fun_prop
  exact hm.lintegral_prod_right'.aemeasurable

theorem split_integral {F : (I × Bool → X) × (Bool × J → Y) → ℝ≥0∞} (hf : Measurable F) :
    (∫⁻ z, F z ∂(Measure.pi fun _ => μ).prod (Measure.pi fun _ => ν)) =
      ∫⁻ a, ∫⁻ b, ∫⁻ x, ∫⁻ y, F (joinRight a x, joinLeft b y)
        ∂Measure.pi (fun _ => ν) ∂Measure.pi (fun _ => μ)
        ∂Measure.pi (fun _ => ν) ∂Measure.pi (fun _ => μ) := by
  have hp := (preserve_right (I := I) μ).prod (preserve_left (J := J) ν)
  rw [← hp.lintegral_comp hf]
  exact rearrange _ _ (hf.comp hp.measurable)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Scale
end
