module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Prod

/-! Lifting a one-site decomposition to a finite product of spins.
The three factors are the squared amplitude and the two independent
directions in embedding/association/rank.md, lines 96–100. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial

open MeasureTheory

variable {X U A B D : Type}
  [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [TopologicalSpace U] [CompactSpace U] [SecondCountableTopology U] [MeasurableSpace U] [BorelSpace U]
  [TopologicalSpace A] [CompactSpace A] [SecondCountableTopology A] [MeasurableSpace A] [BorelSpace A]
  [TopologicalSpace B] [CompactSpace B] [SecondCountableTopology B] [MeasurableSpace B] [BorelSpace B]
  [TopologicalSpace D] [SecondCountableTopology D] [MeasurableSpace D] [BorelSpace D]
  {μ : Measure X} {ρ : Measure U} {α : Measure A} {β : Measure B}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ρ] [IsProbabilityMeasure α] [IsProbabilityMeasure β]

theorem integral_product_split (V : Type) [Fintype V]
    {f : X → D} {g : U × A × B → D} {F : (V → D) → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hF : Continuous F)
    (hs : μ.map f = (ρ.prod (α.prod β)).map g) :
    (∫ x, F (fun i => f (x i)) ∂Measure.pi fun _ : V => μ) =
      ∫ u, ∫ a, ∫ b, F (fun i => g (u i, a i, b i)) ∂Measure.pi fun _ : V => β
        ∂Measure.pi fun _ : V => α ∂Measure.pi fun _ : V => ρ := by
  have hx := measurePreserving_pi (fun _ : V => μ) (fun _ => μ.map f)
    (f := fun _ => f) (fun _ => ⟨hf.measurable, rfl⟩)
  have hy := measurePreserving_pi (fun _ : V => ρ.prod (α.prod β)) (fun _ => μ.map f)
    (f := fun _ => g) (fun _ => ⟨hg.measurable, hs.symm⟩)
  have hp := (measurePreserving_arrowProdEquivProdArrow A B V
    (fun _ => α) (fun _ => β)).symm _
  have hq := (measurePreserving_arrowProdEquivProdArrow U (A × B) V
    (fun _ => ρ) (fun _ => α.prod β)).symm _
  have hr := hy.comp (hq.comp ((MeasurePreserving.id (Measure.pi fun _ : V => ρ)).prod hp))
  let G (p : (V → U) × (V → A) × (V → B)) :=
    F (fun i => g (p.1 i, p.2.1 i, p.2.2 i))
  have hG : Continuous G := hF.comp (continuous_pi fun i => hg.comp
    (((continuous_apply i).comp continuous_fst).prodMk
      (((continuous_apply i).comp continuous_snd.fst).prodMk
        ((continuous_apply i).comp continuous_snd.snd))))
  calc
    _ = ∫ d, F d ∂Measure.pi fun _ : V => μ.map f := by
      rw [← hx.map_eq, integral_map hx.measurable.aemeasurable hF.aestronglyMeasurable]
    _ = ∫ p, G p ∂(Measure.pi fun _ : V => ρ).prod
        ((Measure.pi fun _ : V => α).prod (Measure.pi fun _ : V => β)) := by
      rw [← hr.map_eq, integral_map hr.measurable.aemeasurable hF.aestronglyMeasurable]
      rfl
    _ = _ := by
      rw [integral_prod G (hG.integrable_of_hasCompactSupport (.of_compactSpace _))]
      refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
      exact integral_prod (fun p => G (u, p))
        ((hG.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
          (.of_compactSpace _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial
end
