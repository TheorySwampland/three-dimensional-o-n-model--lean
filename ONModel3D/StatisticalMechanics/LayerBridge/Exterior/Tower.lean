module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Tail.Joining.Outside

/-! Conditional differences for an arbitrary subrecord of the exterior
configuration, os/vector/surface.md, lines 107–120, equation (8). -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Exterior

open MeasureTheory
open QuantumFieldTheory.SpinField.Critical.Tail.Joining

variable {N : ℕ+} {β : ℝ} {Ω : Finset Site} {μ : ProbabilityMeasure (SpinConfiguration N)}

theorem condExp_update_sub (hg : IsGibbsState β μ) {m : MeasurableSpace (SpinConfiguration N)}
    (hm : m ≤ outside N Ω) (F G : C(SpinConfiguration N,ℝ)) :
    letI : MeasurableSpace (SpinConfiguration N) := MeasurableSpace.pi
    μ.toMeasure[fun σ => (∫ τ, F τ ∂(updateLaw β Ω σ).toMeasure) -
      ∫ τ, G τ ∂(updateLaw β Ω σ).toMeasure | m] =ᵐ[μ.toMeasure]
      μ.toMeasure[⇑F | m] - μ.toMeasure[⇑G | m] := by
  simp only [integral_updateLaw]
  refine (condExp_congr_ae ((resample_condExp hg Ω F).sub (resample_condExp hg Ω G))).trans ?_
  exact (condExp_sub integrable_condExp integrable_condExp m).trans
    ((condExp_condExp_of_le hm (outside_le N Ω)).sub (condExp_condExp_of_le hm (outside_le N Ω)))

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Exterior
