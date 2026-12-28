module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Definition.Template
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Internal

/-!
# A finite linear magnetic signal

The quadratic control uses the full dot correlation and the absolute
values of the weights. The signal itself retains the signs of the weights.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Signal

open NonGaussian Critical MeasureTheory

/-- One real component of the weighted spin sum. -/
def field (s : Finset Site) (w : Site → ℝ) (i : Fin 2) : Observable :=
  fun σ => ∑ x ∈ s, w x * (σ x).val i

/-- The dot-product form of the absolute weights. -/
def variance (ν : ProbabilityMeasure (SpinConfiguration 2)) (s : Finset Site) (w : Site → ℝ) : ℝ :=
  ∑ x ∈ s, ∑ y ∈ s, |w x| * |w y| * twoPoint ν (y - x)

theorem variance_eq_spinForm (ν : ProbabilityMeasure (SpinConfiguration 2))
    (s : Finset Site) (w : Site → ℝ) :
    variance ν s w = spinForm ν s (fun x => |w x|) := rfl

theorem field_eq_weightedSpin (s : Finset Site) (w : Site → ℝ) (i : Fin 2)
    (σ : SpinConfiguration 2) : field s w i σ = weightedSpin s w σ i :=
  (weightedSpin_apply s w σ i).symm

theorem continuous_field (s : Finset Site) (w : Site → ℝ) (i : Fin 2) :
    Continuous (field s w i) := by
  rw [show field s w i = _ from funext (field_eq_weightedSpin s w i)]
  exact continuous_weightedSpin_apply _ _ _ _

theorem field_dependsOn (s : Finset Site) (w : Site → ℝ) (i : Fin 2) :
    DependsOn (field s w i) (s : Set Site) := by
  intro σ τ h
  exact Finset.sum_congr rfl fun x hx => by rw [h x hx]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Signal
end
