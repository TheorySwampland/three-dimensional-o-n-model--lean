module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Definition.Four
import Mathlib.Probability.Process.FiniteDimensionalLaws

/-!
# Joint magnetic records of arbitrary cardinality

The product sigma algebra is determined by the finite lists of
magnetic tests in the definition of equality in law.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Smooth.Exterior.Ball

open Critical Stress MeasureTheory ProbabilityTheory

variable {I : Type} {μ : FieldLaw 2} {f g : I → SpinTest 2}

def values (f : I → SpinTest 2) (ω : Field 2) (i : I) := ω (f i)

theorem measurable_values (f : I → SpinTest 2) : Measurable (values f) :=
  Measurable.of_eval fun i => (continuous_eval_const (f i)).measurable

theorem same_record (h : ∀ (n : ℕ) (d : Fin n → I), SameLaw μ (f ∘ d) (g ∘ d)) :
    μ.toMeasure.map (values f) = μ.toMeasure.map (values g) := by
  refine (map_eq_iff_forall_finset_map_restrict_eq (𝓧 := fun _ : I => ℝ)
    (X := fun i (ω : Field 2) => ω (f i)) (Y := fun i (ω : Field 2) => ω (g i))
    (measurable_values f).aemeasurable (measurable_values g).aemeasurable).mpr ?_
  intro K
  let e := Fintype.equivFin K
  let d (i : Fin (Fintype.card K)) : I := (e.symm i).val
  let R (x : Fin (Fintype.card K) → ℝ) (k : K) := x (e k)
  have hm : Measurable R := Measurable.of_eval fun k => measurable_pi_apply _
  have he := h _ d
  change μ.toMeasure.map (values (f ∘ d)) = μ.toMeasure.map (values (g ∘ d)) at he
  have hu := congrArg (fun ρ => Measure.map R ρ) he
  rw [Measure.map_map hm (measurable_values _),Measure.map_map hm (measurable_values _)] at hu
  simpa only [R,d,values,Function.comp_def,Equiv.symm_apply_apply,Finset.restrict_def] using hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Smooth.Exterior.Ball
end
