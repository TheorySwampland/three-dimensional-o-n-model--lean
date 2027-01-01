module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Word.Restore

/-! Extending a support-indexed family of multilinear readings to the common graph algebra. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Word


open Finset MvPolynomial
open scoped Classical

variable {I : Type} {G : I → Type} [∀ i, Zero (G i)]
    {E : Type} [AddCommMonoid E] [Module ℂ E]

def value (f : ∀ s : Finset I, (∀ i : s, G i.val) → E) :
    MvPolynomial (Σ i, G i) ℂ →ₗ[ℂ] E :=
  evaluate (fun w => f (domain w) (fun i => lookup w i.val))

theorem value_prod (f : ∀ s : Finset I, (∀ i : s, G i.val) → E)
    (s : Finset I) (v : ∀ i, G i) :
    value f (∏ i ∈ s, X (Sigma.mk i (v i))) = f s (fun i => v i.val) := by
  rw [value,evaluate_prod]
  rw [domain_map]
  exact congrArg (f s) (funext fun i => lookup_map s v i.property)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Word
end
