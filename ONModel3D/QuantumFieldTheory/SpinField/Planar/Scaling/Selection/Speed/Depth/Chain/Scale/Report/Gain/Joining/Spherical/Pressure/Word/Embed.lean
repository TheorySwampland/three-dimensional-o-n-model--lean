module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Word.Value

/-! Read the products of any injectively coded subalphabet inside a common polynomial algebra. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Word


open Finset MvPolynomial
open scoped Classical

variable {I : Type} {G : I → Type} [∀ i, Zero (G i)]
    {E : Type} [AddCommMonoid E] [Module ℂ E]

variable {τ : Type} (e : (Σ i, G i) ↪ τ)

def extract (f : ∀ s : Finset I, (∀ i : s, G i.val) → E) :
    MvPolynomial τ ℂ →ₗ[ℂ] E :=
  evaluate (Function.extend (Multiset.map e)
    (fun w => f (domain w) (fun i => lookup w i.val)) 0)

theorem extract_prod (f : ∀ s : Finset I, (∀ i : s, G i.val) → E)
    (s : Finset I) (v : ∀ i, G i) :
    extract e f (∏ i ∈ s, X (e ⟨i,v i⟩)) = f s (fun i => v i.val) := by
  rw [extract,evaluate_prod,show (fun i => e ⟨i,v i⟩) =
    e ∘ (fun i => Sigma.mk i (v i)) from rfl,← Multiset.map_map,
    (Multiset.map_injective e.injective).extend_apply]
  rw [domain_map]
  exact congrArg (f s) (funext fun i => lookup_map s v i.property)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Word
end
