module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint.Split

/-! # The local conformal law of the joint family

The stress tensor is tested against the gradient of a smooth cutoff. The
cutoff is constant near every insertion, with an arbitrary constant at
each of them. The charge is then the sum of the primary variations with
these constants as weights. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint

open Critical.Interaction hiding radius
open Critical QFTInfra.CFT QFTInfra.Foundation QFTInfra.Field.CorrelationFunction
open Filter MeasureTheory
open scoped Topology ContDiff

/-- Primary variation of one insertion, exactly as in the conformal Ward identity. -/
def response (G : Mixed) (Δ : ℝ) (g : Generator 2) {n : ℕ} (l : Fin n → Label)
    (x : Config 2 n) (i : Fin n) : ℝ :=
  fderiv ℝ (fun p => G n l (Function.update x i p)) (x i) (g.velocity (x i)) +
    CurrentStressKernel.dimension (fun _ => Δ) (l i) * g.dilation (x i) * G n l x +
    G n (Function.update l i (CurrentStressKernel.rotate (g.rotation (x i)) (l i))) x

/-- The stress tensor contracted with a velocity and with the gradient of a cutoff. -/
def charge (G : Mixed) (g : Generator 2) {n : ℕ} (l : Fin n → Label)
    (x : Config 2 n) (f : Point 2 → ℝ) : ℝ :=
  ∫ y, ∑ a, ∑ b, fderiv ℝ f y (axis a) * g.velocity y b *
    G (n+1) (Fin.cons (CurrentStressKernel.tensor a b) l) (Fin.cons y x)

/-- The smeared conformal Ward identity of one word at all separated positions. -/
def LocalLaw (G : Mixed) (Δ : ℝ) {n : ℕ} (l : Fin n → Label) : Prop :=
  ∀ (x : Config 2 n), Function.Injective x → ∀ (g : Generator 2) (f : Point 2 → ℝ)
    (c : Fin n → ℝ), ContDiff ℝ ∞ f → HasCompactSupport f →
    (∀ i, f =ᶠ[𝓝 (x i)] fun _ => c i) →
      charge G g l x f = ∑ i, c i * response G Δ g l x i

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint
end
