module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Biarc.Reflect
public import UniqueCFT.Entropy.Contact.Motion

/-! Transport all three regions of a conditional charge by the
same orthogonal change of the sphere. Only boundedness of the
source regions and avoidance of the target pole are needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Stack.Rigid

open Set Metric Real Biarc
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Geometry.Wedge (Motion conjugate)
open UniqueCFT.Entropy.Pulse (planeNet)
open scoped ComplexConjugate RealInnerProductSpace

open UniqueCFT.Entropy.PulseWord.Algebra (chargeAt)

def act (Q : Space ≃ₗᵢ[ℝ] Space) (P : Set ℂ) :=
  {z : ℂ | ∃ w ∈ P, stereo z = Q (stereo w)}

def Safe (Q : Space ≃ₗᵢ[ℝ] Space) (P : Set ℂ) : Prop :=
  ∃ ε > (0:ℝ), ∀ z ∈ P, -1 + ε ≤ Q (stereo z) 0

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def Law (G : Ground H) (ξ : ℝ → H) : Prop :=
  ∀ (T : ℝ) (Q : Space ≃ₗᵢ[ℝ] Space) (P X Y : Set ℂ), IsOpen P → IsOpen X → IsOpen Y →
    Bornology.IsBounded P → Bornology.IsBounded X → Bornology.IsBounded Y →
    Safe Q (P ∪ X ∪ Y) →
    let M := planeNet G.net
    chargeAt (ξ T) (M P) (M X) (M Y) =
      chargeAt (ξ T) (M (act Q P)) (M (act Q X)) (M (act Q Y))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Stack.Rigid
end
