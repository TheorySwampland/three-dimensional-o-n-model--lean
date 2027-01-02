module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Profile.Depth

/-! Bound every subproduct using the observed zero-order joint distribution of the same panel. The moment order and the exponential loss are independent of the word length. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Measure

open Reference WordJet Finset
open Real (exp)
open scoped Classical

variable {A X : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]

def Priced (P : Profile.Panel A) (U : ℤ → Expansion ℕ A X) (s j k r : ℕ) (B ε : ℝ) : Prop :=
  ∀ x : X, ‖x‖ ≤ 1 → ∀ S ⊆ P.legs,
    ∑ o ∈ P.atoms, Profile.base (Profile.test U s (-(j:ℤ)) (P.joint o)) *
      testNorm k 1 (∏ i ∈ S, P.leg (Profile.test U s (-(j:ℤ))) o i x)^r ≤
        (exp (ε*j)*B^S.card)^r

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Measure
end
