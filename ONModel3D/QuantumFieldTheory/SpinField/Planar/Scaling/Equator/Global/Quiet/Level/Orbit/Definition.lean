module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Hinge.Price

/-! The pointwise hemisphere price uses the ratio between width and
length. Its logarithmic factor also accounts for both ends of a full
meridian. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Orbit

open Set Real Filter
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def Priced (x : H) (M : Set ℂ → VonNeumannAlgebra H) (l₀ δ C : ℝ) : Prop :=
  ∀ l ∈ Ioc 0 l₀, ∀ w ∈ Ioc 0 (δ*l),
    Strong.Hinge.Paid x M l w 0 (C*(w/l * log (exp 1/w)))

def Uniform (G : Ground H) (ξ : ℝ → H) (_ : ℝ → ℝ) (Δ : ℝ) : Prop :=
  ∃ l₀ δ C : ℝ, 0 < l₀ ∧ 0 < δ ∧ 0 < C ∧
    ∀ τ ∈ Ioo (0:ℝ) 1, ∀ᶠ T : ℝ in atTop,
      let m := T^(1/(3-Δ))
      let b := m^(-τ)
      Priced (ξ T) (planeNet G.net) l₀ δ (C*(m*b)^36)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Orbit
end
