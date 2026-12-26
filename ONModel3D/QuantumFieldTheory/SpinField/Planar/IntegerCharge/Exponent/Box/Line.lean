module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Box.Setup

/-! The row before summing the two ordinary samples. Both samples
are chosen before the two remote endpoints or their relative width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Box

open NonGaussian Scaling.Collision Split Triple
open Fusion (Slope)

def Line (ρ : Slope) (ν : State) (K D F ε : ℝ) (i : ℕ) (P Q Y : Finset Site) :
    Prop :=
  ∀ u ∈ P, ∀ v ∈ Q, ∀ {j : ℕ} {x t : Site} {L : ℝ}, Frame ρ ν K i j x t L →
    ∑ y ∈ Y, U ν x t y y ≤
      rate ν i * (F * vol i * U ν x t u v + D * (∑ y ∈ Y, U ν x t u y) +
        ε * vol i * L)

def Summed (ν : State) (i k j : ℕ) (s : Site) (Y : Finset Site) (C ε : ℝ) :=
  vol i * (∑ y ∈ Y, window ν k (y-s) (y-s)) ≤ rate ν i *
    (C * sample ν i k s + ((region k).card : ℝ) ^ 2 * (ε * (vol i)^2 * cost ν i k j))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Box
end
