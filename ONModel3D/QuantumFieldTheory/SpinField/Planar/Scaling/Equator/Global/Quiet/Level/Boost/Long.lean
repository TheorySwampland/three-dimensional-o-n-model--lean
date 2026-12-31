module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Boost.Face
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Corner.Thin.Advance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Source.Field

/-! The long aperture price required in each of the two tilted
planes. All geometry is in the common flat chart with equatorial
radius two. A reflection supplies the reverse direction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost

open Set Real Metric
open UniqueCFT.Geometry.Wedge
open UniqueCFT.Geometry.Pulse (plane shadow develop above below)

variable {a c h r u t s w : ℝ} {x y z : ℂ}

open Filter
open UniqueCFT.Entropy.PulseWord.Algebra (chargeAt)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)
open scoped ENNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def fee (X : H) (M : Set ℂ → VonNeumannAlgebra H) (c a s w : ℝ) : ℝ≥0∞ :=
  chargeAt X (M (box c (a+s) (-s) 0)) (M (box c (a+s) 0 s)).commutant
    (M (box c (a+s/3) 0 w))

def Long (X : H) (M : Set ℂ → VonNeumannAlgebra H) (l δ C : ℝ) : Prop :=
  ∀ c ∈ Icc (3/2:ℝ) (5/2), ∀ a ∈ Ioc (0:ℝ) l, ∀ s ∈ Ioc (0:ℝ) l,
    ∀ w ∈ Ioc (0:ℝ) (δ*s), fee X M c a s w ≤
      ENNReal.ofReal (C*(1+a/s)*(w/s)*log (exp 1/w))

def Apertures (G : Ground H) (ξ : ℝ → H) (_ : ℝ → ℝ) (Δ : ℝ) : Prop :=
  ∃ l δ C : ℝ, 0 < l ∧ 0 < δ ∧ 0 < C ∧
    ∀ τ ∈ Ioo (0:ℝ) 1, ∀ᶠ T : ℝ in atTop,
      let m := T^(1/(3-Δ))
      let b := m^(-τ)
      Long (ξ T) (planeNet G.net) l δ (C*(m*b)^36)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost
end
