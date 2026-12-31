module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Cell.Arc
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Tangent.Block.Profile
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Restart.Symmetry.Select

/-! The calibration uses the actual sine marker as common denominator. The frequency is chosen before the finite table or the channel depth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining

namespace Spherical

open Critical MeasureTheory QFTInfra.Foundation Stress
open Critical.Interaction (Kernel)
open Stress.Shear.Net
open Stress.Shear.Positive (vacuum)
open scoped RealInnerProductSpace

variable {Q : FieldLaw 2} {K : Kernel 2} {Δ : ℝ}

namespace Cell

universe u

open Filter Reference
open Planar.Recovery.Layer.Match
open Recovery.Letter
open Recovery.Letter.Restart.Symmetry (Group3 bits)
open Response.Block (Profile)

variable {A : Type} [Fintype A]

def Marker (e : Tag.Gain) (ψ : RealTest) (ξ : ℝ) (U : Reader (A × Tag.Bits)) : Prop :=
  ∀ (ω : Field 2) (j : Fin 2), (U.law ω).mean (Tag.mark j) =
    e.val * Real.sin (ξ * ω (componentTest (N := 2) j ψ))

def Calibrated (Q : FieldLaw 2) (Δ : ℝ) (ψ : RealTest) (e : Tag.Gain)
    (ξ ζ a M : ℝ) : Prop :=
  ∀ {A : Type} [Fintype A] (ρ : Group3 →* Equiv.Perm A)
    (U : Reader (A × Tag.Bits)), Marker e ψ ξ U →
    ∀ {I : Type u} (l : Filter I) [l.NeBot] [l.IsCountablyGenerated]
      (P : I → FieldLaw 2) (δ : I → ℝ), Arc l Q Δ ψ P δ →
      ∀ᶠ i in l, Sphere.Positive (P i) (δ i) ∧
        Profile (P i) (δ i) (Δ+ζ) (bits ρ) U a (1/2) 2 M

def Choice (Q : FieldLaw 2) (Δ : ℝ) (ψ : RealTest) (e : Tag.Gain) : Prop :=
  ∃ ξ₀ > (0:ℝ), ∀ ξ ∈ Set.Ioc (0:ℝ) ξ₀, ∃ ζ > (0:ℝ), Δ+ζ ≤ 1 ∧
    ∃ a > (0:ℝ), ∃ M ≥ (0:ℝ), Calibrated.{u} Q Δ ψ e ξ ζ a M

end Cell

end Spherical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining
end
