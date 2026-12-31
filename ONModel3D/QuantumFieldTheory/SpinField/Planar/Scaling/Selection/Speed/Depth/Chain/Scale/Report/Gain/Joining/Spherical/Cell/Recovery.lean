module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Cell.Calibration
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Tangent.Block.Shift

/-! A single positive coefficient and a strict improvement over the magnetic power suffice for both components of the real reader. -/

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

open Filter
open Planar.Recovery.Layer.Match
open Planar.Recovery.Layer.Match.Sphere.Row (pair)
open Stress.Shear.Net.Window (Atom radial)
open Stress.Multiple.Expansion.Window (Block)
open scoped Topology
open Reference StatisticalMechanics
open Recovery.Letter
open Recovery.Letter.Restart.Symmetry (Group3 bits)
open Letter.Packet.Field (Inside Near)

variable {G : Reference.Source} {X Y : Sphere.Row}
    {A : Type} [Fintype A]

universe u

def error (ψ : RealTest) (W : Reader (A × Tag.Bits)) (c : ℝ) (j : Fin 2)
    (ω : Field 2) : ℝ :=
  (W.law ω).mean (Tag.mark j) - c * ω (componentTest (N := 2) j ψ)

def Residue (μ : FieldLaw 2) (ψ : RealTest) (W : Reader (A × Tag.Bits)) (p : ℝ) : Prop :=
  ∃ c > (0:ℝ), ∃ C ≥ (0:ℝ), ∀ j : Fin 2,
    let X := error ψ W c j
    Measurable X ∧ MemLp X 2 μ.toMeasure ∧
      ∀ i : Site, |∫ ω, X ω * X (Meet.Restart.shift i ω) ∂μ.toMeasure| ≤
        C / (1+‖i‖)^(2*p)

def Recovery (Q : FieldLaw 2) (Δ : ℝ) (ψ : RealTest) (e : Tag.Gain) (ξ ζ a : ℝ) : Prop :=
  ∀ {A : Type} [Fintype A] (ρ : Group3 →* Equiv.Perm A)
    (U : Reader (A × Tag.Bits)), Marker e ψ ξ U →
    ∀ {I : Type u} (l : Filter I) [l.NeBot] [l.IsCountablyGenerated]
      (P : I → FieldLaw 2) (δ : I → ℝ), Arc l Q Δ ψ P δ →
      ∀ᶠ i in l, δ i < Δ+ζ ∧ ∀ (W : Reader (A × Tag.Bits)) (r : ℝ),
        Inside W r → r < 1/2 → Letter.Packet.Field.Symmetry.Almost (bits ρ) (P i) W →
        Near (P i) U a W → Residue (P i) ψ W (Δ+ζ)

def Synchronized (Q : FieldLaw 2) (Δ : ℝ) (ψ : RealTest) (e : Tag.Gain) : Prop :=
  ∃ ξ₀ > (0:ℝ), ∀ ξ ∈ Set.Ioc (0:ℝ) ξ₀, ∃ ζ > (0:ℝ), Δ+ζ ≤ 1 ∧
    ∃ a > (0:ℝ), ∃ M ≥ (0:ℝ), Calibrated.{u} Q Δ ψ e ξ ζ a M ∧
      Recovery.{u} Q Δ ψ e ξ ζ a

end Cell

end Spherical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining
end
