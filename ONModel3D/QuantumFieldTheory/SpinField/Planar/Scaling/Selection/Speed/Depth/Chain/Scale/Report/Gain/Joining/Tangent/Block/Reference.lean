module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Translation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Restart.Mask

/-! Scaled projection onto the initial reader of the masked stencil. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Response

namespace Block

open Critical MeasureTheory Filter Reference
open Recovery.Letter Recovery.Layer.Match
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open scoped Classical

variable {I J : Type} [Fintype I] [Fintype J]

variable {A : Type} [Fintype A]

def signal (ψ : RealTest) (f : I → RealTest) (g : J → RealTest) (m : ℕ)
    (z : ℝ) (P : Reader (A × Tag.Bits)) (ω : Field 2)
    (d : Normalize.Slot (Option I × Fin 2) J) :=
  ∑ i ∈ box m, Restart.Mask.coefficient m (Tag.menu ψ f) g d i *
    (z * (P.law (Meet.Restart.shift i ω)).mean (Tag.mark (Stair.color J Prod.snd d)))

def Ready (μ : FieldLaw 2) (ψ : RealTest) (f : I → RealTest)
    (g : J → RealTest) (m : ℕ) (z t D : ℝ)
    (U : Reader (A × Tag.Bits)) (b₀ b₁ : ℝ) : Prop :=
  ∃ b ∈ Set.Icc b₀ b₁,
  ∃ Z : Field 2 → Normalize.Slot (Option I × Fin 2) J → ℝ,
    Measurable Z ∧ Integrable (fun ω => Normalize.power (Z ω)) μ.toMeasure ∧
    (∫ ω, Normalize.power (Z ω) ∂μ.toMeasure) ≤ D ∧
    Integrable (fun ω => (Normalize.energy (Z ω)-1)^2) μ.toMeasure ∧
    (∫ ω, (Normalize.energy (Z ω)-1)^2 ∂μ.toMeasure) ≤ (t^2)^2 ∧
    Integrable (fun ω => ‖b⁻¹ • signal ψ f g m z U ω - Z ω‖^2) μ.toMeasure ∧
    (∫ ω, ‖b⁻¹ • signal ψ f g m z U ω - Z ω‖^2 ∂μ.toMeasure) ≤ (t^2)^2/4

end Block

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Response
end
