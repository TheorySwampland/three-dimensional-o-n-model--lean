module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Tangent.Block.Reference

/-! The trigonometric lookup needs a fourth moment for the target
and an independently adjustable reference error. The energy allowance
still depends only on the regularization radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Response

namespace Block

open Critical MeasureTheory Filter Reference
open Recovery.Letter Recovery.Layer.Match
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open scoped Classical

variable {A I J : Type} [Fintype A] [Fintype I] [Fintype J]

def Precise (μ : FieldLaw 2) (ψ : RealTest) (f : I → RealTest)
    (g : J → RealTest) (m : ℕ) (z t D : ℝ)
    (U : Reader (A × Tag.Bits)) (b₀ b₁ V τ : ℝ) : Prop :=
  ∃ b ∈ Set.Icc b₀ b₁,
  ∃ Z : Field 2 → Normalize.Slot (Option I × Fin 2) J → ℝ,
    Measurable Z ∧ Integrable (fun ω => Normalize.power (Z ω)) μ.toMeasure ∧
    (∫ ω, Normalize.power (Z ω) ∂μ.toMeasure) ≤ D ∧
    Integrable (fun ω => ‖Z ω‖^4) μ.toMeasure ∧
    (∫ ω, ‖Z ω‖^4 ∂μ.toMeasure) ≤ V ∧
    Integrable (fun ω => (Normalize.energy (Z ω)-1)^2) μ.toMeasure ∧
    (∫ ω, (Normalize.energy (Z ω)-1)^2 ∂μ.toMeasure) ≤ (t^2)^2 ∧
    Integrable (fun ω => ‖b⁻¹ • signal ψ f g m z U ω - Z ω‖^2) μ.toMeasure ∧
    (∫ ω, ‖b⁻¹ • signal ψ f g m z U ω - Z ω‖^2 ∂μ.toMeasure) ≤ τ/4

theorem Precise.ready {μ : FieldLaw 2} {ψ : RealTest} {f : I → RealTest}
    {g : J → RealTest} {m : ℕ} {z t D : ℝ}
    {U : Reader (A × Tag.Bits)} {b₀ b₁ V τ : ℝ}
    (h : Precise μ ψ f g m z t D U b₀ b₁ V τ) (ht : τ ≤ (t^2)^2) :
    Ready μ ψ f g m z t D U b₀ b₁ := by
  obtain ⟨b,hb,Z,hZ,hp,hp',_,_,he,he',hi,hi'⟩ := h
  exact ⟨b,hb,Z,hZ,hp,hp',he,he',hi,hi'.trans (div_le_div_of_nonneg_right ht (by norm_num))⟩

end Block

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Response
end
