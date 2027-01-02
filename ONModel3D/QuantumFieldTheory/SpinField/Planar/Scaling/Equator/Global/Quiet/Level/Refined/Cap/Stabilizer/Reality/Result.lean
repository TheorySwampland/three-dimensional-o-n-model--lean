module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Stabilizer.Reality.Wave
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Echo.Sample

/-! The complex vacuum amplitude of a real compact test is real at every auxiliary pair. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer


open Critical Critical.Interaction Set Metric
open Planar.Recovery.Plane (space)
open UniqueCFT.Modular.Inclusion (Ground)
open Loop.Ratio (radius)
open scoped ComplexConjugate Pointwise

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {x : H} {Q : FieldLaw 2} {j : space Q →ₗᵢ[ℂ] H}
    {c Δ t T b₀ i o : ℝ} {p₁ : ℝ × ℝ} {p₀ : ℂ}
    {d : Scalar.Law Q c Δ} {hΔ : Δ ∈ Ioo (0:ℝ) 1} {hT : 1 ≤ T}

local notation "F₀" => Window.innerForm (Table.net G p₁) G.vacuum (radius p₁) (Refined.Dyadic.step t) p₀ b₀ i o

theorem reality (hR : Reality.Real G j) (r : Echo.Sample G j d hΔ hT x p₁ t)
    (a : Scalar.Test Q c) :
    Echo.amplitude j G.vacuum F₀ a = conj (Echo.amplitude j G.vacuum F₀ a) := by
  obtain ⟨C,hf,hx,h⟩ := hR
  have hm : Reality.Preserves C (Table.net G p₁) := by
    intro A ho
    exact h _ (ho.smul₀ r.record.sample.state.scale.ne')
  exact Reality.wave hf hm a (hx _ a)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer
end
