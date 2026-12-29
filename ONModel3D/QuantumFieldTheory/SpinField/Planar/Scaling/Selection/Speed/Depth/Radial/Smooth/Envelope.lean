module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Smooth.Envelope.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Smooth.Kernel

/-! A tail majorant of the original speed with uniform lag on every fixed mesh. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Smooth

open Filter

/-- Every square-integrable speed envelope has a dominating envelope
whose values are eventually comparable on each fixed block with constant two. -/
theorem envelope {H : ℝ → ℝ} (hH : Envelope H 1) :
    ∃ G : ℝ → ℝ, (∀ᶠ t in atTop, H t ≤ G t) ∧
      (∀ ℓ > (0 : ℝ), Envelope G ℓ) ∧ ∀ s₀ : ℝ, ∀ ℓ > (0 : ℝ), Uniform atTop (G ∘ time s₀ ℓ) 2 := by
  have hs : Summable (fun n : ℕ => H n ^ 2) := by
    simpa [time] using hH.summable_square 0 zero_lt_one
  obtain ⟨f, hf, hf', hpoly, hloc⟩ := kernel (fun _ => sq_nonneg _) hs
  exact envelope_of_sequence hH f hf hf' hpoly hloc

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Smooth
end
