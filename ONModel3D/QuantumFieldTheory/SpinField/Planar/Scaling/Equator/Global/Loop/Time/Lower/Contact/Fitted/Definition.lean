module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Fit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Recover.Layer

/-! Localization on patches whose digit sets fit in the finite volume. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

open Filter Set Real UniqueCFT.Entropy.Sweep
open Light (Index Patch)
open Light.Ultra Light.Recover

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {Ω : H} {M : Set ℂ → VonNeumannAlgebra H} {t : ℕ → ℝ} {V : Ultrafilter Index}

/-- Each placement has a vacuum realization localizing windows in fitted patches that contain a positive margin. -/
def FittedLocalization (Ω : H) (M : Set ℂ → VonNeumannAlgebra H) (t : ℕ → ℝ)
    (V : Ultrafilter Index) : Prop :=
  ∀ (ω : ℕ → Circle × ℂ), (∀ i, (ω i).2 ∈ cell) →
    ∃ W : H →ₗᵢ[ℂ] Space V Light.Wave.Layer, W Ω = vector V Light.Wave.state ∧
    ∀ {A : Set ℂ}, IsOpen A → Window A → ∀ P : Patch,
      (∀ᶠ p in V, P.bits p ⊆ Patch.total p) →
      (∃ δ : ℝ, 0 < δ ∧ ∀ᶠ p : Index in V, ∀ a ∈ Contact.test t ω A p.1 p.2.1, ∀ b,
        ‖position (ω p.1) b - position (ω p.1) a‖ ≤ exp (t p.1)*δ → b ∈ P p.1 p.2.1) →
      Localized V W P (M A)

theorem FittedLocalization.unit (h : FittedLocalization Ω M t V) : ‖Ω‖ = 1 := by
  obtain ⟨W,hw,_⟩ := h (fun _ => (1,0)) (by simp [mem_cell])
  rw [← W.norm_map Ω,hw,Light.Wave.norm_state]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
