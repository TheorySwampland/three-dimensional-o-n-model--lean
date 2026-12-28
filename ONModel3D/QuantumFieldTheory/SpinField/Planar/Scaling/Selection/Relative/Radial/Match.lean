module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Posterior.Word

/-! Match the ordinary two-mark readings to a sequence of lattice
measurements. All higher-order equations remain on the same
stationary jets. Only the difference of the real readings is used. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Radial

open Reference Module Filter MvPowerSeries
open UniqueCFT.Rigidity.Arc (QuotientRing RealJet)
open _root_.UniqueCFT.Rigidity.Arc.QuotientRing (origin residue)
open scoped Topology

variable {A ι : Type} [Fintype A] [Fintype ι] [MeasurableSpace A]
    {q : Letters A} {p : Pattern A → MvPowerSeries ι ℝ} {F : ι → MvPowerSeries ι ℝ}
    {hz : ∀ i, constantCoeff (F i) = 0} {x : ℕ → ι → ι → ℝ}

def Matches (q : Letters A) (p : Pattern A → MvPowerSeries ι ℝ)
    (F : ι → MvPowerSeries ι ℝ) (hz : ∀ i, constantCoeff (F i) = 0)
    (x : ℕ → ι → ι → ℝ) : Prop :=
  ∀ M : ℕ, ∃ H : ℕ → Kernel A (QuotientRing ι F M),
    (∀ i j, Tendsto (fun s => ((H s).changeRing (residue F M hz).toRingHom).pair (frequency q)
      (origin ι ∘ variation p i) (origin ι ∘ variation p j) - x s i j) atTop (𝓝 0)) ∧
    ∀ n ≤ M, ∀ ψ : QuotientRing ι F M →ₐ[ℝ] RealJet n, ∃ τ : ℝ, τ ≠ 0 ∧
      Axis.Along τ (Axis.advance ψ) (Axis.table ψ p ∘ H)

theorem Matches.axial {B : ι → ι → ℝ} (h : Matches q p F hz x)
    (he : ∀ i j, Tendsto (fun s => x s i j) atTop (𝓝 (B i j))) : Axial q p F hz B := by
  intro M
  obtain ⟨H,h₀,ha⟩ := h M
  refine ⟨H,fun i j => ?_,ha⟩
  simpa only [sub_add_cancel,zero_add] using (h₀ i j).add (he i j)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Radial
end
