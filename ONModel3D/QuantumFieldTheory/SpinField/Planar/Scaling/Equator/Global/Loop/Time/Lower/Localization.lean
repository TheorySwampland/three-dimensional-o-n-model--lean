module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Split.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Split.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Decay

/-! The finite plane supplies both the vacuum normalization and global irreducibility. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

open Filter Set Real MeasureTheory StatisticalMechanics
open UniqueCFT.Geometry.Wedge UniqueCFT.Modular.Inclusion UniqueCFT.Entropy
open UniqueCFT.Entropy.Pulse UniqueCFT.Entropy.Sweep
open Light (Index Patch)
open Light.Ultra Light.Recover
open NonGaussian (betaChi)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {G : Ground H} {Ω : H} {M : Set ℂ → VonNeumannAlgebra H}
  {t : ℕ → ℝ} {U : Ultrafilter ℕ} {V : Ultrafilter Index}
  {ν : ProbabilityMeasure (SpinConfiguration 2)}

/-- One vacuum realization for a given placement works for all windows
and all lattice patches containing a positive margin. -/
def Localization (Ω : H) (M : Set ℂ → VonNeumannAlgebra H) (t : ℕ → ℝ)
    (V : Ultrafilter Index) : Prop :=
  ∀ (ω : ℕ → Circle × ℂ), (∀ i, (ω i).2 ∈ cell) →
    ∃ W : H →ₗᵢ[ℂ] Space V Light.Wave.Layer, W Ω = vector V Light.Wave.state ∧
    ∀ {A : Set ℂ}, IsOpen A → Window A → ∀ P : Patch,
      (∃ δ : ℝ, 0 < δ ∧ ∀ᶠ p : Index in V, ∀ a ∈ Contact.test t ω A p.1 p.2.1, ∀ b,
        ‖position (ω p.1) b - position (ω p.1) a‖ ≤ exp (t p.1)*δ → b ∈ P p.1 p.2.1) →
      Localized V W P (M A)

private theorem standard_cell : ∀ i : ℕ, ((fun _ : ℕ => (1,0) : ℕ → Circle × ℂ) i).2 ∈ cell := by
  simp [mem_cell]

theorem Localization.unit (h : Localization Ω M t V) : ‖Ω‖ = 1 := by
  obtain ⟨W,hw,_⟩ := h (fun _ => (1,0)) standard_cell
  rw [← W.norm_map Ω,hw,Light.Wave.norm_state]

theorem Localization.irreducible (h : Localization G.vacuum (planeNet G.net) t V)
    (hν : IsFreeBoundaryState betaChi ν) (hV : (V : Filter Index) ≤ Light.mesh U)
    (ht : Tendsto t U atTop) (ho : Notch.Outer (planeNet G.net)) :
    ∀ a ∈ (planeNet G.net univ).commutant, ∃ c : ℂ, a = c • (1 : H →L[ℂ] H) := by
  have hc := Notch.plane_cyclic G univ isOpen_univ univ_nonempty
  exact Splitting.irreducible_of_window (ω := fun _ => (1,0)) h.unit hc ho hV h standard_cell
    (fun _ hε => Decay.window_covariance hν ht standard_cell hV hε)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
