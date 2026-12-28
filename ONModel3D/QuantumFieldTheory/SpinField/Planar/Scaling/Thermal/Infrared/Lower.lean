module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Overlap

/-! Ir4 (2) for a fixed heated realization. The scale at which the
chain starts is chosen once for the two windows. The inner dipole
then stays at a fixed physical radius at every subsequent step. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal

open Critical Critical.Interaction Filter Infrared

/-- A lower bound at every outer dyadic step, with `ζ = 1/16`.
The hypotheses on the real windows concern the magnetic spectra and
the reconstruction on lattice rows. There is no chosen energy on the
moving chain and no uniform lower bound on the window coefficients. -/
theorem HeatedLimit.dyadic_of_windows {ν : Collision.State} {S : LatticeFamily} {p : RealTest}
    {T : ℕ → ℝ} {q : ℝ} {u : ℕ → ℕ} {Q P : FieldLaw 2}
    {G : ℝ → ℝ} {H A : Dipole} {α γ η : ℝ} {E : FieldLaw 2 → ℝ}
    (h : HeatedLimit ν S p T q u Q P) (hS : IsRawField S)
    (hT : Tendsto T atTop atTop) (hq : 0 < q)
    (hB : Current.BoundedTwist) (ho : Reheat.Orbit P G η)
    (hs : ∀ Y ∈ Infrared.cluster P G, ∃ Δ : ℝ, Scales Y Δ)
    (hH : H.Admissible) (hi : H.Inside) (hA : A.Admissible) (ha : A.Distant)
    (hc : ∀ Y ∈ Infrared.cluster P G, ∀ Δ : ℝ, Scales Y Δ → Channel Y Δ (E Y))
    (he : LowerSemicontinuousOn E (Infrared.cluster P G))
    (hα : 0 < α) (hO : Overlap P G E H A α)
    (ht : ComparisonAtScale (h.lattice hS) P G E H)
    (hγ : 0 < γ) (hr : Reconstruction (h.lattice hS) P G E H A γ) :
    ∃ k : ℕ, 1 ≤ k ∧ ∀ᶠ r : ℝ in atTop, ∃ c > (0 : ℝ), ∀ j : ℕ,
      c * ((2 : ℝ)^j * (2^k * r))^(-(45:ℝ)/16) ≤
        covariance P G H A r (2^j * (2^k * r)) := by
  obtain ⟨δ, F, hd, hspec, hu, hb⟩ := h.spectral_of_windows hS hT hq hB ho hs hH hi hc
    hα (hO.spectrum hα ho hs he) ht hγ hr
  obtain ⟨C, hC, hcut⟩ := h.pinning hS hT hq hB
  obtain ⟨_, hl⟩ := h.line_of_orbit hS hT hq hH hi hA ha ho hs hd
    (hspec.continuousOn hd ho hs) hu hC hcut
    (fun d hv => ⟨hspec.coupled hv, hb d hv⟩)
  exact hl.lower

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal
