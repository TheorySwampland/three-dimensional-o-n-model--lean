module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Contact
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Lower
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Test
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Ratio

/-! From physical measurements on a single heated realization to the
two tests for positive mass. The magnetic four-point channel is used
at the endpoint itself. The thermal tests start from the actual point
kernels of the heated field, with no assumed bounds on their order. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat

open Critical Filter MeasureTheory NonGaussian StatisticalMechanics.PhaseDiagram
open Critical.Drop (axial)
open scoped Topology

open Critical.Interaction (Scales)
open Infrared (Dipole Row Channel Overlap ComparisonAtScale Reconstruction)

/-- The two observations on the same realization. The energy and
gap may depend on the orbit. The infrared input uses finite magnetic
records on the heated rows, and the heat input uses finite-order tests
of the disjoint dipoles in their original probe normalization. -/
structure Measurements (ν : ProbabilityMeasure (SpinConfiguration 2)) (u : ℕ → ℕ)
    (L : ℕ → Row) (P : FieldLaw 2) (f : ℕ → FieldLaw 2 → ℝ) (η : ℝ) : Prop where
  contact : Contact (Unit.T ν) 1 u P (profile P) f
  radial : (∀ Y ∈ Infrared.cluster P (profile P), ∃ Δ : ℝ,
      Scales Y Δ ∧ 1 / 2 < Δ ∧ Δ < 3 / 4) →
    ∃ (H A : Dipole) (E : FieldLaw 2 → ℝ) (α γ : ℝ), Geometry H A ∧
      (∀ Y ∈ Infrared.cluster P (profile P), ∀ Δ, Scales Y Δ → Channel Y Δ (E Y)) ∧
      LowerSemicontinuousOn E (Infrared.cluster P (profile P)) ∧
      0 < α ∧ Overlap P (profile P) E H A α ∧ ComparisonAtScale L P (profile P) E H ∧
      0 < γ ∧ Reconstruction L P (profile P) E H A γ
  heat : ∀ H A : Dipole, Geometry H A → ∃ᶠ r : ℝ in atTop,
    ∃ (hr : 0 < r) (Δ : ℝ), 0 < Δ ∧ 3 / 2 - η ≤ 2 * Δ ∧ Heat.Tests ν 1 u P H A ⟨r, hr⟩ Δ

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {p : RealTest} {T : ℕ → ℝ} {q : ℝ} {u : ℕ → ℕ} {Q P : FieldLaw 2}

variable {e : FieldLaw 2 → ℝ → ℝ} {Z A D : FieldLaw 2 → ℝ}
  {η c C B K H E r : ℝ}

theorem Measurements.response (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (h : HeatedLimit ν S p (Unit.T ν) 1 u Q P)
    (hT : Tendsto (Unit.T ν) atTop atTop) (hB : Current.BoundedTwist)
    (hz : Tendsto (fun i => rate betaChi (Unit.T ν) m (u i) 1) atTop (𝓝 0))
    (ho : Orbit P (profile P) η) (hg : Growth η c C) (hc : 0 < c) (hC : 0 < C)
    (hf : Plane S e Z B K H E) (ha : AxisReading S (quotient e) Z D A r)
    (hd : Measurements ν u (h.lattice hS) P (secant (quotient e) Z) η) :
    Response ν u (h.lattice hS) P (profile P) := by
  have hl := axis_limit hν hS hp h hT zero_le_one
  refine ⟨(hd.contact.rigidity hS h hT zero_le_one hz hl ho hg hc hC hf ha).1, ?_, ?_⟩
  · intro hs
    obtain ⟨F, J, L, α, γ, hw, hch, he, hα, hv, ht, hγ, hr⟩ := hd.radial hs
    have hsc (Y) (hY : Y ∈ Infrared.cluster P (profile P)) : ∃ Δ : ℝ, Scales Y Δ := by
      obtain ⟨Δ, hΔ, _⟩ := hs Y hY
      exact ⟨Δ, hΔ⟩
    exact ⟨F, J, hw, h.spectral_of_windows hS hT zero_lt_one hB ho hsc hw.inner hw.inside
      hch hα (hv.spectrum hα ho hsc he) ht hγ hr⟩
  · intro F J hw
    have hJ : Heat.Separated J := ⟨hw.outer.1.1, hw.outer.2.1, hw.apart_outer⟩
    apply (hd.heat F J hw).mono
    rintro s ⟨hs, Δ, hΔ, hle, htest⟩
    exact Heat.source_of_tests hν hS hp h hT zero_le_one hz ho.strict hw.inside hw.inner
      hw.apart_inner hw.distant.outside hJ hs hΔ hle htest

/-- Assembly using the same length estimates as for the upper mass
bound. The collapsing realization is selected by compactness after
fixing the plane and trace measurements on the compact family. -/
theorem Input.of_measurements (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hs : Unit.OnClusters ν S p (Set.Iio (11 / 4)))
    (hB : Current.BoundedTwist) (hf : ∀ᶠ M in atTop, Dose.Forest ν (Unit.T ν) M)
    (hw : Length.Wire.Input) (hm : Length.Meeting 1) (hr : Length.NoPlateau)
    (hplane : Plane S e Z B K H E) (ha : AxisReading S (quotient e) Z D A r)
    (hd : ∀ (u : ℕ → ℕ) (Q P : FieldLaw 2) (h : HeatedLimit ν S p (Unit.T ν) 1 u Q P),
      Tendsto (fun i => rate betaChi (Unit.T ν) m (u i) 1) atTop (𝓝 0) →
      IsNondegenerate P → ∀ η, Orbit P (profile P) η →
        Measurements ν u (h.lattice hS) P (secant (quotient e) Z) η) :
    Input ν S p hS := by
  obtain ⟨M, hM, hcomp⟩ := hw.comparison hm
  obtain ⟨η, hη, c, hc, C, hC, hg⟩ := Length.growth_of_twist hw hm hM hcomp hr hB
  have hT := Unit.tendsto_T hν hS hp hs
  refine ⟨hB, hf, ⟨hw⟩, ⟨hm⟩, hr, ?_⟩
  intro u Q P h hz hn _ _
  have ho := (actual hν hS hp hs hB hf zero_le_one h hz hg hη hc hC).2
  exact Measurements.response hν hS hp h hT hB hz ho hg hc hC hplane ha (hd u Q P h hz hn η ho)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat
