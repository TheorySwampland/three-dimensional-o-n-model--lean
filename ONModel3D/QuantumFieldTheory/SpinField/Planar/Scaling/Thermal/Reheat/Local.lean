module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Measurement
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Measured

/-! Fixed-order tests precede the choice of either dipole. On the
infrared side, the dimension in the crossing channel and in the radial
expansion is read once from the normalized law. The bounds on the two
overlaps need only be strictly positive at each law. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat

open Critical Filter MeasureTheory NonGaussian StatisticalMechanics.PhaseDiagram
open Critical.Interaction (Scales)
open Infrared (Dipole Channel Radial Overlap ComparisonAtScale Reconstruction)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {p : RealTest} {u : ℕ → ℕ} {Q P : FieldLaw 2} {η : ℝ}
  {f : ℕ → FieldLaw 2 → ℝ}

/-- A single radial expansion and crossing channel per normalized law.
The energy is shared with the two lattice comparisons. -/
def ChannelTests (L : ℕ → Infrared.Row) (P : FieldLaw 2) (η : ℝ) : Prop :=
  ContinuousOn axisDimension (Infrared.cluster P (profile P)) →
  (∃ ε > (0 : ℝ), ∀ Y ∈ Infrared.cluster P (profile P), profile Y 1 = 1 ∧
    Strict (profile Y) η ∧ Scales Y (axisDimension Y) ∧
    1/2 + ε ≤ axisDimension Y ∧ axisDimension Y + ε ≤ 3/4) →
  ∃ (H A : Dipole) (E : FieldLaw 2 → ℝ) (α γ D : ℝ),
    Geometry H A ∧ LowerSemicontinuousOn E (Infrared.cluster P (profile P)) ∧
    0 < α ∧ 0 < γ ∧ 0 < D ∧
    (∀ Y ∈ Infrared.cluster P (profile P), Channel Y (axisDimension Y) (E Y) ∧
      ∃ x y, 0 < x ∧ x ≤ D ∧ 0 < y ∧ y ≤ D ∧
        Radial Y H A (axisDimension Y) (E Y) α x y D) ∧
    ComparisonAtScale L P (profile P) E H ∧
    Reconstruction L P (profile P) E H A γ

theorem ChannelTests.readings {L : ℕ → Infrared.Row} (hs : ChannelTests L P η)
    (ho : Orbit P (profile P) η)
    (hscale : ∀ Y ∈ Infrared.cluster P (profile P), ∃ Δ : ℝ,
      Scales Y Δ ∧ 1 / 2 < Δ ∧ Δ < 3 / 4) :
    ∃ (H A : Dipole) (E : FieldLaw 2 → ℝ) (α γ : ℝ), Geometry H A ∧
      (∀ Y ∈ Infrared.cluster P (profile P), ∀ Δ, Scales Y Δ → Channel Y Δ (E Y)) ∧
      LowerSemicontinuousOn E (Infrared.cluster P (profile P)) ∧
      0 < α ∧ Overlap P (profile P) E H A α ∧ ComparisonAtScale L P (profile P) E H ∧
      0 < γ ∧ Reconstruction L P (profile P) E H A γ := by
  have hcanonical (Y) (hY : Y ∈ Infrared.cluster P (profile P)) :
      Scales Y (axisDimension Y) := by
    obtain ⟨Δ, hΔ, _⟩ := hscale Y hY
    rwa [ho.axisDimension_eq hY hΔ]
  obtain ⟨ε, hε, he⟩ := ho.dimension_margin (fun Y hY => ⟨_, hcanonical Y hY⟩)
  obtain ⟨H, A, E, α, γ, D, hw, hE, hα, hγ, hD, hc, hcmp, hr⟩ :=
    hs ho.continuousOn_axisDimension ⟨ε, hε, fun Y hY =>
      ⟨(ho.cluster_strict hY).1, (ho.cluster_strict hY).2, hcanonical Y hY,
        he Y hY _ (hcanonical Y hY)⟩⟩
  refine ⟨H, A, E, α, γ, hw, ?_, hE, hα, ⟨D, hD, ?_⟩, hcmp, hγ, hr⟩
  · intro Y hY Δ hΔ
    rw [← ho.axisDimension_eq hY hΔ]
    exact (hc Y hY).1
  · intro Y hY
    obtain ⟨x, y, hx, hx', hy, hy', hv⟩ := (hc Y hY).2
    refine ⟨x, y, hx, hx', hy, hy', ?_⟩
    intro Δ hΔ
    rwa [← ho.axisDimension_eq hY hΔ]

theorem Measurements.of_local (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (h : HeatedLimit ν S p (Unit.T ν) 1 u Q P)
    (hT : Tendsto (Unit.T ν) atTop atTop)
    (hz : Tendsto (fun i => rate betaChi (Unit.T ν) m (u i) 1) atTop (𝓝 0))
    (ho : Orbit P (profile P) η)
    (ht : Contact (Unit.T ν) 1 u P (profile P) f)
    (hf : ∃ d > (0 : ℝ), 3/2 - η ≤ 2*d ∧
      ∀ i, ∀ δ : ℝ, 0 < δ → Heat.FixedOrder ν 1 u (Heat.localClass P d) i δ)
    (hs : ChannelTests (h.lattice hS) P η) :
    Measurements ν u (h.lattice hS) P f η := by
  refine ⟨ht, hs.readings ho, ?_⟩
  · intro H A hw
    obtain ⟨d, hd, hle, htest⟩ := hf
    have hi : Heat.Separated H := ⟨hw.inner.1.1, hw.inner.2.1, hw.apart_inner⟩
    have ha : Heat.Separated A := ⟨hw.outer.1.1, hw.outer.2.1, hw.apart_outer⟩
    exact (Heat.measured hν hS hp h hT zero_le_one hz ho.strict hd hle htest
      hw.inside hi hw.distant.outside ha).frequently

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat
