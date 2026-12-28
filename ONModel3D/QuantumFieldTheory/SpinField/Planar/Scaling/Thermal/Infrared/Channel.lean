module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Axis
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Wick
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Normalization

/-! Apply the four-point crossing test to each infrared cluster of one
heated realization. The singlet energy only has to be a spectral lower
bound for the dipole channel. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal

open Critical Critical.Interaction Filter MeasureTheory Infrared

/-- Separated moment representation in component units and its radial
resolution. The spin-zero floor and all upper cutoffs are conclusions
of crossing and same-color pairing. -/
def Infrared.Channel (Y : FieldLaw 2) (Δ e : ℝ) : Prop :=
  ∃ (M : MomentFamily 2) (K : Kernel 2) (μ : Crossing.Spectrum),
    RepresentsMoments (Y.map fun ω => Real.sqrt 2 • ω) M ∧ RepresentsSeparated M K ∧
      Conformal K Δ ∧ Crossing.Resolution (K 4) Δ μ ∧ Crossing.Spectrum.SpinBound μ ∧
      ∀ᵐ x ∂μ .singlet, e ≤ x.1

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {p : RealTest} {T : ℕ → ℝ} {q : ℝ} {u : ℕ → ℕ} {Q P Y : FieldLaw 2}
  {G : ℝ → ℝ} {η Δ e : ℝ}

/-- The numerical gap is independent of the subsequence, although the
scaling exponent and singlet spectrum may vary. -/
theorem HeatedLimit.margin (h : HeatedLimit ν S p T q u Q P)
    (hS : IsRawField S) (hT : Tendsto T atTop atTop) (hq : 0 ≤ q)
    (ho : Reheat.Orbit P G η) (hY : Y ∈ Infrared.cluster P G)
    (hs : Scales Y Δ) (hc : Channel Y Δ e) :
    e + 1 / 1000 < min (4 * Δ) (11 / 4) := by
  obtain ⟨M, K, μ, hm, hk, hconf, hr, hspin, he⟩ := hc
  obtain ⟨_, _, hl⟩ := ho.realize hY
  obtain ⟨h₁, h₂⟩ := ho.dimension hl hs
  exact hr.normalized_margin (h.cluster_wordBound hS hT hq ho hY) hm hk hconf
    (ho.axis_kernel hY hs hm hk) hspin h₁ h₂.le he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal
