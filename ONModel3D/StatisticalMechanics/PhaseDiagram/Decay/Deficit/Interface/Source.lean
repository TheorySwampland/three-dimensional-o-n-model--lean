module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial.Association

/-! The common setting of the modules on the fourth-order deficit, and the
statements on the magnetic readings which the closing step uses, section 一 of
research/phase-diagram/work/deficit.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit

open MeasureTheory
open QuantumFieldTheory.SpinField.Critical (RealTest)
open QuantumFieldTheory.SpinField.OrderedPhase.Radial (Positive)

variable {N : ℕ+}

/-- The standing hypotheses: a boundary state with three or four components. -/
structure Setting (β : ℝ) (ν : ProbabilityMeasure (SpinConfiguration N)) (i j : Fin N) : Prop where
  state : Threshold.BoundaryState β ν
  lower : 3 ≤ N.val
  upper : N.val ≤ 4
  ne : i ≠ j

/-- The centred square of the first block at a site. -/
def amp (i j : Fin N) (x : Site) (σ : SpinConfiguration N) : ℝ :=
  (σ x).val i ^ 2 + (σ x).val j ^ 2 - 2 / N

/-- The square of the first block summed with a window. -/
def front (φ : RealTest) (i j : Fin N) (R : ℕ) (σ : SpinConfiguration N) : ℝ :=
  windowField φ i R σ ^ 2 + windowField φ j R σ ^ 2

/-- The negative square of the other components summed with a window. -/
def rest (φ : RealTest) (i j : Fin N) (R : ℕ) (σ : SpinConfiguration N) : ℝ :=
  -∑ k with k ≠ i ∧ k ≠ j, windowField φ k R σ ^ 2

/-- The variance of one component summed with a window. -/
def variance (φ : RealTest) (i : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (R : ℕ) : ℝ :=
  ∫ σ, windowField φ i R σ ^ 2 ∂ν.toMeasure

/-- The unit `Y = R ^ 3 * b R ^ 2` of the summed amplitudes. -/
def unit (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (R : ℕ) : ℝ :=
  (R:ℝ) ^ 3 * double i j ν R ^ 2

/-- The covariance of two bounded readings. -/
def link {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (F G : Ω → ℝ) : ℝ :=
  (∫ ω, F ω * G ω ∂μ) - (∫ ω, F ω ∂μ) * ∫ ω, G ω ∂μ

/-- The sites in front of the first mirror, up to the depth `w * R` and the width `s * R`. -/
def slab (s w : ℝ) (R : ℕ) : Finset Site :=
  (Finset.Icc (fun _ => -(R:ℤ)) (fun _ => (R:ℤ))).filter fun x =>
    0 < x 0 ∧ (x 0 : ℝ) ≤ w * R ∧ |(x 1 : ℝ)| ≤ s * R ∧ |(x 2 : ℝ)| ≤ s * R

/-- The window lies behind the slab, at a fixed proportion of the radius. -/
def Behind (φ : RealTest) : Prop := ∃ c > 0, ∀ y, φ y ≠ 0 → y 0 ≤ -c

/-- The covariance of the two blocks is the fourth-order deficit. -/
def SourceDeficit (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) : Prop :=
  ∀ φ : RealTest, IsWindow φ → ∀ R : ℕ, 0 < R →
    link ν.toMeasure (front φ i j R) (rest φ i j R) =
      2 * ((N:ℝ) - 2) * (variance φ i ν R ^ 2 - (∫ σ, windowField φ i R σ ^ 4 ∂ν.toMeasure) / 3)

/-- Positive correlation of the blocks and the amplitudes after positive one-site tilts. -/
def SourcePositive (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) : Prop :=
  ∀ φ : RealTest, IsWindow φ → ∀ R : ℕ, 0 < R → ∀ (S : Finset Site) (w : Site → ℝ → ℝ),
    (∀ x, Continuous (w x)) → (∀ x, ∀ u ∈ Set.Icc (-1:ℝ) 1, 0 < w x u) →
      let W : SpinConfiguration N → ℝ := fun σ => ∏ x ∈ S, w x (amp i j x σ)
      Positive ν.toMeasure W (front φ i j R) (rest φ i j R) ∧
        ∀ x, Positive ν.toMeasure W (front φ i j R) (amp i j x) ∧
          Positive ν.toMeasure W (rest φ i j R) (amp i j x) ∧
            ∀ y, Positive ν.toMeasure W (amp i j x) (amp i j y)

/-- The fourth moments of the blocks in units of the variance. -/
def SourceMoment (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) : Prop :=
  ∃ C : ℝ, ∀ φ : RealTest, IsWindow φ → ∀ R : ℕ, 0 < R →
    (∫ σ, front φ i j R σ ^ 4 ∂ν.toMeasure) ≤ C * variance φ i ν R ^ 4 ∧
      (∫ σ, rest φ i j R σ ^ 4 ∂ν.toMeasure) ≤ C * variance φ i ν R ^ 4

/-- At a record every amplitude of the slab sees both blocks with the size `b R`. -/
def SourceLower (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) : Prop :=
  ∀ η : ℝ, 0 < η → η < 1/10 → ∀ C₀ : ℝ, ∃ φ : RealTest, IsWindow φ ∧ Behind φ ∧
    ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧ ∃ c > 0, ∃ R₀ : ℕ, ∀ R ≥ R₀, IsRecord (double i j ν) (1+η) C₀ R →
      0 < variance φ i ν R ∧ ∀ x ∈ slab s s R,
        c * double i j ν R * variance φ i ν R ≤ link ν.toMeasure (front φ i j R) (amp i j x) ∧
          c * double i j ν R * variance φ i ν R ≤ link ν.toMeasure (rest φ i j R) (amp i j x)

/-- The row sums of the covariance of the amplitudes at a record. -/
def SourceRow (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) : Prop :=
  ∀ η : ℝ, 0 < η → η < 1/10 → ∀ C₀ : ℝ, ∃ C : ℝ, ∃ R₀ : ℕ, ∀ R ≥ R₀,
    IsRecord (double i j ν) (1+η) C₀ R → ∀ x ∈ slab 1 1 R,
      ∑ y ∈ slab 1 1 R, link ν.toMeasure (amp i j x) (amp i j y) ≤ C * unit i j ν R

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit
end
