module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Positive.Joint

/-! The first limit in `xy-cft/uniqueness.md` (3) uses actual heated
lattice correlations and the multiplier of the original critical probe. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat

open Critical Filter MeasureTheory NonGaussian StatisticalMechanics.PhaseDiagram
open Critical.Drop (axial)
open scoped Topology

/-- The state throughout a single lattice row. -/
def row (T : ℕ → ℝ) (q : ℝ) (n : ℕ) : ProbabilityMeasure (SpinConfiguration 2) :=
  XY.freeState (temperature betaChi T n q)

/-- Axial two-point value at physical separation `r`. The temperature
is held fixed as `r` varies. -/
def value (ν : ProbabilityMeasure (SpinConfiguration 2)) (S : LatticeFamily)
    (p : RealTest) (T : ℕ → ℝ) (q : ℝ) (n : ℕ) (hn : 0 < n) (r : ℝ) : ℝ :=
  (probeUnit ν S p (reciprocal n hn)).val ^ 2 * axial (row T q n) ⌊r * (n : ℝ)⌋₊

/-- One positive value suffices as input from fixed-dose heating. -/
def Anchor (ν : ProbabilityMeasure (SpinConfiguration 2)) (S : LatticeFamily)
    (p : RealTest) (T : ℕ → ℝ) (q : ℝ) (u : ℕ → ℕ) (hu : ∀ i, 0 < u i) : Prop :=
  ∃ r > (0 : ℝ), ∃ c > (0 : ℝ), ∀ᶠ i in atTop, c ≤ value ν S p T q (u i) (hu i) r

/-- Pointwise convergence on the entire positive axis in a common unit. -/
def AxisLimit (ν : ProbabilityMeasure (SpinConfiguration 2)) (S : LatticeFamily)
    (p : RealTest) (T : ℕ → ℝ) (q : ℝ) (u : ℕ → ℕ) (hu : ∀ i, 0 < u i)
    (G : ℝ → ℝ) : Prop :=
  ∀ r > (0 : ℝ), Tendsto (fun i => value ν S p T q (u i) (hu i) r) atTop (𝓝 (G r))

/-- The ordinary susceptibility part of the correlation-length estimate.
Only the range `m L ≤ 1` is needed. -/
def Growth (η c C : ℝ) : Prop :=
  ∀ β ∈ Set.Icc (betaChi / 2) betaChi, ∀ l L : ℕ, 1 ≤ l → l ≤ L → (L : ℝ) * m β ≤ 1 →
    c * ((L : ℝ) / l) ^ (3 / 2 + η) * susceptibility (XY.freeState β) l ≤
      susceptibility (XY.freeState β) L ∧
    susceptibility (XY.freeState β) L ≤
      C * ((L : ℝ) / l) ^ (2 - η) * susceptibility (XY.freeState β) l

/-- Both exponents refer to the same positive axial profile. -/
structure Strict (G : ℝ → ℝ) (η : ℝ) : Prop where
  gap : 0 < η
  positive : ∀ x : ℝ, 0 < x → 0 < G x
  growth : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ x y : ℝ, 0 < x → x ≤ y →
    c * (y / x) ^ (1 + η) * G y ≤ G x ∧ G x ≤ C * (y / x) ^ (3 / 2 - η) * G y

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat
