module

public import ONModel3D.Definition
public import Mathlib.Analysis.Convex.Extreme

/-!
# Homogeneous phases of the cubic O(N) model

The order parameter is the mean spin of a translation-ergodic state.
Extremality for the full Gibbs specification also compares nonstationary laws.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D

open MeasureTheory
open scoped NNReal

variable {N : ℕ+}

/-- Mean spin at the origin, in the same units as the interaction. -/
def magnetization (ν : ProbabilityMeasure (SpinConfiguration N)) : SpinSpace N :=
  ∫ σ, (σ 0).val ∂ν.toMeasure

/-- Largest possible length of the mean spin among translation-invariant Gibbs laws. -/
def spontaneousMagnetization (N : ℕ+) (β : ℝ) : ℝ :=
  sSup {m : ℝ | ∃ ν : ProbabilityMeasure (SpinConfiguration N),
    IsTranslationInvariant ν ∧ IsGibbsState β ν ∧ m = ‖magnetization ν‖}

/-- A homogeneous Gibbs state in which every event invariant modulo null sets
under every lattice translation has probability zero or one. -/
def IsErgodicGibbsState (β : ℝ) (ν : ProbabilityMeasure (SpinConfiguration N)) : Prop :=
  IsGibbsState β ν ∧ IsTranslationInvariant ν ∧
    ∀ E : Set (SpinConfiguration N), MeasurableSet E →
      (∀ a : Site, ∀ᵐ σ ∂ν.toMeasure, ((fun x => σ (a + x)) ∈ E ↔ σ ∈ E)) →
        ν.toMeasure E = 0 ∨ ν.toMeasure E = 1

/-- Pure means extreme among all Gibbs laws at this inverse temperature. -/
def IsPureGibbsState (β : ℝ) (ν : ProbabilityMeasure (SpinConfiguration N)) : Prop :=
  ν.toMeasure ∈ Set.extremePoints ℝ≥0
    ((fun μ : ProbabilityMeasure (SpinConfiguration N) => μ.toMeasure) ''
      {μ | IsGibbsState β μ})

/-- The sphere of possible spontaneous magnetizations. At radius zero it is a singleton. -/
abbrev MagnetizationSphere (N : ℕ+) (β : ℝ) : Type :=
  ↥(Metric.sphere (0 : SpinSpace N) (spontaneousMagnetization N β))

/-- Mix the phases using a probability law on magnetization vectors. -/
def IsPhaseMixture {β : ℝ}
    (phase : MagnetizationSphere N β → ProbabilityMeasure (SpinConfiguration N))
    (π : ProbabilityMeasure (MagnetizationSphere N β))
    (ν : ProbabilityMeasure (SpinConfiguration N)) : Prop :=
  ∀ E : Set (SpinConfiguration N), MeasurableSet E →
    ν.toMeasure E = ∫⁻ v, (phase v).toMeasure E ∂π.toMeasure

/-- One family both parametrizes all translation-ergodic Gibbs states and
gives the unique mixture decomposition of every translation-invariant Gibbs state. -/
structure ClassifiesPhases (β : ℝ)
    (phase : MagnetizationSphere N β → ProbabilityMeasure (SpinConfiguration N)) : Prop where
  /-- All event probabilities depend measurably on the parameter. -/
  measurable : ∀ E : Set (SpinConfiguration N), MeasurableSet E →
    Measurable (fun v => (phase v).toMeasure E)
  /-- Different vectors give distinct phases, with the specified magnetization. -/
  mean : ∀ v, magnetization (phase v) = v.val
  /-- Every phase is extremal even against decompositions into general Gibbs states. -/
  pure : ∀ v, IsPureGibbsState β (phase v)
  /-- The family consists of exactly the translation-ergodic Gibbs states. -/
  ergodic : ∀ ν, IsErgodicGibbsState β ν ↔ ∃ v, phase v = ν
  /-- Every translation-invariant Gibbs law admits exactly one mixing measure. -/
  decomposition : ∀ ν, IsTranslationInvariant ν ∧ IsGibbsState β ν ↔
    ∃! π, IsPhaseMixture phase π ν
  /-- Every probability distribution of the order parameter produces a Gibbs law. -/
  realization : ∀ π, ∃ ν, IsPhaseMixture phase π ν ∧
    IsTranslationInvariant ν ∧ IsGibbsState β ν

end QFTModel.ONModel3D
end
