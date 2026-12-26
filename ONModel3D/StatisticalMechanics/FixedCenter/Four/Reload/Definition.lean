module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Fill.Result
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Shift.Entropy
import Mathlib.Tactic

/-! The random marked set and fresh draw used to replace a collection
of edges. The selection kernel is arbitrary subject to the retained
center cutoff. See centerstep/stream.md, (6). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Reload

open MeasureTheory Finset
open Four.Stream
open Five.Change (Moment)
open scoped ENNReal

variable {N : ℕ+} {V E : Type} {m : ℕ}

abbrev Sample (N : ℕ+) (V E : Type) (m : ℕ) :=
  World N V E m × Finset E × World N V E m

/-- Second-moment information on the initial change of law. -/
structure Tilt {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (ρ : Ω → ℝ) (B : ℝ) : Prop where
  measurable : Measurable ρ
  nonneg : ∀ x, 0 ≤ ρ x
  integrable : Integrable ρ μ
  mass : (∫ x, ρ x ∂μ) = 1
  sq_integrable : Integrable (fun x => ρ x ^ 2) μ
  sq_le : (∫ x, ρ x ^ 2 ∂μ) ≤ Real.exp B

/-- The number of resampled edges. -/
def count (z : Sample N V E m) : ℝ := z.2.1.card

variable [Fintype E] [DecidableEq E]

/-- Selection probabilities conditional on the old world. -/
structure Plan (C : ℝ) (π : World N V E m → Finset E → ℝ) : Prop where
  measurable : ∀ I, Measurable fun x => π x I
  nonneg : ∀ x I, 0 ≤ π x I
  total : ∀ x, ∑ I, π x I = 1
  keep : ∀ x I, π x I ≠ 0 → Fill.Keep C I x.1

/-- Uniform in the time mesh and in the selection probabilities. -/
def factor (G : Graph N V E) (C B : ℝ) :=
  Real.sqrt (Real.exp B) *
    Real.sqrt ((1 + Real.exp (Fill.cost G.β * (1 + C))) ^ Fintype.card E)

variable [Fintype V]

def part (G : Graph N V E) (m : ℕ) (Δ C R : ℝ) (π : World N V E m → Finset E → ℝ)
    (I : Finset E) : Measure (World N V E m × World N V E m) :=
  ((G.law m Δ).prod (Fill.refill G m Δ C R I)).withDensity
    fun p => ENNReal.ofReal (π p.1 I)

def base (G : Graph N V E) (m : ℕ) (Δ C R : ℝ) (π : World N V E m → Finset E → ℝ) :
    Measure (Sample N V E m) :=
  Measure.sum fun I => (part G m Δ C R π I).map fun p => (p.1, I, p.2)

def joint (G : Graph N V E) (m : ℕ) (Δ C R : ℝ) (π : World N V E m → Finset E → ℝ)
    (ρ : World N V E m → ℝ) :=
  (base G m Δ C R π).withDensity fun z => ENNReal.ofReal (ρ z.1)

variable [DecidableEq V]

def out (G : Graph N V E) (z : Sample N V E m) :=
  Fill.replaceWorld G z.2.1 z.1 z.2.2

def law (G : Graph N V E) (m : ℕ) (Δ C R : ℝ) (π : World N V E m → Finset E → ℝ)
    (ρ : World N V E m → ℝ) :=
  (joint G m Δ C R π ρ).map (out G)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Reload
end
