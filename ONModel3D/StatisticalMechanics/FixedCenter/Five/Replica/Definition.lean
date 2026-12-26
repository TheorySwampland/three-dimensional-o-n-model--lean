module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Heat.Prediction
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Matrix.Stack

/-! Gaussian posterior replicas in the two experiments of `centerstep/skew.md`.
The standard deviation `σ` refers to the finer reading. The initial experiment
uses only that reading, and increments use both. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Replica

open MeasureTheory ProbabilityTheory Set Heat

variable {ι κ : Type} [Fintype ι] [Fintype κ]
local notation "E" => (ι → ℝ)

/-- Replica `none` is the original table. -/
abbrev Stack (κ ι : Type) := Option κ × ι → ℝ

/-- Fine and coarse readings, in that order. -/
abbrev Signal (ι : Type) := (ι → ℝ) × (ι → ℝ)

/-- Replica stack together with the two readings. -/
abbrev Sample (κ ι : Type) := Stack κ ι × Signal ι

/-- All additional replicas use the first reading. -/
def initial (R : Type) : R → Bool := fun _ => false

/-- First group for the fine reading, second group for the coarse reading. -/
def increment (R : Type) : R ⊕ R → Bool := Sum.elim (fun _ => false) (fun _ => true)

def coarse (b : κ → Bool) (a : Option κ) : Bool := a.elim false b

def scale (b : κ → Bool) (σ : ℝ) (a : Option κ) : ℝ :=
  if coarse b a then 2 * σ else σ

def reading (b : κ → Bool) (A : Signal ι) (a : Option κ) : E :=
  if coarse b a then A.2 else A.1

/-- The prior before including the Gaussian likelihoods. -/
def stackPrior (μ : Measure E) (κ : Type) [Fintype κ] : Measure (Stack κ ι) :=
  (Measure.pi fun _ : Option κ => μ).map Function.uncurry

/-- Independent copies from the specified posterior for each replica. -/
def conditional (μ : Measure E) (b : κ → Bool) (σ : ℝ) (A : Signal ι) :
    Measure (Stack κ ι) :=
  (Measure.pi (fun a => post μ id (scale b σ a) (reading b A a))).map Function.uncurry

/-- Law of the fine reading followed by an independent Gaussian increment. -/
def signal (μ : Measure E) (σ : ℝ) : Measure (Signal ι) :=
  volume.withDensity fun A =>
    ENNReal.ofReal (density μ id σ A.1 * pdf (Real.sqrt 3 * σ) A.1 A.2)

/-- The contribution of a single replica relative to its prior. -/
def factor (μ : Measure E) (b : κ → Bool) (σ : ℝ) (A : Signal ι) (a : Option κ) (x : E) : ℝ :=
  pdf (scale b σ a) x (reading b A a) / density μ id (scale b σ a) (reading b A a)

/-- Joint density relative to the stack prior and Lebesgue measure on the signals. -/
def likelihood (μ : Measure E) (b : κ → Bool) (σ : ℝ) (x : Stack κ ι) (A : Signal ι) : ℝ :=
  pdf σ (Linear.replica x none) A.1 * pdf (Real.sqrt 3 * σ) A.1 A.2 *
    ∏ j : κ, factor μ b σ A (some j) (Linear.replica x (some j))

/-- Common formula for the tilted and reference experiments. -/
def law (μ : Measure E) (b : κ → Bool) (σ : ℝ) : Measure (Sample κ ι) :=
  ((stackPrior μ κ).prod volume).withDensity fun u =>
    ENNReal.ofReal (likelihood μ b σ u.1 u.2)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Replica
end
