module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.Marks
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.Potential

/-! Sparse single-site perturbations on a finite quotient,
continuity/quenched.md (1). The logarithm is taken before averaging
the marks. The reference law is always the zero-field torus law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace Quenched

open scoped Classical

structure Perturbation (N : ℕ+) where
  i : Fin N
  j : Fin N
  δ : ℝ
  c : Fin 3 → ℝ
  V : Fin 3 → ℝ → ℝ
  coeff : ∀ k, 0 ≤ c k
  cont : ∀ k, Continuous (V k)

variable {N : ℕ+} {T : Type} [Fintype T]

namespace Perturbation

variable (P : Perturbation N)

def linear (x : ℝ) (v : Spin N) : ℝ := x * v.val P.i + P.δ * v.val P.j

def mark (k : Option (Fin 3)) (v : Spin N) : ℝ := potential P.V k (v.val P.j)

def score (s x : ℝ) (ω : T → Option (Fin 3)) (η : T → Spin N) : ℝ :=
  exponent P.i P.j s P.δ x P.V ω η

theorem score_apply (s x : ℝ) (ω : T → Option (Fin 3)) (η : T → Spin N) :
    P.score s x ω η = ∑ a, (s * P.linear x (η a) + P.mark (ω a) (η a)) := rfl

theorem continuous_linear (x : ℝ) : Continuous (P.linear x) :=
  (((EuclideanSpace.proj P.i).continuous.comp continuous_subtypeVal).const_mul x).add
    (((EuclideanSpace.proj P.j).continuous.comp continuous_subtypeVal).const_mul P.δ)

theorem continuous_mark (k : Option (Fin 3)) : Continuous (P.mark k) :=
  (continuous_potential P.V P.cont k).comp
    ((EuclideanSpace.proj P.j).continuous.comp continuous_subtypeVal)

theorem continuous_score (s x : ℝ) (ω : T → Option (Fin 3)) : Continuous (P.score s x ω) :=
  continuous_exponent P.i P.j s P.δ x P.V P.cont ω

theorem mark_none (v : Spin N) : P.mark none v = 0 := rfl

variable [AddCommGroup T]

def law (β : ℝ) (π : Site →+ T) (s x : ℝ) (ω : T → Option (Fin 3)) :
    ProbabilityMeasure (PeriodicConfig N T) :=
  ⟨(torusLaw N β π).toMeasure.tilted (P.score s x ω), isProbabilityMeasure_tilted
    ((P.continuous_score s x ω).rexp.integrable_of_hasCompactSupport (.of_compactSpace _))⟩

theorem law_toMeasure (β : ℝ) (π : Site →+ T) (s x : ℝ) (ω : T → Option (Fin 3)) :
    (P.law β π s x ω).toMeasure = (torusLaw N β π).toMeasure.tilted (P.score s x ω) := rfl

def pressureChange (β : ℝ) (π : Site →+ T) (s x : ℝ) : ℝ :=
  ∑ ω : T → Option (Fin 3), mass s P.c ω *
    Length.logTilt (torusLaw N β π).toMeasure (P.score s x ω)

def quotient (β : ℝ) (π : Site →+ T) (s x : ℝ) : ℝ :=
  P.pressureChange β π s x / (s * Fintype.card T)

end Perturbation

end Quenched

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
end
