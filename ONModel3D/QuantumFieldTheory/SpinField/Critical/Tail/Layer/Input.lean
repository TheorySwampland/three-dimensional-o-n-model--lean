module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared.Boundary

/-! Input for exchange of two adjacent layers, continuity/tail.md.
Both copies are shifted by the same lattice vector. Their comparison
law consists of two independent periodic samples. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Tail.Layer

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open scoped Topology InnerProductSpace

abbrev Pair (N : ℕ+) := SpinConfiguration N × SpinConfiguration N

variable {N : ℕ+}

def step : Site := Pi.single (0 : Fin 3) 1

def translatePair (a : Site) (p : Pair N) : Pair N := (shift a p.1,shift a p.2)

def Stationary (ρ : ProbabilityMeasure (Pair N)) : Prop :=
  ∀ a : Site, MeasurePreserving (translatePair a) ρ.toMeasure ρ.toMeasure

def Local (S : Finset Site) (F : Pair N → ℝ) : Prop :=
  ∀ p q, (∀ x ∈ S, p.1 x = q.1 x ∧ p.2 x = q.2 x) → F p = F q

def periodic (N : ℕ+) (β : ℝ) (k : ℕ) : Measure (Pair N) :=
  let μ := (torusState N β (dyadicProjection k)).toMeasure
  μ.prod μ

instance (N : ℕ+) (β : ℝ) (k : ℕ) : IsProbabilityMeasure (periodic N β k) := by
  unfold periodic
  infer_instance

def SurfaceBound (β : ℝ) (ρ : ProbabilityMeasure (Pair N)) : Prop :=
  ∃ C : ℝ, ∀ r k : ℕ, Set.InjOn (dyadicProjection k) (neighborhood (box (r+1)) : Set Site) →
    ∀ F : Pair N → ℝ, Continuous F → (∀ p, 0 ≤ F p) → Local (box (r+1)) F →
      (∫ p, F p ∂ρ.toMeasure) ≤ Real.exp (C * ((box (r+1) \ box r).card:ℝ)) *
        ∫ p, F p ∂periodic N β k

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Tail.Layer
end
