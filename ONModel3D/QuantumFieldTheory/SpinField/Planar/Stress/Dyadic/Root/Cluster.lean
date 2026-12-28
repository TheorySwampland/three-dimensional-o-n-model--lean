module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.ShortBound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Cluster.Average

/-! Reduction of the short tuples to total variation of a common
finite-dimensional posterior marginal. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root

open MeasureTheory QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin

open ProbabilityTheory Posterior

namespace Trim

variable {I J : Type} [Fintype I] [Fintype J] {T : Grid.Table I} {U : Grid.Table J}
    {e : J ↪ I} {ν : Grid.Law} {L c B E : ℝ} {n : ℕ}

def variation (T : Grid.Table I) (U : Grid.Table J) (e : J ↪ I) (ν : Grid.Law)
    (i : Fin n → J) (b : Fin n → Axis) : ℝ :=
  ∫ x, tvDist (Cluster.joint ν T.signal T.velocity (observed T x) (e ∘ i) b)
    (Cluster.joint ν U.signal U.velocity (observed U (restrict e x)) i b)
      ∂ν.toMeasure.prod (Grid.noise I)

def Close (T : Grid.Table I) (U : Grid.Table J) (e : J ↪ I) (ν : Grid.Law)
    (L : ℝ) (n : ℕ) (E : ℝ) : Prop :=
  ∀ i : Fin n → J, Grid.Included U L n i → ∀ b, variation T U e ν i b ≤ E

def meanPrice (I J : Type) [Fintype I] [Fintype J] (c B E : ℝ) : ℝ :=
  Cluster.meanCost c B * (Grid.dimension I + Grid.dimension J) ^ 4 * Real.sqrt E

theorem meanPrice_nonneg (I J : Type) [Fintype I] [Fintype J] (E : ℝ)
    (hc : 0 < c) (hB : 1 ≤ B) : 0 ≤ meanPrice I J c B E :=
  mul_nonneg (mul_nonneg (Cluster.meanCost_pos hc hB).le (by positivity)) (Real.sqrt_nonneg _)

theorem shortBound (h : Trim T U e L) (hc : 0 < c) (hB : 1 ≤ B)
    (hS : ∀ u, Controlled ν c B (T.signal u))
    (hV : ∀ i b a, Controlled ν c B (T.velocity i b a))
    (he : Close T U e ν L n E) :
    ShortBound T U e ν L n (meanPrice I J c B E) := by
  have hS' (u) : Controlled ν c B (U.signal u) := by
    rcases u with ⟨i,a⟩
    rw [h.signal]
    exact hS _
  have hV' (i b a) : Controlled ν c B (U.velocity i b a) := by
    rw [h.velocity]
    exact hV _ _ _
  intro i hi b
  have hv := Cluster.mean_gap hc hB hS hV hS' hV'
    (ρ := ⟨ν.toMeasure.prod (Grid.noise I),inferInstance⟩)
    (MeasurePreserving.id _) (preserving_restrict ν e) (e ∘ i) i b b
    (.of_forall fun x k a => h.report x.1 x.2 (i k) a)
  refine hv.trans ?_
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (he i hi b))
    (mul_nonneg (Cluster.meanCost_pos hc hB).le (by positivity))

end Trim

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root
end
