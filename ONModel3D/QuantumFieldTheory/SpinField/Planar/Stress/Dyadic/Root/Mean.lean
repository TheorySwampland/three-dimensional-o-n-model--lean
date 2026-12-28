module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Marked
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Endpoint.Parameter

/-! Average cost of changing the posterior table at fixed diameter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root

open MeasureTheory QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin

open Posterior

namespace Trim

variable {I J Ω : Type} [Fintype I] [Fintype J] [MeasurableSpace Ω]
    {T : Ω → Grid.Table I} {U : Ω → Grid.Table J} {ν : Grid.Law} {e : J ↪ I}
    {c B E L M : ℝ}

theorem short_mean (π : Measure Ω) [IsProbabilityMeasure π] (p : Part)
    (h : ∀ ω, Trim (T ω) (U ω) e L)
    (hT : Grid.MeasurablePlan M T) (hU : Grid.MeasurablePlan L U)
    (hc : 0 < c) (hB : 1 ≤ B)
    (hS : ∀ ω u, Controlled ν c B ((T ω).signal u))
    (hV : ∀ ω i b a, Controlled ν c B ((T ω).velocity i b a))
    (hz : ∀ ω, (T ω).pos (T ω).root = 0) (hL : 1 ≤ L)
    (h₂ : MeanClose π T U e ν L 2 E) (h₃ : MeanClose π T U e ν L 3 E) :
    (∫ ω, ∫ σ, |Grid.root ν L p (T ω) σ - Grid.root ν L p (U ω) σ|
      ∂ν.toMeasure ∂π) ≤
      4096 * L ^ 3 * ((Chain.tupleCount J 2 + Chain.tupleCount J 3) *
        meanPrice I J c B E) := by
  have hv (n : ℕ) (i : Fin n → J) (b : Fin n → Axis) :=
    (variation_test ν e hT hU i b).integrable π
  obtain ⟨hi,hi'⟩ := h₂.cost hU hc hB (hv 2)
  obtain ⟨hj,hj'⟩ := h₃.cost hU hc hB (hv 3)
  refine (integral_mono_of_nonneg (.of_forall fun _ => integral_nonneg fun _ => abs_nonneg _)
    ((hi.add hj).const_mul (4096 * L ^ 3))
    (.of_forall fun ω => (h ω).short_point p hc hB (hS ω) (hV ω) (hz ω) hL)).trans ?_
  simp only [Pi.add_apply]
  rw [integral_const_mul,integral_add hi hj,add_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add hi' hj') (by positivity)

end Trim

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root
end
