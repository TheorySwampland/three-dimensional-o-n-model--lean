module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Distance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Marked
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.FarWeight

/-! The sum of all long-tuple errors after averaging over height.
The index separated from the rest can depend on the tuple. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root

open MeasureTheory QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin

open Posterior

namespace Trim

variable {I Ω : Type} [Fintype I] [MeasurableSpace Ω]
    {π : Measure Ω} [IsProbabilityMeasure π]
    {T : Ω → Grid.Table I} {ν : Grid.Law} {n : ℕ} {M L c B E : ℝ}

theorem MeanFar.prices (h : MeanFar π T ν L n E)
    (hT : Grid.MeasurablePlan M T) (hc : 0 < c) (hB : 1 ≤ B)
    (hS : ∀ ω u, Controlled ν c B ((T ω).signal u))
    (hV : ∀ ω i b a, Controlled ν c B ((T ω).velocity i b a)) :
    ∃ A : Ω → (Fin n → I) → (Fin n → Axis) → ℝ, (∀ ω, LongPrices (T ω) ν L n (A ω)) ∧
      Integrable (fun ω => totalCost I n (A ω)) π ∧
      (∫ ω, totalCost I n (A ω) ∂π) ≤ Chain.tupleCount I n * meanPrice I I c B E := by
  have ex (i : Fin n → I) (b : Fin n → Axis) : ∃ f : Ω → ℝ,
      Integrable f π ∧ (∫ ω, f ω ∂π) ≤ meanPrice I I c B E ∧
      ∀ ω, 0 ≤ f ω ∧ (Function.Injective i → ¬Chain.close (T ω) L n i →
        (∫ x, |derivative (T ω) ν n i b x| ∂ν.toMeasure.prod (Grid.noise I)) ≤ f ω) := by
    by_cases hi : far T L i
    · obtain ⟨k,hk⟩ := h i hi
      obtain ⟨hv,hv'⟩ := price_mean I I hc hB
        ((distance_test ν hT i b k).integrable π) (fun _ => distance_nonneg ..)
      refine ⟨_,hv,hv'.trans ?_,fun ω => ⟨meanPrice_nonneg I I _ hc hB,fun _ _ =>
        far_derivative hc hB (hS ω) (hV ω) i b k⟩⟩
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hk b))
        (mul_nonneg (Cluster.meanCost_pos hc hB).le (by positivity))
    · refine ⟨fun _ => 0,integrable_const _,?_,fun ω => ⟨le_rfl,fun hi' hw =>
        (hi ⟨hi',ω,hw⟩).elim⟩⟩
      rw [integral_zero]
      exact meanPrice_nonneg I I _ hc hB
  choose f hf using ex
  let A (ω : Ω) (i : Fin n → I) (b : Fin n → Axis) := f i b ω
  refine ⟨A,fun ω i b => (hf i b).2.2 ω,?_⟩
  rw [← totalCost_const]
  exact totalCost_integral (f := A) fun i b => ⟨(hf i b).1,(hf i b).2.1⟩

theorem long_mean (π : Measure Ω) [IsProbabilityMeasure π] (p : Part)
    (hT : Grid.MeasurablePlan M T) (hc : 0 < c) (hB : 1 ≤ B)
    (hS : ∀ ω u, Controlled ν c B ((T ω).signal u))
    (hV : ∀ ω i b a, Controlled ν c B ((T ω).velocity i b a))
    (hz : ∀ ω, (T ω).pos (T ω).root = 0) (hM : 1 ≤ M) (hle : L ≤ M)
    (h₂ : MeanFar π T ν L 2 E) (h₃ : MeanFar π T ν L 3 E) :
    (∫ ω, ∫ σ, |Grid.root ν M p (T ω) σ - Grid.root ν L p (T ω) σ|
      ∂ν.toMeasure ∂π) ≤
      4096 * M ^ 3 * ((Chain.tupleCount I 2 + Chain.tupleCount I 3) *
        meanPrice I I c B E) := by
  obtain ⟨A,ha,hi,hi'⟩ := h₂.prices hT hc hB hS hV
  obtain ⟨D,hd,hj,hj'⟩ := h₃.prices hT hc hB hS hV
  refine (integral_mono_of_nonneg (.of_forall fun _ => integral_nonneg fun _ => abs_nonneg _)
    ((hi.add hj).const_mul (4096 * M ^ 3))
    (.of_forall fun ω => long_point p (table_integrable hc hB (hS ω) (hV ω))
      (hz ω) hM hle (ha ω) (hd ω))).trans ?_
  simp only [Pi.add_apply]
  rw [integral_const_mul,integral_add hi hj,add_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add hi' hj') (by positivity)

end Trim

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root
end
