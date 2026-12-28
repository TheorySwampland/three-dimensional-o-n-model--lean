module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Weighted
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Measurable

/-! Averaging a different posterior error bound for every tuple.
The square root from the comparison is taken after averaging. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root

open MeasureTheory QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin

open Posterior Filter ProbabilityTheory
open scoped Classical

namespace Trim

variable {I J Ω : Type} [Fintype I] [Fintype J] [MeasurableSpace Ω]
    {π : Measure Ω} [IsProbabilityMeasure π]
    {T : Ω → Grid.Table I} {U : Ω → Grid.Table J} {ν : Grid.Law} {e : J ↪ I}
    {c B E L : ℝ} {n : ℕ}

theorem price_mean (I J : Type) [Fintype I] [Fintype J]
    (hc : 0 < c) (hB : 1 ≤ B) {v : Ω → ℝ} (hv : Integrable v π)
    (hn : ∀ ω, 0 ≤ v ω) :
    Integrable (fun ω => meanPrice I J c B (v ω)) π ∧
      (∫ ω, meanPrice I J c B (v ω) ∂π) ≤ meanPrice I J c B (∫ ω, v ω ∂π) := by
  have hs : Integrable (fun ω => Real.sqrt (v ω) ^ 2) π := by
    simpa only [Real.sq_sqrt (hn _)] using hv
  have hi : Integrable (fun ω => Real.sqrt (v ω)) π :=
    ((memLp_two_iff_integrable_sq
      (Real.continuous_sqrt.comp_aestronglyMeasurable hv.aestronglyMeasurable)).mpr hs).integrable
      (by norm_num)
  have hh := Grid.sq_average_le hi hs
  simp only [Real.sq_sqrt (hn _)] at hh
  refine ⟨hi.const_mul _, ?_⟩
  unfold meanPrice
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le hh)
    (mul_nonneg (Cluster.meanCost_pos hc hB).le (by positivity))

theorem MeanClose.term (h : MeanClose π T U e ν L n E) (hU : Grid.MeasurablePlan L U)
    (hc : 0 < c) (hB : 1 ≤ B) (i : Fin n → J) (b : Fin n → Axis)
    (hv : Integrable (fun ω => variation (T ω) (U ω) e ν i b) π) :
    let f := fun ω => shortTerm (T ω) (U ω) e ν L c B n i b
    Integrable f π ∧ (∫ ω, f ω ∂π) ≤ meanPrice I J c B E := by
  by_cases hi : ∃ ω, Grid.Included (U ω) L n i
  · obtain ⟨h₀,h₁⟩ := price_mean I J hc hB hv (fun _ => integral_nonneg fun _ => tvDist_nonneg)
    have hf : Integrable (fun ω => shortTerm (T ω) (U ω) e ν L c B n i b) π :=
      h₀.indicator (hU.cutoff n i)
    refine ⟨hf, (integral_mono hf h₀ ?_).trans (h₁.trans ?_)⟩
    · intro ω
      simp only [shortTerm]
      split
      · exact le_rfl
      exact meanPrice_nonneg I J _ hc hB
    · exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (h i hi b))
        (mul_nonneg (Cluster.meanCost_pos hc hB).le (by positivity))
  · push Not at hi
    simp only [shortTerm,ite_eq_right (hi _),integral_zero]
    exact ⟨integrable_const _,meanPrice_nonneg I J _ hc hB⟩

theorem MeanClose.cost (h : MeanClose π T U e ν L n E) (hU : Grid.MeasurablePlan L U)
    (hc : 0 < c) (hB : 1 ≤ B)
    (hv : ∀ i b, Integrable (fun ω => variation (T ω) (U ω) e ν (n := n) i b) π) :
    let f := fun ω => totalCost J n (shortTerm (T ω) (U ω) e ν L c B n)
    Integrable f π ∧ (∫ ω, f ω ∂π) ≤ Chain.tupleCount J n * meanPrice I J c B E := by
  rw [← totalCost_const]
  exact totalCost_integral (f := fun ω => shortTerm (T ω) (U ω) e ν L c B n)
    (fun i b => h.term hU hc hB i b (hv i b))

end Trim

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root
end
