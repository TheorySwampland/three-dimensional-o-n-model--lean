module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Random

/-! At a fixed parameter, keep each total variation estimate inside
the chain sum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root

open MeasureTheory QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin

open Posterior Filter
open scoped Classical

namespace Trim

variable {I J : Type} [Fintype I] [Fintype J]
    {T : Grid.Table I} {U : Grid.Table J} {ν : Grid.Law} {e : J ↪ I}
    {c B L : ℝ}

theorem short_integral (h : Trim T U e L) (hc : 0 < c) (hB : 1 ≤ B)
    (hS : ∀ u, Controlled ν c B (T.signal u))
    (hV : ∀ i b a, Controlled ν c B (T.velocity i b a)) (n : ℕ) :
    let F := fun x => shortCost T U e ν (observed T x) (observed U (restrict e x)) L n
    Integrable F (ν.toMeasure.prod (Grid.noise I)) ∧
      (∫ x, F x ∂ν.toMeasure.prod (Grid.noise I)) ≤
        totalCost J n (shortTerm T U e ν L c B n) := by
  have hT := table_integrable hc hB hS hV
  have hS' := h.retain_signal hS
  have hV' := h.retain_velocity hV
  have hU := table_integrable hc hB hS' hV'
  let f (x : Sample I) (i : Fin n → J) (b : Fin n → Axis) :=
    if Grid.Included U L n i then
      |derivative T ν n (e ∘ i) b x - derivative U ν n i b (restrict e x)|
    else 0
  have hf : (fun x => shortCost T U e ν (observed T x) (observed U (restrict e x)) L n) =
      (fun x => totalCost J n (f x)) := by
    funext x
    unfold shortCost totalCost
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : Grid.Included U L n i
    · simp only [f,ite_eq_left hi,derivative]
    · simp only [f,ite_eq_right hi,Finset.sum_const_zero]
  rw [hf]
  refine totalCost_integral (f := f) ?_
  intro i b
  by_cases hi : Grid.Included U L n i
  · simp only [f,shortTerm,ite_eq_left hi]
    refine ⟨((hT n (e ∘ i) b).sub
      ((preserving_restrict ν e).integrable_comp_of_integrable (hU n i b))).abs,?_⟩
    exact Cluster.mean_gap hc hB hS hV hS' hV'
      (ρ := ⟨ν.toMeasure.prod (Grid.noise I),inferInstance⟩)
      (MeasurePreserving.id _) (preserving_restrict ν e) (e ∘ i) i b b
      (.of_forall fun x k a => h.report x.1 x.2 (i k) a)
  · simp only [f,shortTerm,ite_eq_right hi,integral_zero]
    exact ⟨integrable_const _,le_rfl⟩

theorem short_point (h : Trim T U e L) (p : Part)
    (hc : 0 < c) (hB : 1 ≤ B)
    (hS : ∀ u, Controlled ν c B (T.signal u))
    (hV : ∀ i b a, Controlled ν c B (T.velocity i b a))
    (hz : T.pos T.root = 0) (hL : 1 ≤ L) :
    (∫ σ, |Grid.root ν L p T σ - Grid.root ν L p U σ| ∂ν.toMeasure) ≤
      4096 * L ^ 3 * (totalCost J 2 (shortTerm T U e ν L c B 2) +
        totalCost J 3 (shortTerm T U e ν L c B 3)) := by
  have hT := table_integrable hc hB hS hV
  have hU := table_integrable hc hB (h.retain_signal hS) (h.retain_velocity hV)
  obtain ⟨hi,hi'⟩ := h.short_integral hc hB hS hV 2
  obtain ⟨hj,hj'⟩ := h.short_integral hc hB hS hV 3
  have hp : 0 ≤ L := zero_le_one.trans hL
  have hd := ((hT.strain L p).sub
    ((preserving_restrict ν e).integrable_comp_of_integrable (hU.strain L p))).abs
  refine (root_dist e hT hU L L p).trans ?_
  refine (integral_mono hd ((hi.add hj).const_mul (4096 * L ^ 3)) ?_).trans ?_
  · intro x
    simp only [Pi.sub_apply,Pi.add_apply,Function.comp_apply,Grid.strain]
    rw [add_sub_add_comm,mul_add]
    exact (abs_add_le _ _).trans
      (add_le_add (h.short_le ν p hz hL _ _ 2) (h.short_le ν p hz hL _ _ 3))
  · simp only [Pi.add_apply]
    rw [integral_const_mul,integral_add hi hj]
    exact mul_le_mul_of_nonneg_left (add_le_add hi' hj') (by positivity)

end Trim

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root
end
