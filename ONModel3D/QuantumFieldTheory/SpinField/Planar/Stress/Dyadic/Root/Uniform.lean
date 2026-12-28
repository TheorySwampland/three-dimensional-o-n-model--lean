module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.ChangeBound

/-! One measurable majorant for all changes of long tuples. The
average over the height parameters is taken only once. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root

open MeasureTheory QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin

open Posterior

namespace Trim

variable {I J Ω : Type} [Fintype I] [Fintype J] [MeasurableSpace Ω]
    {π : Measure Ω} [IsProbabilityMeasure π] {T : Ω → Grid.Table I} {U : Ω → Grid.Table J}
    {ν : Grid.Law} {e : J ↪ I} {n : ℕ} {M L R E c B : ℝ}

theorem MeanChange.uniform (h : MeanChange π T U e ν L n E)
    (hT : Grid.MeasurablePlan M T) (hU : Grid.MeasurablePlan R U)
    (hc : 0 < c) (hB : 1 ≤ B)
    (hS : ∀ ω u, Controlled ν c B ((T ω).signal u))
    (hV : ∀ ω i b a, Controlled ν c B ((T ω).velocity i b a))
    (he : ∀ ω i a, (U ω).signal (i,a) = (T ω).signal (e i,a))
    (hv : ∀ ω i b a, (U ω).velocity i b a = (T ω).velocity (e i) b a) :
    ∃ g : Ω → ℝ, Integrable g π ∧ (∫ ω, g ω ∂π) ≤
      (n.factorial * Chain.tupleCount I n + (2:ℝ) * n.factorial * Chain.tupleCount J n) *
        meanPrice I J c B E ∧
      ∀ ω, 0 ≤ g ω ∧ Chain.LongChange (T ω) (U ω) e ν L n (g ω) := by
  have hS' (ω u) : Controlled ν c B ((U ω).signal u) := by
    rcases u with ⟨i,a⟩
    rw [he]
    exact hS _ _
  have hV' (ω i b a) : Controlled ν c B ((U ω).velocity i b a) := by
    rw [hv]
    exact hV _ _ _ _
  let P (i : Fin n → I) (ω : Ω) :=
    Function.Injective i ∧ ¬Chain.close (T ω) L n i ∧ ∃ t, i t ∉ Set.range e
  let Q (j : Fin n → J) (ω : Ω) := Function.Injective j ∧ ¬Chain.close (U ω) L n j
  have hx : Grid.dimension I ≤ Grid.dimension I + Grid.dimension J :=
    le_add_of_nonneg_right (Grid.dimension_pos _).le
  have hy : Grid.dimension J ≤ Grid.dimension I + Grid.dimension J :=
    le_add_of_nonneg_left (Grid.dimension_pos _).le
  have hE := meanPrice_nonneg I J E hc hB
  have hf (i : Fin n → I) (b : Fin n → Axis) :
      Charge π (P i) (fun ω => absolute (T ω) ν i b) (meanPrice I J c B E) := by
    by_cases hi : ∃ ω, P i ω
    · obtain ⟨ω,ht,ha,hr⟩ := hi
      exact (h.added i ⟨ht,ω,ha⟩ hr).charge hT hc hB hS hV hx b
    exact Charge.of_empty hi hE
  have hg (j : Fin n → J) (b : Fin n → Axis) :
      Charge π (Q j) (fun ω => drift (T ω) (U ω) e ν j b) (2 * meanPrice I J c B E) := by
    by_cases hj : ∃ ω, Q j ω
    · obtain ⟨ω,hi,hl⟩ := hj
      rcases h.retained j ⟨hi,ω,hl⟩ with hd | ⟨hl,hr⟩
      · exact (charge_drift hT hU hc hB hS hV hS' hV' he j b (hd b)).mono
          (le_mul_of_one_le_left hE one_le_two)
      · refine Charge.pair (hl.charge hT hc hB hS hV hx b)
          (hr.charge hU hc hB hS' hV' hy b) ?_
        exact fun ξ => drift_le e (table_integrable hc hB (hS ξ) (hV ξ))
          (table_integrable hc hB (hS' ξ) (hV' ξ)) j b
    exact Charge.of_empty hj (mul_nonneg zero_le_two hE)
  obtain ⟨f,hi,hf',ha⟩ := Charge.collect hf
  obtain ⟨g,hj,hg',hb⟩ := Charge.collect hg
  refine ⟨f + g,hi.add hj,?_,fun ω => ⟨add_nonneg (ha ω).1 (hb ω).1,?_,?_⟩⟩
  · rw [integral_add' hi hj]
    exact (add_le_add hf' hg').trans_eq (by ring)
  · intro i ht hl hr b
    exact ((ha ω).2 i ⟨ht,hl,hr⟩ b).trans (le_add_of_nonneg_right (hb ω).1)
  · intro j ht hl b
    exact ((hb ω).2 j ⟨ht,hl⟩ b).trans (le_add_of_nonneg_left (ha ω).1)

end Trim

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root
end
