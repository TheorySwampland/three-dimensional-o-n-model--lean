module

public import ONModel3D.StatisticalMechanics.Cylinder.Characteristic.Dual
public import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Tactic

/-! Lévy convergence on the product of real readings via a Euclidean linear identification. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Characteristic

open Finset MeasureTheory Filter
open Mehler (Label)
open Reading (Pair Full)
open scoped Topology Matrix InnerProductSpace BoundedContinuousFunction

variable {N : ℕ+} {S : Finset Label} {ρ : ℝ} {r R : ℕ}

abbrev Coordinate (N : ℕ+) (S : Finset Label) :=
  EuclideanSpace ℝ (Fin (Module.finrank ℝ (Full N S)))

def coordinates (N : ℕ+) (S : Finset Label) : Full N S ≃L[ℝ] Coordinate N S :=
  ContinuousLinearEquiv.ofFinrankEq finrank_euclideanSpace_fin.symm

theorem push_back (μ : ProbabilityMeasure (Full N S)) :
    (μ.map (coordinates N S)).map (coordinates N S).symm = μ := by
  have := Reading.borel_full N S
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
    Measure.map_map (coordinates N S).symm.continuous.measurable
      (coordinates N S).continuous.measurable,
    show (coordinates N S).symm ∘ coordinates N S = id from
      funext (coordinates N S).symm_apply_apply, Measure.map_id]

theorem push_test (t : Coordinate N S) :
    ∃ c : Full N S, ∀ μ : ProbabilityMeasure (Full N S),
      charFun (μ.map (coordinates N S)) t = ∫ z, test c z ∂μ := by
  have := Reading.borel_full N S
  obtain ⟨c, hc⟩ := covers ((innerSL ℝ t).comp (coordinates N S).toContinuousLinearMap)
  refine ⟨c, fun μ => ?_⟩
  rw [charFun_apply, ProbabilityMeasure.toMeasure_map, integral_map
    (coordinates N S).continuous.measurable.aemeasurable (by fun_prop)]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  have hz : pairing c z = ⟪t, coordinates N S z⟫_ℝ := hc z
  rw [test, hz, real_inner_comm]

attribute [local instance] Reading.borel_full

theorem weak {α : Type*} {l : Filter α} [l.IsCountablyGenerated]
    {μ : α → ProbabilityMeasure (Full N S)} {ν : ProbabilityMeasure (Full N S)}
    (h : ∀ c : Full N S, Tendsto (fun i => ∫ z, test c z ∂(μ i).toMeasure) l
      (𝓝 (∫ z, test c z ∂ν.toMeasure))) :
    Tendsto μ l (𝓝 ν) := by
  have he : Tendsto (fun i => (μ i).map (coordinates N S)) l
      (𝓝 (ν.map (coordinates N S))) := by
    refine tendsto_iff_seq_tendsto.mpr fun x hx =>
      ProbabilityMeasure.tendsto_of_tendsto_charFun fun t => ?_
    obtain ⟨c, hc⟩ := push_test t
    simp only [Function.comp_apply, hc]
    exact (h c).comp hx
  have hh := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ he
    (coordinates N S).symm.continuous
  simpa only [push_back] using hh

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Characteristic
end
