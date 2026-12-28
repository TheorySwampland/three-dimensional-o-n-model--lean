module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Change

/-! The same integrated bound covers direct cancellation and separated
records. All comparisons use the original Gaussian noise coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root

open MeasureTheory QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin

open Posterior ProbabilityTheory

namespace Trim

variable {I J Ω : Type} [Fintype I] [Fintype J] [MeasurableSpace Ω]
    {π : Measure Ω} [IsProbabilityMeasure π] {T : Ω → Grid.Table I} {U : Ω → Grid.Table J}
    {ν : Grid.Law} {e : J ↪ I} {n : ℕ} {M L E c B : ℝ} {P : Ω → Prop}

def absolute (T : Grid.Table I) (ν : Grid.Law) (i : Fin n → I) (b : Fin n → Axis) : ℝ :=
  ∫ x, |derivative T ν n i b x| ∂ν.toMeasure.prod (Grid.noise I)

def drift (T : Grid.Table I) (U : Grid.Table J) (e : J ↪ I) (ν : Grid.Law)
    (i : Fin n → J) (b : Fin n → Axis) : ℝ :=
  ∫ x, |derivative T ν n (e ∘ i) b x - derivative U ν n i b (restrict e x)|
    ∂ν.toMeasure.prod (Grid.noise I)

theorem drift_le {T : Grid.Table I} {U : Grid.Table J} (e : J ↪ I)
    (hT : IntegrableTable ν T) (hU : IntegrableTable ν U)
    (i : Fin n → J) (b : Fin n → Axis) :
    drift T U e ν i b ≤ absolute T ν (e ∘ i) b + absolute U ν i b := by
  have hx := hT n (e ∘ i) b
  have hy := hU n i b
  have hp := preserving_restrict ν e
  have hz := hp.integrable_comp_of_integrable hy
  have he := integral_map hp.aemeasurable (f := fun x => |derivative U ν n i b x|)
    (by rw [hp.map_eq]; exact hy.abs.aestronglyMeasurable)
  rw [hp.map_eq] at he
  refine (integral_mono (hx.sub hz).abs (hx.abs.add hz.abs) (fun _ => abs_sub _ _)).trans ?_
  rw [integral_add' hx.abs hz.abs]
  exact add_le_add le_rfl he.symm.le

theorem Split.charge {I' J' : Type} [Fintype I'] [Fintype J']
    {i : Fin n → I} (h : Split π T ν i E)
    (hT : Grid.MeasurablePlan M T) (hc : 0 < c) (hB : 1 ≤ B)
    (hS : ∀ ω u, Controlled ν c B ((T ω).signal u))
    (hV : ∀ ω i b a, Controlled ν c B ((T ω).velocity i b a))
    (hD : Grid.dimension I ≤ Grid.dimension I' + Grid.dimension J') (b : Fin n → Axis) :
    Charge π P (fun ω => absolute (T ω) ν i b) (meanPrice I' J' c B E) := by
  obtain ⟨k,hk⟩ := h
  obtain ⟨hi,hb⟩ := price_mean I' J' hc hB
    ((distance_test ν hT i b k).integrable π) (fun _ => distance_nonneg ..)
  refine ⟨_,hi,hb.trans ?_,fun ω => ⟨meanPrice_nonneg _ _ _ hc hB,fun _ => ?_⟩⟩
  · exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hk b))
      (mul_nonneg (Cluster.meanCost_pos hc hB).le (by positivity))
  · refine (Cluster.mean_distance hc hB (hS ω) (hV ω) i b k).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Grid.dimension_pos _).le hD 4) (Cluster.meanCost_pos hc hB).le)
      (Real.sqrt_nonneg _)

theorem charge_drift (hT : Grid.MeasurablePlan M T) (hU : Grid.MeasurablePlan L U)
    (hc : 0 < c) (hB : 1 ≤ B)
    (hS : ∀ ω u, Controlled ν c B ((T ω).signal u))
    (hV : ∀ ω i b a, Controlled ν c B ((T ω).velocity i b a))
    (hS' : ∀ ω u, Controlled ν c B ((U ω).signal u))
    (hV' : ∀ ω i b a, Controlled ν c B ((U ω).velocity i b a))
    (he : ∀ ω i a, (U ω).signal (i,a) = (T ω).signal (e i,a))
    (i : Fin n → J) (b : Fin n → Axis)
    (hv : (∫ ω, variation (T ω) (U ω) e ν i b ∂π) ≤ E) :
    Charge π P (fun ω => drift (T ω) (U ω) e ν i b) (meanPrice I J c B E) := by
  obtain ⟨hi,hb⟩ := price_mean I J hc hB
    ((variation_test ν e hT hU i b).integrable π) (fun _ => integral_nonneg fun _ => tvDist_nonneg)
  refine ⟨_,hi,hb.trans ?_,fun ω => ⟨meanPrice_nonneg _ _ _ hc hB,fun _ => ?_⟩⟩
  · exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hv)
      (mul_nonneg (Cluster.meanCost_pos hc hB).le (by positivity))
  · refine Cluster.mean_gap hc hB (hS ω) (hV ω) (hS' ω) (hV' ω)
      (ρ := ⟨ν.toMeasure.prod (Grid.noise I),inferInstance⟩)
      (MeasurePreserving.id _) (preserving_restrict ν e) (e ∘ i) i b b ?_
    filter_upwards with x k a
    change (T ω).signal (e (i k),a) x.1 + x.2 (e (i k),a) =
      (U ω).signal (i k,a) x.1 + x.2 (e (i k),a)
    rw [he]

end Trim

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root
end
