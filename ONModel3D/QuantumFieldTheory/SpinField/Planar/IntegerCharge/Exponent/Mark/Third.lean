module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Mark.Law
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Mark.Move
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Mark.Odd
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Mark.Price

/-! Read the three occupation times on the path reaching the specified
negative leg. Each labelled choice of its positive endpoint contributes
at most the sum over the six orders of the marks. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Mark

open NonGaussian NonGaussian.Bridge MeasureTheory Filter
open StatisticalMechanics.PhaseDiagram.XY (evaluation fourier)
open Bridge.Occupation (time time_bound time_measurable)

variable {I : Type}

private theorem integrable_times (f : Fin 3 → I) (μ : Measure (History I)) [IsFiniteMeasure μ] :
    Integrable (fun s => ∏ i, time (f i) s) μ := by
  have hm := Finset.measurable_prod Finset.univ (f := fun i => time (f i))
    (fun i _ => time_measurable _)
  refine (integrable_const (1:ℝ)).mono' hm.aestronglyMeasurable (Eventually.of_forall fun s => ?_)
  rw [Real.norm_of_nonneg (Finset.prod_nonneg fun i _ => (time_bound (f i) s).1)]
  exact Finset.prod_le_one₀ (fun i _ => (time_bound (f i) s).1) (fun i _ => (time_bound (f i) s).2)

variable {E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    (g : Bridge.Graph I E) (x t u v : I) (f : Fin 3 → I) {B : ℝ}

private theorem single_third (hb : ∀ σ : Equiv.Perm (Fin 3),
    fourier g.charge g.coupling (triple x t u v (f (σ 0)) (f (σ 1)) (f (σ 2))) ≤ B) :
    (∫ s, ∏ i, time (f i) s ∂single g x t u v) ≤ 6*B :=
  (move g x t u v f (price_continuous g x v f) (fun q _ _ => price_nonneg g x v f q)
    (fun q hq _ => odd g x v f q hq)).trans (price_bound g x t u v f hb)

theorem third (hb : ∀ σ : Equiv.Perm (Fin 3),
    fourier g.charge g.coupling (triple x t u v (f (σ 0)) (f (σ 1)) (f (σ 2))) ≤ B) :
    (∫ s, ∏ i, time (f i) s ∂paired g x t u v) ≤ 12*B := by
  have hb' (σ : Equiv.Perm (Fin 3)) :
      fourier g.charge g.coupling (triple t x u v (f (σ 0)) (f (σ 1)) (f (σ 2))) ≤ B := by
    simpa only [triple, mul_comm (evaluation x) (evaluation t)] using hb σ
  rw [paired, integral_add_measure (integrable_times f _) (integrable_times f _)]
  exact (add_le_add (single_third g x t u v f hb) (single_third g t x u v f hb')).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Mark
