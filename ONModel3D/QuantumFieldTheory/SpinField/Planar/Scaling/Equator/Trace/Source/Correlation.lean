module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Sample

/-! The shear measurement as a finite array of mixed spin correlations.
The array includes one cell volume and is traceless before any limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source

open Critical Collision Difference MeasureTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticePoint)
open StatisticalMechanics (continuous_shift)

variable (ν : State) (S : LatticeFamily) (z : Spacing → Spacing) (a : Spacing)
    (w : Word) (T : Sensor)

def value (i j : Fin 3) (x : Site) (σ : SpinConfiguration 2) :=
  w.sample S z a σ * a.val ^ 3 * T.localValue ν x σ i j

def correlation : Tensor := fun i j x => ∫ σ, value ν S z a w T i j x σ ∂ν.toMeasure

theorem symmetric (x : Site) (i j : Fin 3) :
    correlation ν S z a w T i j x = correlation ν S z a w T j i x := by
  simp only [correlation, value, T.symmetric_local ν x _ i j]

variable {S}

theorem integrable_value (hS : IsRawField S) (i j : Fin 3) (x : Site) :
    Integrable (value ν S z a w T i j x) ν.toMeasure := by
  have hm : Continuous (w.sample S z a) :=
    continuous_finsetProd _ fun _ _ =>
      continuous_const.mul ((continuous_eval_const _).comp (hS.continuous a))
  have ht : Continuous (fun σ => T.localValue ν x σ i j) :=
    ((T.value i j).continuous.comp (continuous_shift x)).sub continuous_const
  exact ((hm.mul continuous_const).mul ht).integrable_of_hasCompactSupport (.of_compactSpace _)

theorem traceless (hS : IsRawField S) (x : Site) :
    trace (correlation ν S z a w T) x = 0 := by
  simp only [trace, correlation]
  rw [← integral_finsetSum _ (fun i _ => integrable_value ν z a w T hS i i x)]
  simp only [value, ← Finset.mul_sum, T.traceless_local, mul_zero, integral_zero]

theorem diagonal (hS : IsRawField S) :
    T.diagonal ν S z a w =
      ∑ x ∈ T.sites, w.move.weight (latticePoint a.val x) *
        correlation ν S z a w T 0 0 x := by
  simp only [correlation, ← integral_const_mul]
  rw [← integral_finsetSum _ (fun x _ =>
    (integrable_value ν z a w T hS 0 0 x).const_mul (w.move.weight (latticePoint a.val x)))]
  refine integral_congr_ae (ae_of_all _ fun σ => ?_)
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by dsimp only [value]; ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source
end
