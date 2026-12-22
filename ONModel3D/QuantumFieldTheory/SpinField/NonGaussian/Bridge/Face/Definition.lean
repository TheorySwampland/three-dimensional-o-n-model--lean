module

public import ONModel3D.StatisticalMechanics.CenterPlane.Observed
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Magnetization
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.Probability.Moments.Variance

/-! The observation in `continuity/predict-ward.md` (1) consists of the
actual spins on the finite set. The predicted coordinate has no factor
of √2. The two coordinates can be summed to recover the dot-product unit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Face

open Filter MeasureTheory StatisticalMechanics.CenterPlane

def signal (i : Fin 2) (x : Site) (σ : SpinConfiguration 2) : ℝ := (σ x).val i

theorem continuous_signal (i : Fin 2) (x : Site) : Continuous (signal i x) :=
  (EuclideanSpace.proj i).continuous.comp (StatisticalMechanics.PhaseDiagram.continuous_spin 2 x)

variable (ν : ProbabilityMeasure (SpinConfiguration 2)) (S : Finset Site) (i : Fin 2)

def prediction (x : Site) : SpinConfiguration 2 → ℝ :=
  ν.toMeasure[signal i x | observed 2 (S : Set Site)]

def overlap (x y : Site) : ℝ :=
  ∫ σ, prediction ν S i x σ * prediction ν S i y σ ∂ν.toMeasure

theorem signal_memLp (x : Site) : MemLp (signal i x) 2 ν.toMeasure :=
  (continuous_signal i x).memLp_of_hasCompactSupport (.of_compactSpace _)

theorem prediction_memLp (x : Site) : MemLp (prediction ν S i x) 2 ν.toMeasure :=
  MemLp.condExp (by norm_num) (signal_memLp ν i x)

theorem prediction_measurable (x : Site) :
    Measurable[observed 2 (S : Set Site)] (prediction ν S i x) :=
  stronglyMeasurable_condExp.measurable

theorem prediction_depends (x : Site) :
    DependsOn (prediction ν S i x) (S : Set Site) :=
  dependsOn_of_observed (prediction_measurable ν S i x)

theorem overlap_comm (x y : Site) : overlap ν S i x y = overlap ν S i y x := by
  simp only [overlap,mul_comm]

theorem overlap_eq (x y : Site) :
    overlap ν S i x y = ∫ σ, prediction ν S i x σ * signal i y σ ∂ν.toMeasure := by
  have he := condExp_mul_of_stronglyMeasurable_left
    (prediction_measurable ν S i x).stronglyMeasurable
    ((prediction_memLp ν S i x).integrable_mul (signal_memLp ν i y))
    ((continuous_signal i y).integrable_of_hasCompactSupport (.of_compactSpace _))
  exact (integral_congr_ae he).symm.trans (integral_condExp (observed_le 2 _))

theorem overlap_self (x : Site) :
    overlap ν S i x x = ∫ σ, (prediction ν S i x σ)^2 ∂ν.toMeasure := by
  simp only [overlap,sq]

theorem overlap_self_nonneg (x : Site) : 0 ≤ overlap ν S i x x := by
  rw [overlap_self]
  exact integral_nonneg fun _ => sq_nonneg _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Face
end
