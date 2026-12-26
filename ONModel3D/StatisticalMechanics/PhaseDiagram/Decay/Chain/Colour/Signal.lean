module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Colour.Action

/-! The contraction error as a random variable. The sum over all target
positions satisfies the product rule for appending two words. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Mixed

open Filter MeasureTheory
open Tensor (point corner)
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open Selector
open Selector.Circle (skew skew_bounds look)
open QFTInfra.LatticeMaximalCorrelation (Normal)
open scoped Topology ComplexConjugate

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {L R : ℕ} {φ : Space → ℝ} {v u : Fin N → ℂ} {W : List (Paint N)}

def evaluate (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (L R : ℕ)
    (T : List (ℂ × List (Paint N))) (σ : SpinConfiguration N) :=
  (T.map fun t => t.1 * painted i j ν L R t.2 σ).sum

def total (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (L R : ℕ)
    (v : Fin N → ℂ) (φ : Space → ℝ) (W : List (Paint N)) :=
  evaluate i j ν L R (pullings (coefficient i j ν R) v φ W)

def signal (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (L R : ℕ)
    (v : Fin N → ℂ) (φ : Space → ℝ) (W : List (Paint N)) (σ : SpinConfiguration N) :=
  painted i j ν L R (.leg v φ :: W) σ - total i j ν L R v φ W σ

theorem continuous_evaluate (T : List (ℂ × List (Paint N))) : Continuous (evaluate i j ν L R T) := by
  induction T with
  | nil => exact continuous_const
  | cons t T ih =>
    change Continuous (fun σ => t.1 * painted i j ν L R t.2 σ + evaluate i j ν L R T σ)
    exact (continuous_const.mul (continuous_painted _)).add ih

theorem continuous_signal : Continuous (signal i j ν L R v φ W) :=
  (continuous_painted _).sub (continuous_evaluate _)

theorem integral_evaluate (T : List (ℂ × List (Paint N))) :
    (∫ σ, evaluate i j ν L R T σ ∂ν.toMeasure) =
      (T.map fun t => t.1 * paint i j ν L R t.2).sum := by
  induction T with
  | nil => simp [evaluate]
  | cons t T ih =>
    change (∫ σ, t.1 * painted i j ν L R t.2 σ + evaluate i j ν L R T σ ∂ν.toMeasure) = _
    rw [integral_add,integral_const_mul,ih,List.map_cons,List.sum_cons]
    · rfl
    · exact (continuous_const.mul (continuous_painted _)).integrable_of_hasCompactSupport (.of_compactSpace _)
    · exact (continuous_evaluate _).integrable_of_hasCompactSupport (.of_compactSpace _)

theorem total_cons (d : Paint N) (W : List (Paint N)) (σ : SpinConfiguration N) :
    total i j ν L R v φ (d :: W) σ =
      action i j ν L R v φ d σ * painted i j ν L R W σ +
        d.value i j ν L R σ * total i j ν L R v φ W σ := by
  simp only [total,evaluate,pullings,List.map_cons,List.sum_cons,List.map_map,Function.comp_def,
    painted_append,painted_cons,action,mul_assoc]
  rw [← List.sum_map_mul_left]
  exact congrArg _ (congrArg List.sum (List.map_congr_left fun _ _ => by ring))

theorem total_append (A B : List (Paint N)) (σ : SpinConfiguration N) :
    total i j ν L R v φ (A ++ B) σ =
      total i j ν L R v φ A σ * painted i j ν L R B σ +
        painted i j ν L R A σ * total i j ν L R v φ B σ := by
  induction A with
  | nil => simp [total,evaluate,pullings,painted]
  | cons d A ih =>
    rw [List.cons_append,total_cons,total_cons,painted_cons,painted_append,ih]
    ring

theorem total_add (W : List (Paint N)) (σ : SpinConfiguration N) :
    total i j ν L R (v+u) φ W σ =
      total i j ν L R v φ W σ + total i j ν L R u φ W σ := by
  induction W with
  | nil => simp [total,evaluate,pullings]
  | cons d W ih =>
    rw [total_cons,total_cons,total_cons,action_add,ih]
    ring

theorem total_smul (z : ℂ) (W : List (Paint N)) (σ : SpinConfiguration N) :
    total i j ν L R (z • v) φ W σ = z * total i j ν L R v φ W σ := by
  induction W with
  | nil => simp [total,evaluate,pullings]
  | cons d W ih =>
    rw [total_cons,total_cons,action_smul,ih]
    ring

theorem signal_middle (A B : List (Paint N)) (d : Paint N) (σ : SpinConfiguration N) :
    signal i j ν L R v φ (A ++ d :: B) σ =
      d.value i j ν L R σ * signal i j ν L R v φ (A ++ B) σ -
        action i j ν L R v φ d σ * painted i j ν L R (A ++ B) σ := by
  simp only [signal,painted_cons,painted_append,total_append,total_cons]
  ring

theorem solved_iff :
    Solved i j ν L v φ W ↔
      Tendsto (fun R => ∫ σ, signal i j ν L R v φ W σ ∂ν.toMeasure) atTop (𝓝 0) := by
  have he (R : ℕ) : (∫ σ, signal i j ν L R v φ W σ ∂ν.toMeasure) =
      paint i j ν L R (.leg v φ :: W) -
        ((pullings (coefficient i j ν R) v φ W).map fun t => t.1 * paint i j ν L R t.2).sum := by
    simp only [signal,total]
    rw [integral_sub,integral_evaluate]
    · rfl
    · exact (continuous_painted _).integrable_of_hasCompactSupport (.of_compactSpace _)
    · exact (continuous_evaluate _).integrable_of_hasCompactSupport (.of_compactSpace _)
  simp only [he,Solved]


end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Mixed
end
