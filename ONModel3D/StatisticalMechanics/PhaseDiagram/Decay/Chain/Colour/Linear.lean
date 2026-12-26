module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Colour.Signal

/-! Linearity of the limiting contraction identity in the first magnetic colour
and in the vector or matrix carried by any target window. -/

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
  {L : ℕ} {φ ψ : Space → ℝ} {v : Fin N → ℂ}

/-- Linearity of the random variable passes through the expectation and the limit. -/
theorem signal_linear {E : Type} [Add E] [SMul ℂ E] (v : E → Fin N → ℂ)
    (W : E → List (Paint N))
    (ha : ∀ r s R σ, signal i j ν L R (v (r+s)) φ (W (r+s)) σ =
      signal i j ν L R (v r) φ (W r) σ + signal i j ν L R (v s) φ (W s) σ)
    (hs : ∀ (z : ℂ) r R σ, signal i j ν L R (v (z • r)) φ (W (z • r)) σ =
      z * signal i j ν L R (v r) φ (W r) σ) :
    Linear (fun r => Solved i j ν L (v r) φ (W r)) := by
  have hi (r : E) (R : ℕ) : Integrable (signal i j ν L R (v r) φ (W r)) ν.toMeasure :=
    continuous_signal.integrable_of_hasCompactSupport (.of_compactSpace _)
  constructor
  · intro r s hr ht
    have h := (solved_iff.mp hr).add (solved_iff.mp ht)
    rw [zero_add] at h
    refine solved_iff.mpr (h.congr fun R => ?_)
    simp only [ha]
    rw [integral_add (hi r R) (hi s R)]
  · intro z r hr
    have h := (solved_iff.mp hr).const_mul z
    rw [mul_zero] at h
    refine solved_iff.mpr (h.congr fun R => ?_)
    simp only [hs,integral_const_mul]

theorem first_linear (W : List (Paint N)) : Linear (fun u => Solved i j ν L u φ W) := by
  refine signal_linear id (fun _ => W) ?_ ?_
  · intro r s R σ
    simp only [id,signal,painted_cons,leg_add,total_add]
    ring
  · intro z r R σ
    simp only [id,signal,painted_cons,Selector.Colour.value_smul,total_smul]
    ring

theorem leg_linear (A B : List (Paint N)) :
    Linear (fun u => Solved i j ν L v φ (A ++ Paint.leg u ψ :: B)) := by
  refine signal_linear (fun _ => v) (fun u => A ++ Paint.leg u ψ :: B) ?_ ?_
  · intro r s R σ
    simp only [signal_middle,leg_add,action_leg_add]
    ring
  · intro z r R σ
    simp only [signal_middle,Selector.Colour.value_smul,action_leg_smul]
    ring

theorem tensor_linear (A B : List (Paint N)) :
    Linear (fun T => Solved i j ν L v φ (A ++ Paint.tensor T ψ :: B)) := by
  refine signal_linear (fun _ => v) (fun T => A ++ Paint.tensor T ψ :: B) ?_ ?_
  · intro r s R σ
    simp only [signal_middle,tensor_add,action_tensor_add]
    ring
  · intro z r R σ
    simp only [signal_middle,tensor_smul,action_tensor_smul]
    ring


end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Mixed
end
