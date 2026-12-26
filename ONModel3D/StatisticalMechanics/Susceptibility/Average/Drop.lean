module

public import ONModel3D.StatisticalMechanics.Susceptibility.Average.Step

/-! The one-step differential estimate from the loss of the field reading.
All terms keep the partition function, so the ratio telescopes exactly. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Average

open QuantumFieldTheory.SpinField.NonGaussian.Bridge
open Sector
open Transfer

namespace Transfer

variable {V : Type} [DecidableEq V]

theorem hold_weight {q : V → ℝ} (hq : 0 ≤ q) (x : V) {c : ℝ} (F G : Reading V)
    (h : ∀ t ∈ Set.Icc 0 (q x), c * F (Function.update q x t) ≤ G (Function.update q x t)) :
    c * hold x F q ≤ hold x G q := by
  rw [hold_apply, hold_apply, ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_mono_on (hq x)
    (((F.continuous.comp (continuous_section q x)).const_mul c).intervalIntegrable _ _)
    ((G.continuous.comp (continuous_section q x)).intervalIntegrable _ _) h

end Transfer

namespace Rotor

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] (R : Rotor V E)
  {q : V → ℝ} {C : ℝ}

/-- Local loss of the field reading after a single weakening, the logarithmic
derivative of the ratio in disorder/average.md (5). -/
def Drop (C : ℝ) : Prop :=
  ∀ x q, 0 ≤ q → q ≤ 1 → ∀ t ∈ Set.Icc 0 (q x),
    R.B q - R.B (Function.update q x t) ≤ C * (R.weaken q).moment x 2

omit [DecidableEq V] in
theorem fieldPair_gap (y : V) (q : V → ℝ) :
    (R.fieldPair + R.shortfall) y q = R.B q * R.M y q := by
  rw [Pi.add_apply, ContinuousMap.add_apply, fieldPair_apply]
  exact add_sub_cancel _ _

theorem propagate_of_drop (h : R.Drop C) : R.Propagates C := by
  intro x q hq h1
  let b := R.B q - C * (R.weaken q).moment x 2
  have hb (t : ℝ) (ht : t ∈ Set.Icc 0 (q x)) : b ≤ R.B (Function.update q x t) :=
    sub_le_comm.mp (h x q hq h1 t ht)
  have hz : b * hold x R.vacuumMap q ≤ hold x R.fieldSource q := by
    refine hold_weight hq x _ _ fun t ht => ?_
    rw [fieldSource_apply]
    exact mul_le_mul_of_nonneg_right (hb t ht) (R.Z_pos _).le
  have hm : b * Transfer.step R.base R.sourceMap x q ≤
      Transfer.step R.base (R.fieldPair + R.shortfall) x q := by
    rw [step_eval, step_eval, Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ => ?_
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left (hold_weight hq x _ _ ?_) (R.base.jump_nonneg _ _)
    intro t ht
    rw [fieldPair_gap]
    exact mul_le_mul_of_nonneg_right (hb t ht) (R.M_nonneg _ _)
  have h2 : b * R.M x q ≤ R.fieldPair x q + Transfer.step R.base R.shortfall x q := by
    rw [single_step R hq, field_step R hq, mul_add, mul_left_comm b, add_assoc]
    rw [map_add, Pi.add_apply, ContinuousMap.add_apply] at hm
    exact add_le_add (mul_le_mul_of_nonneg_left hz (div_nonneg (R.field x) zero_le_two)) hm
  rw [fieldPair_apply] at h2
  unfold gap
  unfold b at h2
  linarith only [h2]

end Rotor

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Average
end
