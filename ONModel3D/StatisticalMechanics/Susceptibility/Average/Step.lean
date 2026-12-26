module

public import ONModel3D.StatisticalMechanics.Susceptibility.Average.Propagation

/-! Bridge recursions for one and two field legs. Subtracting them gives
the differentiated path propagation of disorder/average.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Average

open QuantumFieldTheory.SpinField.NonGaussian.Bridge
open Transfer

namespace Rotor

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] (R : Rotor V E)
  {q : V → ℝ}

def vacuumMap : Reading V := ⟨R.Z, R.continuous_Z⟩

def sourceMap (x : V) : Reading V := ⟨R.M x, R.continuous_M x⟩

def pairMap (y x : V) : Reading V := ⟨R.P x y, R.continuous_P x y⟩

theorem single_step (hq : 0 ≤ q) (x : V) :
    R.M x q = R.f x / 2 * hold x R.vacuumMap q + Transfer.step R.base R.sourceMap x q := by
  have h := source_step R.graph _ (extend_nonneg hq) (some x) none
  rw [ite_eq_right (by simp), zero_add, R.jump_split] at h
  simp only [← extend_update, response_ghost] at h
  rw [step_eval]
  exact h

theorem double_step (hq : 0 ≤ q) (x y : V) :
    R.P x y q = R.f x / 2 * hold x (R.sourceMap y) q +
      Transfer.step R.base (R.pairMap y) x q := by
  have h := pairSource_step R.graph _ (extend_nonneg hq) (some x) (some y) none
  rw [ite_eq_right (by simp), zero_add, R.jump_split] at h
  simp only [← extend_update, pair_ghost, intervalIntegral.integral_div, ← mul_div_assoc,
    ← Finset.sum_div, ← add_div] at h
  rw [step_eval]
  exact (div_left_inj₀ (by norm_num : (2:ℝ) ≠ 0)).mp h

/-- All possible locations of the second leg, weighted by its field. -/
def fieldPair : V → Reading V := ∑ y, R.f y • R.pairMap y

def fieldSource : Reading V := ∑ y, R.f y • R.sourceMap y

omit [DecidableEq V] in
theorem fieldPair_apply (x : V) (q : V → ℝ) :
    R.fieldPair x q = ∑ y, R.f y * R.P x y q := by
  simp only [fieldPair, Finset.sum_apply, Pi.smul_apply, ContinuousMap.sum_apply,
    ContinuousMap.smul_apply, smul_eq_mul, pairMap, ContinuousMap.coe_mk]

omit [DecidableEq V] in
theorem fieldSource_apply (q : V → ℝ) : R.fieldSource q = R.B q * R.Z q := by
  simp only [B_mul, fieldSource, ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul,
    sourceMap, ContinuousMap.coe_mk]

theorem field_step (hq : 0 ≤ q) (x : V) :
    R.fieldPair x q = R.f x / 2 * hold x R.fieldSource q +
      Transfer.step R.base R.fieldPair x q := by
  rw [fieldPair_apply]
  simp only [R.double_step hq x, fieldSource, fieldPair, map_sum, map_smul,
    Finset.sum_apply, Pi.smul_apply, ContinuousMap.sum_apply, ContinuousMap.smul_apply,
    smul_eq_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  exact congrArg (· + _) (Finset.sum_congr rfl fun _ _ => by ring)

end Rotor

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Average
end
