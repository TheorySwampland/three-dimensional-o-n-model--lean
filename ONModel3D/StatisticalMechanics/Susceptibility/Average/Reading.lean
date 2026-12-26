module

public import ONModel3D.StatisticalMechanics.Susceptibility.Average.Relative

/-! The unnormalized magnetic and same-sign readings on the bridge graph,
with a row decomposition of the differential defect. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Average

open PhaseDiagram
open QuantumFieldTheory.SpinField.NonGaussian.Bridge

namespace Rotor

variable {V E : Type} [Fintype V] [Fintype E] (R : Rotor V E) {q : V → ℝ}

/-- Unnormalized partition function at the table of squared radii. -/
def Z (q : V → ℝ) : ℝ := vacuum R.graph (extend q)

/-- One incoming charge tied to a field leg. -/
def M (x : V) (q : V → ℝ) : ℝ := source R.graph (extend q) (some x) none

/-- Two incoming charges tied to field legs. -/
def P (x y : V) (q : V → ℝ) : ℝ := pairSource R.graph (extend q) (some x) (some y) none

def B (q : V → ℝ) : ℝ := (R.weaken q).total

theorem Z_pos (q : V → ℝ) : 0 < R.Z q := vacuum_pos _ _

theorem M_nonneg (x : V) (q : V → ℝ) : 0 ≤ R.M x q := source_nonneg _ _ _ _

theorem continuous_Z : Continuous R.Z :=
  (continuous_vacuum R.graph).comp continuous_extend

theorem continuous_M (x : V) : Continuous (R.M x) :=
  (continuous_source R.graph (some x) none).comp continuous_extend

theorem continuous_P (x y : V) : Continuous (R.P x y) :=
  (continuous_pairSource R.graph (some x) (some y) none).comp continuous_extend

theorem response_field (x : V) :
    response R.graph (extend q) (some x) none = Real.sqrt (q x) * (R.weaken q).moment x 1 := by
  rw [response, extend_none, extend_some, Real.sqrt_one, mul_one, moment, pow_one]
  exact congrArg _ (R.fourier_relative _ _ _ fun _ => rfl)

theorem response_pair (x y : V) :
    pairResponse R.graph (extend q) (some x) (some y) none =
      Real.sqrt (q x) * Real.sqrt (q y) * (R.weaken q).mixed x y := by
  rw [pairResponse_eq, extend_none, extend_some, extend_some, mul_one]
  refine congrArg _ (R.fourier_relative _ _ _ fun z => ?_)
  change z (some x) * z (some y) / (XY.evaluation none ^ 2) z =
    z (some x) / z none * (z (some y) / z none)
  rw [ContinuousMonoidHom.pow_apply, div_mul_div_comm, sq]
  rfl

theorem M_eq (x : V) (q : V → ℝ) :
    R.M x q = R.Z q * (Real.sqrt (q x) * (R.weaken q).moment x 1) := by
  rw [M, source_eq, response_field]
  rfl

theorem P_eq (x y : V) (q : V → ℝ) :
    R.P x y q = R.Z q * (Real.sqrt (q x) * Real.sqrt (q y) * (R.weaken q).mixed x y) := by
  rw [← response_pair, P, Z, pairResponse, mul_div_cancel₀ _ (vacuum_pos _ _).ne']

theorem B_eq (q : V → ℝ) :
    R.B q = ∑ x, R.f x * response R.graph (extend q) (some x) none := by
  rw [B, total]
  exact Finset.sum_congr rfl fun x _ => by rw [response_field]; exact mul_assoc _ _ _

theorem continuous_B : Continuous R.B := by
  rw [funext (B_eq R)]
  exact continuous_finsetSum _ fun x _ =>
    continuous_const.mul ((continuous_response _ _ _).comp continuous_extend)

theorem B_mul (q : V → ℝ) : R.B q * R.Z q = ∑ x, R.f x * R.M x q := by
  simp only [B_eq, Finset.sum_mul, M, source_eq, Z]
  exact Finset.sum_congr rfl fun x _ => by ring

theorem response_ghost (q : V → ℝ) : source R.graph (extend q) none none = R.Z q := by
  rw [source, extend_none, Real.sqrt_one, one_mul, one_mul, div_self', XY.coefficient_one]
  rfl

theorem pair_ghost (y : V) (q : V → ℝ) :
    pairSource R.graph (extend q) none (some y) none = R.M y q := by
  rw [pairSource, extend_none, Real.sqrt_one, one_mul, mul_one, M, source, extend_none,
    Real.sqrt_one, mul_one, sq, mul_div_mul_left_eq_div]

/-- Unnormalized defect of a single row. -/
def gap (x : V) (q : V → ℝ) : ℝ := R.B q * R.M x q - ∑ y, R.f y * R.P x y q

theorem continuous_gap (x : V) : Continuous (R.gap x) :=
  (R.continuous_B.mul (R.continuous_M x)).sub
    (continuous_finsetSum _ fun y _ => continuous_const.mul (R.continuous_P x y))

theorem loss_gap : ∑ x, R.f x * R.gap x 1 = R.Z 1 * R.loss := by
  simp only [gap, mul_sub, Finset.sum_sub_distrib, loss, sq]
  refine congrArg₂ (· - ·) ?_ ?_
  · simp only [B, M_eq, Pi.one_apply, Real.sqrt_one, one_mul, weaken_one]
    rw [total, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  · simp only [P_eq, Pi.one_apply, Real.sqrt_one, one_mul, weaken_one, second, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

end Rotor

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Average
end
