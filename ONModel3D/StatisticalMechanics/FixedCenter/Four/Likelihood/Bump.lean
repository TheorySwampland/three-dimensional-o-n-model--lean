module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Likelihood.Scalar

/-! Increasing a single terminal strength at the chosen scale costs at
most one in the unshifted angular action. No other strength is bounded. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Likelihood

open Finset MeasureTheory PhaseDiagram Four.Stream
open Leaf (Side corner)
open Five.Angular (Flow)
open scoped Classical

variable {N : ℕ+} {V E : Type} {m : ℕ} {Δ b C K R d : ℝ}

variable {i : Side E} {k k' : Side E → ℝ} {c c' : Side E × Fin m → ℝ}

theorem cos_le (z : Circle) : XY.re z ≤ 1 :=
  (Complex.re_le_norm (z:ℂ)).trans_eq (Circle.norm_coe z)

theorem increase_le (hC : 0 ≤ C) (hk : 0 ≤ k) (hi : k i ≤ 2*C) (z : Circle) :
    bump k i (speed C) i * XY.re z - k i * XY.re z ≤ 1 := by
  have hp : 1 ≤ Real.exp (speed C) := Real.one_le_exp (by unfold speed; positivity)
  have hd : 0 ≤ k i * Real.exp (speed C) - k i :=
    sub_nonneg.mpr (le_mul_of_one_le_right (hk i) hp)
  rw [bump_apply, ← sub_mul]
  exact (mul_le_of_le_one_right hd (cos_le z)).trans (speed_le hC (hk i) hi)

variable [Fintype E]

theorem angular_bump (q : Chain.Bond E m → XY.Charge V) (hC : 0 ≤ C)
    (hk : 0 ≤ k) (hi : k i ≤ 2*C) (c : Side E × Fin m → ℝ) (x : V → Circle) :
    XY.angleWeight q (Chain.strength (bump k i (speed C)) c) 1 x ≤
      Real.exp 1 * XY.angleWeight q (Chain.strength k c) 1 x := by
  rw [XY.angleWeight, XY.angleWeight, ← Real.exp_add, Real.exp_le_exp, ← sub_le_iff_le_add,
    ← sum_sub_distrib, sum_eq_single_of_mem (.inl i) (mem_univ _)]
  · exact increase_le hC hk hi _
  · rintro (j | a) _ ha
    · have hj : j ≠ i := fun h => ha (congrArg Sum.inl h)
      simp [Chain.strength, bump_other hj]
    · simp [Chain.strength]

variable [Fintype V]

theorem partition_bump (u v : E → V) (hC : 0 ≤ C) (hk : 0 ≤ k) (hi : k i ≤ 2*C)
    (hc : 0 ≤ c) :
    Chain.partition u v (bump k i (speed C)) c 0 ≤ 3 * Chain.partition u v k c 0 := by
  have hu : Chain.Z u v (bump k i (speed C)) c 0 ≤ Real.exp 1 * Chain.Z u v k c 0 := by
    rw [Chain.Z_zero, Chain.Z_zero, XY.partition, XY.partition, ← integral_const_mul]
    refine integral_mono ((XY.continuous_angleWeight _ _ _).integrable_of_hasCompactSupport
      (.of_compactSpace _)) (((XY.continuous_angleWeight _ _ _).integrable_of_hasCompactSupport
        (.of_compactSpace _)).const_mul _) (angular_bump _ hC hk hi c)
  rw [Chain.partition, Chain.partition, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right
    (hu.trans (mul_le_mul_of_nonneg_right Real.exp_one_lt_three.le
      (Chain.Z_pos u v hk hc 0).le)) (Chain.divisor_pos hc).le

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Likelihood
end
