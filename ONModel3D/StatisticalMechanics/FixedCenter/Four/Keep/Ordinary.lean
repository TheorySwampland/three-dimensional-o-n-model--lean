module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Keep.Definition

/-! The unshifted denominator responds to an absolute change of one
terminal coupling by at most the exponential of that change. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Keep

open Finset MeasureTheory PhaseDiagram Four.Stream
open Leaf (Side)
open Five.Angular (Flow)
open scoped Classical

variable {N : ℕ+} {V E : Type} {m : ℕ} {Δ b C δ : ℝ}

variable [Fintype E] {i : Side E} {k l : Side E → ℝ} {c : Side E × Fin m → ℝ}

theorem angular (q : Chain.Bond E m → XY.Charge V) (c : Side E × Fin m → ℝ)
    (he : ∀ j, j ≠ i → k j = l j) (hd : |k i - l i| ≤ 32) (x : V → Circle) :
    XY.angleWeight q (Chain.strength l c) 1 x ≤
      Real.exp 32 * XY.angleWeight q (Chain.strength k c) 1 x := by
  rw [XY.angleWeight, XY.angleWeight, ← Real.exp_add, Real.exp_le_exp, ← sub_le_iff_le_add,
    ← sum_sub_distrib, sum_eq_single_of_mem (.inl i) (mem_univ _)]
  · rw [← sub_mul]
    have hu (z : Circle) : |XY.re z| ≤ 1 := (Complex.abs_re_le_norm _).trans_eq (Circle.norm_coe z)
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hu _)).trans ((abs_sub_comm _ _).trans_le hd)
  · rintro (j | a) _ hj
    · have hn : j ≠ i := fun h => hj (congrArg Sum.inl h)
      simp [Chain.strength, he j hn]
    · simp [Chain.strength]

variable [Fintype V]

theorem ordinary (u v : E → V) (hc : 0 ≤ c)
    (he : ∀ j, j ≠ i → k j = l j) (hd : |k i - l i| ≤ 32) :
    Chain.partition u v l c 0 ≤ Real.exp 32 * Chain.partition u v k c 0 := by
  rw [Chain.partition, Chain.partition, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (Chain.divisor_pos hc).le
  rw [Chain.Z_zero, Chain.Z_zero, XY.partition, XY.partition, ← integral_const_mul]
  exact integral_mono ((XY.continuous_angleWeight _ _ _).integrable_of_hasCompactSupport
    (.of_compactSpace _)) (((XY.continuous_angleWeight _ _ _).integrable_of_hasCompactSupport
      (.of_compactSpace _)).const_mul _) (angular _ c he hd)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Keep
end
