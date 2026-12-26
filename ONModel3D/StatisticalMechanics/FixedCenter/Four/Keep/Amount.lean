module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Keep.Ordinary

/-! Only a one-sided relative bound is needed for the numerator. A
fixed amplitude change may turn a zero terminal into a positive one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Keep

open Finset MeasureTheory PhaseDiagram Four.Stream
open Leaf (Side)
open Five.Angular (Flow)
open scoped Classical

variable {N : ℕ+} {V E : Type} {m : ℕ} {Δ b C δ : ℝ}

variable [Fintype E] {i : Side E} {k l : Side E → ℝ} {c : Side E × Fin m → ℝ}

variable (u v : E → V) (t : E → ℝ) (n : Flow (Side E))

theorem terminal_bound (hk : 0 ≤ k) (hl : 0 ≤ l) (hc : 0 ≤ c)
    (he : ∀ j, j ≠ i → k j = l j) (hr : k i ≤ l i * Real.exp δ)
    (hn : δ * Arrow.total n i ≤ 1) :
    Chain.normal u v k c t n ≤ Real.exp 1 * Chain.normal u v l c t n := by
  have hu : k ≤ Likelihood.bump l i δ := by
    intro j
    by_cases hj : j = i
    · rw [hj, Likelihood.bump_apply]
      exact hr
    rw [Likelihood.bump_other hj, he j hj]
  have ha : Chain.normal u v k c t n ≤
      Chain.normal u v (Likelihood.bump l i δ) c t n := by
    rw [Likelihood.normal_eq, Likelihood.normal_eq]
    exact mul_le_mul_of_nonneg_right (Likelihood.base_mono u v hk hu t n)
      (prod_nonneg fun j _ => Likelihood.row_nonneg hc n j)
  rw [Likelihood.normal_bump, mul_comm] at ha
  exact ha.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hn)
    (Chain.normal_nonneg u v hl hc t n))

variable [Fintype V]

theorem value_nonneg (hk : 0 ≤ k) (hc : 0 ≤ c) : 0 ≤ value u v t n k c :=
  div_nonneg (Chain.normal_nonneg u v hk hc t n) (Chain.partition_pos u v hk hc 0).le

theorem value_bound (hk : 0 ≤ k) (hl : 0 ≤ l) (hc : 0 ≤ c)
    (he : ∀ j, j ≠ i → k j = l j) (hd : |k i - l i| ≤ 32)
    (hr : k i ≤ l i * Real.exp δ) (hn : δ * Arrow.total n i ≤ 1) :
    value u v t n k c ≤ Real.exp 33 * value u v t n l c := by
  rw [value, value, ← mul_div_assoc,
    div_le_div_iff₀ (Chain.partition_pos u v hk hc 0) (Chain.partition_pos u v hl hc 0)]
  refine (mul_le_mul (terminal_bound u v t n hk hl hc he hr hn) (ordinary u v hc he hd)
    (Chain.partition_pos u v hl hc 0).le
      (mul_nonneg (Real.exp_pos _).le (Chain.normal_nonneg u v hl hc t n))).trans_eq ?_
  rw [mul_mul_mul_comm, ← Real.exp_add, mul_assoc (Real.exp 33)]
  norm_num

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Keep
end
