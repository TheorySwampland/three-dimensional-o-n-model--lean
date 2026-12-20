module

public import ONModel3D.StatisticalMechanics.Prism.Likelihood
public import ONModel3D.StatisticalMechanics.Prism.Spin
public import ONModel3D.StatisticalMechanics.Prism.Entropy
import Mathlib.Tactic.Linarith

/-! Cumulative entropy loss for a one-row extension in prism/bridge.md,
lines 40–54. The initial likelihood ratio is bounded using its unit mean. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Prism

open MeasureTheory

namespace Transfer

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [CompactSpace X]
  [OpensMeasurableSpace X] [SecondCountableTopology X] [T2Space X]
variable (A : Transfer X)

private theorem integrable_mean (i j : ℕ) (F : C(X,ℝ)) :
    Integrable (fun x => F x * (A.state i x * A.state j x)) A.ρ :=
  (F.continuous.mul ((A.state i).continuous.mul (A.state j).continuous)).integrable_of_hasCompactSupport
    (.of_compactSpace _)

theorem mean_mono (i j : ℕ) {F G : C(X,ℝ)} (h : ∀ x, F x ≤ G x) :
    A.mean i j F ≤ A.mean i j G := by
  unfold mean
  exact div_le_div_of_nonneg_right (integral_mono (A.integrable_mean i j F)
    (A.integrable_mean i j G) (fun x => mul_le_mul_of_nonneg_right (h x)
      (mul_pos (A.state_pos i x) (A.state_pos j x)).le)) (A.partition_pos _).le

theorem mean_smul (i j : ℕ) (c : ℝ) (F : C(X,ℝ)) :
    A.mean i j (c • F) = c * A.mean i j F := by
  simp only [mean, ContinuousMap.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul,
    mul_div_assoc]

theorem mean_sub (i j : ℕ) (F G : C(X,ℝ)) :
    A.mean i j (F - G) = A.mean i j F - A.mean i j G := by
  simp only [mean, ContinuousMap.sub_apply, sub_mul]
  rw [integral_sub (A.integrable_mean i j F) (A.integrable_mean i j G), sub_div]

theorem cost_nonneg (i j : ℕ) : 0 ≤ A.cost i j := by
  have he : A.mean i j (A.gain i j - 1) = 0 := by
    rw [mean_sub, mean_gain, mean_one, sub_self]
  rw [cost, ← he]
  apply A.mean_mono
  intro x
  change A.gain i j x - 1 ≤ A.gain i j x * Real.log (A.gain i j x)
  have h := (sq_nonneg _).trans (sqrt_sub_sq_le_entropy (A.gain_pos i j x) zero_lt_one)
  rw [Real.log_one, mul_zero] at h
  linarith only [h]

theorem loss_nonneg (i j : ℕ) : 0 ≤ A.loss i j := by
  have he := integral_sqrt_sub_sq_le_entropy (A.edge i j).toMeasure
    (A.gain_pos i (j+1)) (A.gain_pos (i+1) j) (A.gain_step i j)
  rw [A.cost_first, A.cost_second] at he
  exact (integral_nonneg fun _ => sq_nonneg _).trans he

theorem sum_loss (n : ℕ) :
    (∑ i ∈ Finset.range n, A.loss i (n-1-i)) = A.cost 0 n - A.cost n 0 := by
  let f (i : ℕ) := A.cost i (n-i)
  calc
    _ = ∑ i ∈ Finset.range n, (f i - f (i+1)) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have ht := Finset.mem_range.mp hi
      unfold f loss
      rw [show n-1-i+1 = n-i by omega, show n-1-i = n-(i+1) by omega]
    _ = _ := by rw [Finset.sum_range_sub']; simp [f]

end Transfer

variable {β : ℝ} {N : ℕ+} {B : Finset Site}

theorem spin_gain_le (hβ : 0 ≤ β) (n : ℕ) (x : Pattern N B) :
    (spin N B hβ).gain 0 n x ≤ Real.exp (2 * β * B.card) := by
  let A := spin N B hβ
  let M := Real.exp (2 * β * B.card)
  have h : A.mean 0 n (A.gain 0 n x • (1 : C(Pattern N B,ℝ))) ≤
      A.mean 0 n (M • A.gain 0 n) := by
    apply A.mean_mono
    intro y
    simp only [ContinuousMap.smul_apply, smul_eq_mul, ContinuousMap.one_apply, mul_one, A.gain_apply]
    rw [mul_left_comm M]
    exact mul_le_mul_of_nonneg_left (spin_state_ratio_le hβ x y)
      (div_pos (A.partition_pos _) (A.partition_pos _)).le
  rw [A.mean_smul, A.mean_one, A.mean_smul, A.mean_gain, mul_one, mul_one] at h
  exact h

theorem spin_cost_le (N : ℕ+) (B : Finset Site) (hβ : 0 ≤ β) (n : ℕ) :
    (spin N B hβ).cost 0 n ≤ 2 * β * B.card := by
  let A := spin N B hβ
  calc
    _ ≤ A.mean 0 n ((2 * β * B.card : ℝ) • A.gain 0 n) := by
      unfold Transfer.cost
      apply A.mean_mono
      intro x
      have hu := Real.log_le_log (A.gain_pos 0 n x) (spin_gain_le hβ n x)
      rw [Real.log_exp] at hu
      change A.gain 0 n x * Real.log (A.gain 0 n x) ≤ (2 * β * B.card) * A.gain 0 n x
      rw [mul_comm _ (A.gain 0 n x)]
      exact mul_le_mul_of_nonneg_left hu (A.gain_pos 0 n x).le
    _ = _ := by rw [A.mean_smul, A.mean_gain, mul_one]

theorem spin_sum_loss_le (N : ℕ+) (B : Finset Site) (hβ : 0 ≤ β) (n : ℕ) :
    (∑ i ∈ Finset.range n, (spin N B hβ).loss i (n-1-i)) ≤ 2 * β * B.card := by
  rw [Transfer.sum_loss]
  exact (sub_le_self _ ((spin N B hβ).cost_nonneg n 0)).trans (spin_cost_le N B hβ n)

end QFTModel.ONModel3D.StatisticalMechanics.Prism
end
