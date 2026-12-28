module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Uncolored.Partition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Partition comparison for two sets of signed couplings

Condition two independent copies on their pointwise product. For
each monomial the effective coupling in the first copy is either the
sum or the difference of the two original couplings. Putting all
the changes in the second copy dominates both absolute values. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Orthogonal

open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]

theorem duplicate (p : E → V → ℕ) (A B : E → ℝ) :
    numerator Finset.univ p A 0 * numerator Finset.univ p B 0 =
      ∑ τ, numerator Finset.univ p (fun e => A e + B e * monomial (p e) τ) 0 := by
  simp only [numerator,monomial_zero,mul_one]
  rw [Finset.sum_mul,Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.mul_sum,← Fintype.sum_bijective (multiplySpins σ)
    (multiplySpins_involutive σ).bijective _ _ (fun _ => rfl)]
  refine Finset.sum_congr rfl fun τ _ => ?_
  unfold boltzmann
  rw [← Real.exp_add,← Finset.sum_add_distrib]
  refine congrArg Real.exp (Finset.sum_congr rfl fun e _ => ?_)
  rw [monomial_multiply]
  ring

theorem aligned (p : E → V → ℕ) {A J : E → ℝ} (h : ∀ e, |A e| ≤ J e) :
    numerator Finset.univ p A 0 ≤ numerator Finset.univ p J 0 := by
  have hu := Critical.Amplitude.signed_ratio p (A := 0) (U := 0) (B := A) (W := J)
    (fun e => by simp) (fun e => by simpa only [Pi.zero_apply,sub_zero] using h e)
  rw [mul_comm (numerator _ _ (0 : E → ℝ) _)] at hu
  exact le_of_mul_le_mul_right hu (partition_pos _ _ _)

theorem compare_of_add_nonneg (p : E → V → ℕ) {J A B : E → ℝ}
    (ha : A ≤ J) (hb : B ≤ J) (h : 0 ≤ A + B) :
    numerator Finset.univ p A 0 * numerator Finset.univ p B 0 ≤
      numerator Finset.univ p J 0 * numerator Finset.univ p (A + B - J) 0 := by
  rw [duplicate,duplicate]
  refine Finset.sum_le_sum fun τ _ => aligned p fun e => ?_
  simp only [Pi.sub_apply,Pi.add_apply]
  have hp : 0 ≤ A e + B e := h e
  rcases (abs_eq zero_le_one).mp (monomial_abs (p e) τ) with he | he
  · rw [he,mul_one,mul_one,abs_of_nonneg hp]
    exact le_of_eq (by ring)
  rw [he,mul_neg_one,mul_neg_one]
  apply abs_le.mpr
  constructor <;> linarith only [ha e,hb e]

/-- Two disjoint sets of changes, each weakening the magnitudes and
possibly reversing signs. Zero interactions are allowed. -/
theorem compare (p : E → V → ℕ) {J A B : E → ℝ}
    (ha : ∀ e, |A e| ≤ J e) (hb : ∀ e, |B e| ≤ J e)
    (hd : ∀ e, A e = J e ∨ B e = J e) :
    numerator Finset.univ p A 0 * numerator Finset.univ p B 0 ≤
      numerator Finset.univ p J 0 * numerator Finset.univ p (A + B - J) 0 := by
  refine compare_of_add_nonneg p (fun e => (le_abs_self _).trans (ha e))
    (fun e => (le_abs_self _).trans (hb e)) ?_
  intro e
  change 0 ≤ A e + B e
  rcases hd e with h | h <;> linarith only [h,(abs_le.mp (ha e)).1,(abs_le.mp (hb e)).1]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Orthogonal
