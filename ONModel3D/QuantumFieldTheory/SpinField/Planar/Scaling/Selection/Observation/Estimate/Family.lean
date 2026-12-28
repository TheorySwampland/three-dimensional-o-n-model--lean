module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Shell
import Mathlib.Analysis.SpecificLimits.Basic

/-! A family of relative shells contributes one common scalar per leg.
The remainder is uniformly summable over arbitrary finite sets of
levels. Restricting to levels at least m gives the full geometric gain. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate

open Critical

structure Family (a : Spacing) where
  levels : Finset ℕ
  shell : ℕ → Shell a

namespace Family

variable {a : Spacing} (F : Family a) {n m : ℕ} {q M D : ℝ}

def common : ℝ := ∑ k ∈ F.levels, (F.shell k).common

def leg (Y : ℕ → Site → ℝ) : ℝ := ∑ k ∈ F.levels, (F.shell k).integrate (Y k)

def total (X : Fin n → ℕ → Site → ℝ) : ℝ := ∑ j, F.leg (X j)

theorem geometric (hm : ∀ k ∈ F.levels, m ≤ k) (h₀ : 0 ≤ q) (h₁ : q < 1) :
    ∑ k ∈ F.levels, q ^ k ≤ q ^ m * (1 - q)⁻¹ := by
  have hh := ((summable_geometric_of_lt_one h₀ h₁).sum_le_tsum
    (F.levels.image fun k => k - m) (fun k _ => pow_nonneg h₀ k)).trans_eq
      (tsum_geometric_of_lt_one h₀ h₁)
  rw [Finset.sum_image (show Set.InjOn (fun k : ℕ => k - m) F.levels from by
    intro i hi j hj he
    exact (Nat.sub_add_cancel (hm i hi)).symm.trans
      ((congrArg (· + m) he).trans (Nat.sub_add_cancel (hm j hj))))] at hh
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (pow_nonneg h₀ m))
  rw [Finset.mul_sum]
  exact le_of_eq (Finset.sum_congr rfl fun k hk => by rw [← pow_add, Nat.add_sub_of_le (hm k hk)])

theorem leg_bound (Y : ℕ → Site → ℝ) (hm : ∀ k ∈ F.levels, m ≤ k)
    (h₀ : 0 ≤ q) (h₁ : q < 1) (hD : 0 ≤ D)
    (h : ∀ k ∈ F.levels, ∀ z ∈ (F.shell k).offsets,
      |(F.shell k).r ^ 3 * (F.shell k).length * Y k z - (F.shell k).b z * M| ≤ D * q ^ k) :
    |F.leg Y - F.common * M| ≤ 27 * D * (q ^ m * (1 - q)⁻¹) := by
  rw [leg, common, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_
    (mul_le_mul_of_nonneg_left (F.geometric hm h₀ h₁) (by positivity : 0 ≤ 27 * D)))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk => ?_
  rw [mul_assoc]
  exact (F.shell k).integrate_bound (mul_nonneg hD (pow_nonneg h₀ k)) (h k hk)

theorem total_bound (X : Fin n → ℕ → Site → ℝ) (h₀ : 0 ≤ q) (h₁ : q < 1) (hD : 0 ≤ D)
    (h : ∀ j k, k ∈ F.levels → ∀ z ∈ (F.shell k).offsets,
      |(F.shell k).r ^ 3 * (F.shell k).length * X j k z - (F.shell k).b z * M| ≤ D * q ^ k) :
    |F.total X - n * F.common * M| ≤ n * 27 * (1 - q)⁻¹ * D := by
  have hc : (n : ℝ) * F.common * M = ∑ _ : Fin n, F.common * M := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
  rw [total, hc, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ =>
    F.leg_bound (X j) (fun k _ => Nat.zero_le k) h₀ h₁ hD (h j)).trans_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, pow_zero]
  ring

end Family

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate
end
