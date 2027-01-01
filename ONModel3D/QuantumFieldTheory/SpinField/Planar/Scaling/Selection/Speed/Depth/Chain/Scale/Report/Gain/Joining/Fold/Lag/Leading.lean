module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Volume
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Keep the highest degree of the inner column separate. Across an arm only the constant coefficient of the outer reading multiplies that degree. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag

open Finset PowerSeries WordJet
open scoped Classical

variable {k n : ℕ} {ρ A L D Z η : ℝ} {t u : Direction}

theorem leading (hA : 0 ≤ A) (hZ : 0 ≤ Z)
    (hp : ∀ h, 0 < h → h ≤ k → |coeff h t| ≤ A)
    (hz : |coeff 0 t| ≤ Z)
    (hl : ∀ h < k, |coeff h u| ≤ L)
    (hd : |coeff k u| ≤ D) :
    |coeff k (t * u)| ≤ k * (A * L) + Z * D := by
  rw [mul_comm t,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    sum_range_succ,Nat.sub_self]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (abs_sum_le_sum_abs _ _).trans ?_
    have hs : (∑ _ ∈ range k, A * L) = k * (A * L) := by
      rw [sum_const,card_range,nsmul_eq_mul]
    rw [← hs]
    refine sum_le_sum fun i hi => ?_
    have hi' := mem_range.mp hi
    rw [abs_mul,mul_comm]
    exact mul_le_mul (hp _ (by omega) (by omega)) (hl i hi') (abs_nonneg _) hA
  rw [abs_mul,mul_comm]
  exact mul_le_mul hz hd (abs_nonneg _) hZ

theorem paired (hA : 0 ≤ A)
    (hp : ∀ h ≤ k, |coeff h t| ≤ A)
    (hl : ∀ h ≤ k, |coeff h u| ≤ L) :
    |coeff k (t * u)| ≤ (k+1 : ℝ) * (A * L) := by
  rw [add_mul,one_mul]
  exact leading hA hA (fun h _ hle => hp h hle) (hp 0 (Nat.zero_le k))
    (fun h hlt => hl h hlt.le) (hl k le_rfl)

theorem outgoing (hρ : 0 ≤ ρ) (hρ' : ρ < 1) (n : ℕ) :
    ∑ i ∈ range n, ρ^(n-i) ≤ (1-ρ)⁻¹ := by
  refine (sum_le_sum_of_subset_of_nonneg (range_mono n.le_succ)
    (fun i _ _ => pow_nonneg hρ (n-i))).trans ?_
  have he := sum_range_reflect (fun i => ρ^i) (n+1)
  simp only [Nat.add_sub_cancel] at he
  rw [he,← Nat.Ico_zero_eq_range]
  simpa only [pow_zero,one_div] using geom_sum_Ico_le_of_lt_one (m := 0) (n := n+1) hρ hρ'

theorem across {κ : Type} [Fintype κ] {f : ℕ → κ → ℝ}
    (hρ : 0 ≤ ρ) (hρ' : ρ < 1) (hA : 0 ≤ A)
    (hf : ∀ i < n, ∀ b, |f i b| ≤ A * ρ^(n-i) + η) :
    |∑ i ∈ range n, ∑ b, f i b| ≤
      Fintype.card κ * (A * (1-ρ)⁻¹ + n * η) := by
  rw [sum_comm]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hs : (∑ _b : κ, (A * (1-ρ)⁻¹ + n * η)) = Fintype.card κ * (A * (1-ρ)⁻¹ + n * η) := by
    rw [sum_const,card_univ,nsmul_eq_mul]
  rw [← hs]
  refine sum_le_sum fun b _ => (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum (fun i hi => hf i (mem_range.mp hi) b)).trans ?_
  rw [sum_add_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (outgoing hρ hρ' n) hA) le_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag
end
