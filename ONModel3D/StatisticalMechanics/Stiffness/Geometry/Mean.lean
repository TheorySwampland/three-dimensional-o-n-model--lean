module

public import ONModel3D.StatisticalMechanics.Stiffness.Geometry.Cube
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.Positivity

/-! Elementary inequalities for arithmetic means over a finite region: powers,
absolute values, the variance identity, and passage to a smaller region. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Geometry

variable {Q P : Finset Site} {u v f : Site → ℝ}

theorem mean_nonneg (h : ∀ x ∈ Q, 0 ≤ f x) : 0 ≤ mean Q f :=
  div_nonneg (Finset.sum_nonneg h) (Nat.cast_nonneg _)

theorem mean_mono (h : ∀ x ∈ Q, u x ≤ v x) : mean Q u ≤ mean Q v :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum h) (Nat.cast_nonneg _)

theorem mean_add (Q : Finset Site) (u v : Site → ℝ) :
    mean Q (fun x => u x + v x) = mean Q u + mean Q v := by
  rw [mean, Finset.sum_add_distrib, add_div, mean, mean]

theorem mean_const_mul (Q : Finset Site) (c : ℝ) (u : Site → ℝ) :
    mean Q (fun x => c * u x) = c * mean Q u := by
  rw [mean, ← Finset.mul_sum, mul_div_assoc, mean]

theorem mean_const (hQ : Q.Nonempty) (c : ℝ) : mean Q (fun _ => c) = c := by
  have : (Q.card : ℝ) ≠ 0 := by exact_mod_cast hQ.card_pos.ne'
  rw [mean, Finset.sum_const, nsmul_eq_mul]
  field_simp

theorem abs_mean_le (Q : Finset Site) (u : Site → ℝ) : |mean Q u| ≤ mean Q fun x => |u x| := by
  rw [mean, abs_div, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) Q.card)]
  exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)

theorem mean_square_le (Q : Finset Site) (u : Site → ℝ) :
    mean Q u ^ 2 ≤ mean Q fun x => u x ^ 2 := by
  rcases Q.eq_empty_or_nonempty with rfl | hQ
  · simp [mean]
  have hc : (0:ℝ) < Q.card := by exact_mod_cast hQ.card_pos
  rw [mean, mean, div_pow, div_le_div_iff₀ (by positivity) hc]
  have := sq_sum_le_card_mul_sum_sq (s := Q) (f := u)
  nlinarith

/-- The second moment is the variance plus the square of the mean. -/
theorem mean_square (hQ : Q.Nonempty) (u : Site → ℝ) :
    mean Q (fun x => u x ^ 2) = mean Q (fun x => (u x - mean Q u)^2) + mean Q u ^ 2 := by
  have h (x : Site) : (u x - mean Q u)^2 =
      u x ^ 2 + (-(2 * mean Q u) * u x + mean Q u ^ 2) := by ring
  simp only [h]
  rw [mean_add, mean_add Q (fun x => -(2 * mean Q u) * u x), mean_const_mul, mean_const hQ]
  ring

/-- Means of powers increase with the exponent. -/
theorem power_mean (hQ : Q.Nonempty) (hf : ∀ x ∈ Q, 0 ≤ f x) {q r : ℝ} (hq : 0 < q) (h : q ≤ r) :
    (mean Q fun x => f x ^ q) ^ (1/q) ≤ (mean Q fun x => f x ^ r) ^ (1/r) := by
  have hc : (0:ℝ) < Q.card := by exact_mod_cast hQ.card_pos
  have hr : 0 < r := hq.trans_le h
  have hs := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg Q ((one_le_div hq).mpr h)
    fun x hx => Real.rpow_nonneg (hf x hx) q
  have he : ∑ x ∈ Q, (f x ^ q) ^ (r/q) = ∑ x ∈ Q, f x ^ r := Finset.sum_congr rfl fun x hx => by
    rw [← Real.rpow_mul (hf x hx), mul_div_cancel₀ _ hq.ne']
  have hS : 0 ≤ ∑ x ∈ Q, f x ^ q := Finset.sum_nonneg fun x hx => Real.rpow_nonneg (hf x hx) q
  have hm : (mean Q fun x => f x ^ q) ^ (r/q) ≤ mean Q fun x => f x ^ r := by
    rw [mean, mean, Real.div_rpow hS hc.le, div_le_div_iff₀ (Real.rpow_pos_of_pos hc _) hc]
    rw [he, Real.rpow_sub_one hc.ne'] at hs
    calc _ ≤ (Q.card:ℝ)^(r/q) / Q.card * (∑ x ∈ Q, f x ^ r) * Q.card :=
          mul_le_mul_of_nonneg_right hs hc.le
      _ = _ := by field_simp
  have hm₀ : 0 ≤ mean Q fun x => f x ^ q := mean_nonneg fun x hx => Real.rpow_nonneg (hf x hx) q
  refine le_trans (le_of_eq ?_) (Real.rpow_le_rpow (Real.rpow_nonneg hm₀ _) hm
    (one_div_pos.mpr hr).le)
  rw [← Real.rpow_mul hm₀]
  congr 1
  field_simp

/-- A mean over a part of the region costs the ratio of the volumes. -/
theorem mean_part (hP : P.Nonempty) (h : P ⊆ Q) (hf : ∀ x ∈ Q, 0 ≤ f x) :
    mean P f ≤ (Q.card : ℝ) / P.card * mean Q f := by
  have hp : (0:ℝ) < P.card := by exact_mod_cast hP.card_pos
  have hq : (0:ℝ) < Q.card := by exact_mod_cast (hP.mono h).card_pos
  have hs := Finset.sum_le_sum_of_subset_of_nonneg h fun x hx _ => hf x hx
  rw [mean, mean]
  refine (div_le_div_of_nonneg_right hs hp.le).trans_eq ?_
  field_simp

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Geometry
end
