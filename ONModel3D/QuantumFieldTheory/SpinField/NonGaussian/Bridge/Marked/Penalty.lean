module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Marked.Law

/-! A finite family of time penalties can be read on each word before summing over endpoints. Its exponential and its first moments use the same path measure. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Marked

open MeasureTheory Filter
open scoped ENNReal
variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] (g : Graph I E) (q : I → ℝ) (a b : I)
    {R : Finset ℕ} {f : ℕ → (I → ℝ) → ℝ≥0∞} {r : ℕ → ℝ≥0∞} {F : (I → ℝ) → ℝ≥0∞}

theorem expand (i : I) (v : List I) (h : i = a ∧ finish i v = b) (hf : Measurable F) :
    read g q a b F (i::v) =
      (∫⁻ t, cost g F t ∂Walk.history g b i v (initial q)) * (ENNReal.ofReal (vacuum g q))⁻¹ := by
  rw [read,ite_eq_left h,Walk.history_eval g b i v (initial q) (measurable_cost g hf),div_eq_mul_inv]
  rfl

theorem pay_read {H : (I → ℝ) → ℝ≥0∞} (hH : Measurable H)
    (hF : Measurable F) (hf : ∀ t ∈ R, Measurable (f t))
    (h : ∀ z, H z ≤ F z + ∑ t ∈ R, r t * f t z) (w : List I) :
    read g q a b H w ≤ read g q a b F w +
      ∑ t ∈ R, r t * read g q a b (f t) w := by
  cases w with
  | nil => rw [read]; exact zero_le
  | cons i w =>
    by_cases he : i = a ∧ finish i w = b
    · let μ := Walk.history g b i w (initial q)
      rw [expand g q a b i w he hH,
        expand g q a b i w he hF]
      have hs : (∑ t ∈ R, r t * read g q a b (f t) (i::w)) =
          (∫⁻ x, ∑ t ∈ R, r t * cost g (f t) x ∂μ) * (ENNReal.ofReal (vacuum g q))⁻¹ := by
        rw [lintegral_finsetSum R (f := fun t x => r t * cost g (f t) x)
          (fun t ht => (measurable_cost g (hf t ht)).const_mul _),Finset.sum_mul]
        exact Finset.sum_congr rfl fun t ht => by
          rw [expand g q a b i w he (hf t ht),lintegral_const_mul _ (measurable_cost g (hf t ht)),
            mul_assoc]
      rw [hs,← add_mul,← lintegral_add_left (measurable_cost g hF)]
      refine mul_le_mul_left (lintegral_mono fun x => ?_) _
      have hx := mul_le_mul_right (h (x 0)) (ENNReal.ofReal (vacuum g (x 0)))
      rw [mul_add,Finset.mul_sum] at hx
      exact hx.trans_eq (congrArg (_ + ·) (Finset.sum_congr rfl fun t _ => mul_left_comm ..))
    · rw [read,ite_eq_right he]
      exact zero_le

theorem pay (hF : Measurable F) (hf : ∀ t ∈ R, Measurable (f t))
    (h : ∀ z, 1 ≤ F z + ∑ t ∈ R, r t * f t z) (w : List I) :
    ordinary g q a b w ≤ read g q a b F w +
      ∑ t ∈ R, r t * read g q a b (f t) w := by
  rw [← read_one]
  exact pay_read g q a b (H := 1) measurable_const hF hf h w

theorem exp_charge (R : Finset ℕ) (a : ℕ → ℝ) :
    1 ≤ ENNReal.ofReal (Real.exp (-(∑ t ∈ R, a t))) + ∑ t ∈ R, ENNReal.ofReal (a t) := by
  have hs : ENNReal.ofReal (∑ t ∈ R, a t) ≤ ∑ t ∈ R, ENNReal.ofReal (a t) := by
    induction R using Finset.induction with
    | empty => simp
    | @insert i R hi ih =>
      rw [Finset.sum_insert hi,Finset.sum_insert hi]
      exact ENNReal.ofReal_add_le.trans (add_le_add le_rfl ih)
  have h : 1 ≤ Real.exp (-(∑ t ∈ R, a t)) + ∑ t ∈ R, a t := by
    linarith only [Real.add_one_le_exp (-(∑ t ∈ R, a t))]
  exact ENNReal.ofReal_one.symm.le.trans ((ENNReal.ofReal_le_ofReal h).trans
    (ENNReal.ofReal_add_le.trans (add_le_add le_rfl hs)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Marked
end
