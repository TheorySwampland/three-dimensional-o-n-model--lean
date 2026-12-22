module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Wick.Cost

/-! Average the two signs of one adaptive step. The cubic correction
has no constant term in this average. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Wick

variable {I : Type} [Fintype I]

theorem square_avg (z u : Vec I) :
    (square (z+u) + square (z-u))/2 = square z + square u := by
  rw [square,square,square,square,← Finset.sum_add_distrib,Finset.sum_div,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S _ => ?_
  simp only [Pi.add_apply,Pi.sub_apply,Complex.sq_norm,Complex.normSq_apply,
    Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im]
  ring

theorem square_smul (t : ℂ) (z : Vec I) :
    square (t • z) = ‖t‖^2 * square z := by
  simp only [square,Pi.smul_apply,smul_eq_mul,norm_mul,mul_pow,Finset.mul_sum]

theorem square_add (z u : Vec I) : square (z+u) ≤ 2*square z + 2*square u := by
  linarith only [square_avg z u,square_nonneg (z-u)]

def multiplier (v : I → ℂ) : ℝ := Fintype.card (Finset I) * size v ^ 2

def increment (v : I → ℂ) (i : I) :=
  2 * ‖v i‖^2 * multiplier v ^ 2 * Fintype.card (Finset I)

def expense (v : I → ℂ) : ℝ := 2 * multiplier v + ∑ i, increment v i

theorem multiplier_nonneg (v : I → ℂ) : 0 ≤ multiplier v := by unfold multiplier; positivity

theorem increment_nonneg (v : I → ℂ) (i : I) : 0 ≤ increment v i := by
  unfold increment; positivity

theorem expense_nonneg (v : I → ℂ) : 0 ≤ expense v :=
  add_nonneg (mul_nonneg zero_le_two (multiplier_nonneg _))
    (Finset.sum_nonneg (fun _ _ => increment_nonneg _ _))

namespace Branch
variable [DecidableEq I] (p : Branch I) (v : I → ℂ) (t : ℂ)

theorem value_avg :
    (square (p.step v t).z + square (p.step v (-t)).z)/2 ≤
      square p.z + ‖t‖^2 * (multiplier v * square p.z) := by
  simp only [step,neg_smul,← sub_eq_add_neg,square_avg,square_smul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (square_diff p.z v) (sq_nonneg _))

theorem error_avg (i : I) :
    (square ((p.step v t).error i) + square ((p.step v (-t)).error i))/2 ≤
      square (p.error i) + ‖t‖^2 * (2 * multiplier v * square (p.error i)) +
        ‖t‖^6 * (increment v i * square p.z) := by
  let W := diff v (diff v (cut i p.z))
  have he : (p.step v (-t)).error i =
      p.error i - (t • diff v (p.error i) + (t^3*v i) • W) := by
    rw [error_step,show (-t)^3 = -(t^3) by ring,neg_mul,neg_smul,neg_smul]
    unfold W
    abel
  rw [he,error_step,add_assoc,square_avg]
  have h₁ := square_add (t • diff v (p.error i)) ((t^3*v i) • W)
  rw [square_smul,square_smul,norm_mul,norm_pow,mul_pow] at h₁
  have hp := multiplier_nonneg v
  have h₂ : square W ≤ multiplier v * (multiplier v * (Fintype.card (Finset I) * square p.z)) :=
    (square_diff _ _).trans (mul_le_mul_of_nonneg_left ((square_diff _ _).trans
      (mul_le_mul_of_nonneg_left (square_cut p.z i) hp)) hp)
  have h₃ := mul_le_mul_of_nonneg_left (square_diff (p.error i) v) (sq_nonneg ‖t‖)
  have h₄ := mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ (‖t‖^3)^2 * ‖v i‖^2)
  change _ ≤ ‖t‖^2 * (multiplier v * square (p.error i)) at h₃
  unfold increment
  unfold W at *
  linarith only [h₁,h₃,h₄]

end Branch

namespace Branch
variable [DecidableEq I] (p : Branch I) (v : I → ℂ) (t : ℂ)

theorem debt_avg :
    ((p.step v t).debt + (p.step v (-t)).debt)/2 ≤
      p.debt + ‖t‖^2 * (2 * multiplier v * p.debt) +
        ‖t‖^6 * ((∑ i, increment v i) * square p.z) := by
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ => p.error_avg v t i
  simp only [debt,← Finset.sum_add_distrib,Finset.sum_div]
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul] at h
  exact h

private theorem coefficient {r : ℝ} (hr : 1 ≤ r) (ht : ‖t‖^2 = (r^2)⁻¹) :
    r^2 * ‖t‖^6 ≤ (r^2)⁻¹ := by
  have hp : 0 < r := by linarith
  rw [show ‖t‖^6 = (‖t‖^2)^3 by ring,ht]
  field_simp
  nlinarith

theorem energy_avg {r : ℝ} (hr : 1 ≤ r) (ht : ‖t‖^2 = (r^2)⁻¹) :
    ((p.step v t).energy r + (p.step v (-t)).energy r)/2 ≤
      (1 + (r^2)⁻¹ * expense v) * p.energy r := by
  have h₁ := p.value_avg v t
  have h₂ := mul_le_mul_of_nonneg_left (p.debt_avg v t) (sq_nonneg r)
  rw [ht] at h₁ h₂
  have hc := multiplier_nonneg v
  have hq := Finset.sum_nonneg (s := Finset.univ) fun i _ => increment_nonneg v i
  have h₃ := mul_le_mul_of_nonneg_right (coefficient t hr ht)
    (mul_nonneg hq (square_nonneg p.z))
  have h₄ := mul_nonneg (inv_nonneg.mpr (sq_nonneg r)) (mul_nonneg hc (square_nonneg p.z))
  have h₅ := mul_nonneg (inv_nonneg.mpr (sq_nonneg r))
    (mul_nonneg hq (mul_nonneg (sq_nonneg r) p.debt_nonneg))
  unfold energy expense
  linarith only [h₁,h₂,h₃,h₄,h₅]

end Branch

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Wick
end
