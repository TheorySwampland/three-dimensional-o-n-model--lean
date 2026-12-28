module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Collision.Double
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Cumulant

/-! The collision of the last two draws costs the fourth deficit.
Keeping all earlier draws distinct gives a coefficientwise estimate
for the logarithmic derivative, valid at arbitrarily large sources. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Newton.Deficit

open NonGaussian.LeeYang NonGaussian.LeeYang.Collision

variable {m : ℕ → ℝ}

private theorem last_draw {c : ℕ → ℝ} (hc : c ∈ splitClosure) (n : ℕ) :
    let D := paired c
    D 1 * D (n+1) - D (n+2) ≤ ((n:ℝ)+1) * variance D * D n := by
  refine closed hc (f := fun D => D 1 * D (n+1) - D (n+2))
    (g := fun D => ((n:ℝ)+1)*variance D*D n)
    (by fun_prop) (by unfold variance; fun_prop) ?_
  intro k w hw
  rw [variance_draw,one,← gap,gap_eq,mul_assoc,square,Finset.sum_mul]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi =>
    mul_le_mul_of_nonneg_left (erase_le hw hi n) (sq_nonneg _)) (by positivity)

/-- Coefficients of the square of the generating function. -/
def convolution (m : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (n+1), momentCoeff m i * momentCoeff m (n-i)

theorem odd (hm : HasSplitApproximation m) (n : ℕ) :
    convolution m (2*n+1) = 0 := by
  refine Finset.sum_eq_zero fun i hi => ?_
  have h : i ≤ 2*n+1 := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  by_cases he : i = 2*(i/2)
  · rw [show 2*n+1-i = 2*(n-i/2)+1 by omega]
    simp only [momentCoeff, hm.odd, zero_div, mul_zero]
  · have hz : momentCoeff m i = 0 := by
      rw [momentCoeff,show i = 2*(i/2)+1 by omega,hm.odd,zero_div]
    rw [hz,zero_mul]

theorem paired_eq (hm : HasSplitApproximation m) (n : ℕ) :
    paired (charCoeff m) n = (n.factorial : ℝ) * 2 ^ n * convolution m (2*n) := by
  rw [paired,convolution,even_sum n
    (F := fun i => charCoeff m i * (-1)^i * charCoeff m (2*n-i))
    (fun i => by simp [charCoeff_odd]),
    even_sum n (F := fun i => momentCoeff m i * momentCoeff m (2*n-i))
      (fun i => by simp [momentCoeff,hm.odd]), Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have h : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  rw [← Nat.mul_sub_left_distrib,charCoeff_even,charCoeff_even,
    Even.neg_one_pow (even_two_mul i),mul_one]
  have he : (-1 : ℝ)^i * (-1)^(n-i) = (-1)^n := by
    rw [← pow_add,Nat.add_sub_of_le h]
  have ht : (-2 : ℝ)^n * (-1)^n = 2^n := by rw [← mul_pow]; norm_num
  rw [← ht,← he]
  ring

private theorem first (hm : HasSplitApproximation m) :
    paired (charCoeff m) 1 = 2 * m 2 := by
  rw [paired_eq hm]
  have h1 : m 1 = 0 := hm.odd 0
  norm_num [convolution,momentCoeff,hm.mass,h1,Finset.sum_range_succ,Nat.factorial]

private theorem collision (hm : HasSplitApproximation m) :
    variance (paired (charCoeff m)) = 4 * ((3 * m 2 ^ 2 - m 4) / 6) := by
  rw [variance,first hm,paired_eq hm 2]
  have h1 : m 1 = 0 := hm.odd 0
  norm_num [convolution,momentCoeff,hm.mass,h1,Finset.sum_range_succ,Nat.factorial]
  ring

/-- All earlier draws remain distinct on the right, so summing
the estimate will preserve the tilted partition function. -/
theorem coefficient (hm : HasSplitApproximation m) (n : ℕ) :
    m 2 * convolution m (n+2) ≤
      ((n:ℝ)+4)/2 * convolution m (n+4) +
        ((3 * m 2 ^ 2 - m 4) / 6) * convolution m n := by
  rcases Nat.even_or_odd n with h|h
  · obtain ⟨k,hk⟩ := h
    rw [← two_mul] at hk
    subst n
    have ha := last_draw hm.coeff k
    dsimp only at ha
    rw [first hm,collision hm,paired_eq hm (k+1),paired_eq hm (k+2),paired_eq hm k,
      show 2*(k+1) = 2*k+2 by omega,show 2*(k+2) = 2*k+4 by omega] at ha
    simp only [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,
      pow_succ] at ha
    rw [Nat.cast_mul,Nat.cast_two]
    apply le_of_mul_le_mul_left _ (by positivity :
      0 < 4 * ((k:ℝ)+1) * (k.factorial : ℝ) * 2 ^ k)
    linarith only [ha]
  · obtain ⟨k,hk⟩ := h
    subst n
    rw [show 2*k+1+2 = 2*(k+1)+1 by omega,show 2*k+1+4 = 2*(k+2)+1 by omega,
      odd hm,odd hm,odd hm,mul_zero,mul_zero,mul_zero,add_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Newton.Deficit
end
