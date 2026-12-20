module

public import ONModel3D.StatisticalMechanics.LeeYang.GammaMoment
public import ONModel3D.StatisticalMechanics.LeeYang.Laguerre

/-! Orthogonality of the normalized Laguerre polynomial against lower
powers by Gamma moments and forward differences, continuity/cone-source.md,
lines 48–67. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LeeYang

open MeasureTheory Polynomial Set

variable {ν : ℝ}

private theorem gamma_factor (hν : 0 < ν) (j k : ℕ) :
    Real.Gamma (ν + ((j+k : ℕ) : ℝ)) =
      (ascPochhammer ℝ j).eval ν * (Real.Gamma ν * (ascPochhammer ℝ k).eval (ν+j)) := by
  rw [Nat.cast_add, ← add_assoc, Gamma_add_nat (add_pos_of_pos_of_nonneg hν (Nat.cast_nonneg j)),
    Gamma_add_nat hν]
  ac_rfl

theorem integral_laguerre_pow (hν : 0 < ν) {k m : ℕ} (hk : k < m) :
    (∫ x in Ioi (0 : ℝ), gammaWeight ν x * (laguerre ν m).eval x * x ^ k) = 0 := by
  let c (j : ℕ) := (m.choose j : ℝ) * (-1 : ℝ)^j / (ascPochhammer ℝ j).eval ν
  have he (x : ℝ) : gammaWeight ν x * (laguerre ν m).eval x * x ^ k =
      ∑ j ∈ Finset.range (m+1), c j * (gammaWeight ν x * x ^ (j+k)) := by
    rw [eval_laguerre, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [c]
    rw [pow_add, show (-x)^j = (-1 : ℝ)^j * x^j by rw [← mul_pow, neg_one_mul],
      ← mul_assoc ((m.choose j : ℝ) / _), div_mul_eq_mul_div]
    ac_rfl
  simp_rw [he]
  rw [integral_finsetSum _ (fun j _ =>
    (integrableOn_gammaWeight_pow hν (j+k)).const_mul (c j))]
  have ha := alternating_sum (ascPochhammer ℝ k) ν (m := m) (by simpa using hk)
  refine Eq.trans ?_ ((congrArg (Real.Gamma ν * ·) ha).trans (mul_zero _))
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  dsimp only [c]
  rw [integral_const_mul, integral_gammaWeight_pow hν, gamma_factor hν,
    ← mul_assoc, div_mul_cancel₀ _ (ascPochhammer_pos j ν hν).ne']
  ac_rfl

end QFTModel.ONModel3D.StatisticalMechanics.LeeYang
