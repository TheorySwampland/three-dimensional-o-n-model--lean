module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Information.Binary

/-! One exact observation changes the predicted distribution of an auxiliary channel.
The relative entropy of that change is bounded by the gain for its likelihood.
See center/precise.md, section 链式互信息中的精确坐标. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Information.Channel

variable {Ω κ : Type} [TopologicalSpace Ω] [Fintype κ] (D : Channel Ω κ)
  (P Q : Expectation Ω) {F : Ω → ℝ}

def increment : ℝ :=
  ∑ i, D.mass Q i * Real.log (D.mass Q i / D.mass P i)

theorem increment_self : D.increment P P = 0 := by
  simp only [increment, div_self (D.mass_pos P _).ne', Real.log_one, mul_zero, Finset.sum_const_zero]

theorem increment_eq : D.increment P Q = D.entropy Q -
    ∑ i, Real.log (D.mass P i / D.ref i) * D.mass Q i := by
  unfold increment entropy
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.log_div (D.mass_pos Q i).ne' (D.mass_pos P i).ne',
    Real.log_div (D.mass_pos Q i).ne' (D.ref_pos i).ne',
    Real.log_div (D.mass_pos P i).ne' (D.ref_pos i).ne']
  ring

private theorem ratio_le {p q u c : ℝ} (hp : 0 < p) (hq : 0 < q)
    (he : q = p * u / c) (hc : 0 < c) :
    c ^ 2 * (q * Real.log (q / p)) ≤ p * (u - c) ^ 2 + c * (p * u - c * p) := by
  have h := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hq hp)) hq.le)
      (sq_nonneg c)
  refine h.trans_eq ?_
  rw [he]
  field_simp
  ring

theorem increment_le (M : Expectation Ω) (hF : Continuous F) {c : ℝ} (hc : 0 < c)
    (hl : ∀ x, c ≤ F x)
    (he : ∀ i, D.mass Q i = P (fun x => D.prob i x * F x) / P F) :
    D.increment P Q ≤ (c ^ 2)⁻¹ * D.gain P (centered M F) := by
  have hP := P.const_le hF hl
  have h₀ := hc.trans_le hP
  have ht (i : κ) :
      P F ^ 2 * (D.mass Q i * Real.log (D.mass Q i / D.mass P i)) ≤
        D.mass P i * (D.lawAt P i F - P F) ^ 2 +
          P F * (D.mass P i * D.lawAt P i F - P F * D.mass P i) :=
    ratio_le (D.mass_pos P i) (D.mass_pos Q i)
      (by rw [he, D.mass_mul]) h₀
  have hi := Finset.sum_le_sum (s := Finset.univ) fun i _ => ht i
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
    D.average P hF, D.mass_sum P, mul_one, sub_self, mul_zero, add_zero] at hi
  have hv (i : κ) : D.mass P i * (D.lawAt P i F - P F) ^ 2 =
      D.mass P i * (D.lawAt P i (centered M F)) ^ 2 -
        (P F - M F) ^ 2 * D.mass P i +
        (2 * (M F - P F)) * (D.mass P i * D.lawAt P i F - P F * D.mass P i) := by
    rw [centered_eq M _ F hF]
    ring
  have hw := Finset.sum_congr (s₁ := Finset.univ) rfl fun i _ => hv i
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    D.average P hF, D.mass_sum P, mul_one, sub_self, mul_zero, add_zero] at hw
  have h₁ : P F ^ 2 * D.increment P Q ≤ D.gain P (centered M F) :=
    hi.trans (hw.le.trans (sub_le_self _ (sq_nonneg _)))
  refine ((le_inv_mul_iff₀ (by positivity : 0 < P F ^ 2)).mpr h₁).trans ?_
  exact mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) (pow_le_pow_left₀ hc.le hP 2))
    (D.gain_nonneg _ _)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Information.Channel
end
