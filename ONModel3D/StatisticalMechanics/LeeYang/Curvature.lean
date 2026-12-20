module

public import ONModel3D.StatisticalMechanics.LeeYang.Euler
public import ONModel3D.StatisticalMechanics.LeeYang.Ball
public import ONModel3D.StatisticalMechanics.LeeYang.Reciprocal
public import ONModel3D.StatisticalMechanics.LeeYang.Wave
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith

/-! The trace estimate for the wave operator in continuity/cone-heat.md,
lines 60–84, equation (3). -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LeeYang

open MvPolynomial

variable {ι E : Type*} [Fintype ι] [Fintype E] {d : ℕ} {P : MvPolynomial ι ℝ}
    {b : ι → ℝ} {v : E → ι → ℝ} {η : ℝ}

theorem wave_lower (hd : 2 ≤ d) (hP : P.IsHomogeneous d) (hb : P.HyperbolicAt b)
    (hn : ∀ x ∈ directions b v, eval x P ≠ 0) (η : ℝ) :
    η * (d : ℝ) * ((d : ℝ)-1) * (eval b P)^2 ≤ eval b P * eval b (wave b v η P) := by
  have hd' : 0 < d := by omega
  have ht : (∑ i, eval b (dir (v i) (dir (v i) P))) / eval b P ≤
      (d : ℝ) * ((d : ℝ)-1) := by
    rw [Finset.sum_div]
    apply trace_le hd (fun i => eval b (dir (v i) P) / eval b P)
    · intro w hw
      have ha := (dir_bounds hd' hP hb
        (fun _ ht => hn _ (line_mem_directions b v hw ht))).1
      simpa only [dir_combination, map_sum, map_mul, eval_C, Finset.sum_div, mul_div_assoc]
        using ha
    · intro i
      exact (dir_bounds hd' hP hb (fun _ ht => hn _ (axis_mem_directions b v i ht))).2
  have h := mul_le_mul_of_nonneg_right ht (sq_nonneg (eval b P))
  rw [sq, ← mul_assoc, div_mul_cancel₀ _ hb.1] at h
  rw [wave, map_sub, map_mul, eval_C, eval_dir_dir_self hd' hP, map_sum]
  linarith only [h]

theorem wave_nonneg (hd : 2 ≤ d) (hP : P.IsHomogeneous d) (hb : P.HyperbolicAt b)
    (hn : ∀ x ∈ directions b v, eval x P ≠ 0) :
    0 ≤ eval b P * eval b (wave b v 0 P) := by
  simpa only [zero_mul] using wave_lower hd hP hb hn 0

theorem wave_pos (hd : 2 ≤ d) (hP : P.IsHomogeneous d) (hb : P.HyperbolicAt b)
    (hn : ∀ x ∈ directions b v, eval x P ≠ 0) (hη : 0 < η) :
    0 < eval b P * eval b (wave b v η P) := by
  have hd' : (1 : ℝ) < d := Nat.one_lt_cast.mpr hd
  exact lt_of_lt_of_le (mul_pos (mul_pos (mul_pos hη (zero_lt_one.trans hd'))
    (sub_pos.mpr hd')) (sq_pos_of_ne_zero hb.1)) (wave_lower hd hP hb hn η)

end QFTModel.ONModel3D.StatisticalMechanics.LeeYang
end
