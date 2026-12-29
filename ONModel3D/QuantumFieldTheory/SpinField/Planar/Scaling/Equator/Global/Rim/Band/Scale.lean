module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The last dyadic section is chosen by its physical width. Counting
the first and final pieces adds one to its index. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rim.Band

def scale (W : ℝ) (j : ℕ) : ℝ := W / 2^j

theorem scale_zero (W : ℝ) : scale W 0 = W := by simp [scale]

theorem scale_succ (W : ℝ) (j : ℕ) : scale W (j+1) = scale W j / 2 := by
  rw [scale,scale,pow_succ,div_div]

theorem scale_pos {W : ℝ} (hW : 0 < W) (j : ℕ) : 0 < scale W j :=
  div_pos hW (by positivity)

theorem scale_le_quarter {W : ℝ} (hW : 0 < W) {j : ℕ} (hj : 2 ≤ j) :
    scale W j ≤ W / 4 := by
  have h := pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) hj
  norm_num at h
  exact div_le_div_of_nonneg_left hW.le (by norm_num) h

variable {r W q : ℝ}

private theorem count (hr : 0 < r) (hW : W ≤ 5*r) (hq : 0 < q)
    {j : ℕ} (hl : q^2*r/16 < scale W j) :
    (j:ℝ)+1 ≤ 100*(1+|Real.log q|) := by
  have hs : (2:ℝ)^j < 2^7 / q^2 := by
    rw [lt_div_iff₀ (by positivity)]
    apply lt_of_mul_lt_mul_right _ hr.le
    rw [scale, lt_div_iff₀ (by positivity)] at hl
    linarith only [hl,hW,hr]
  have ht := Real.log_le_log (by positivity) hs.le
  rw [Real.log_div (by positivity) (by positivity),Real.log_pow,Real.log_pow,Real.log_pow] at ht
  norm_num at ht
  have hh : 1/2 ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
    rw [Real.log_inv] at h
    linarith
  linarith only [ht,mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg j),
    Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2),neg_le_abs (Real.log q),
    abs_nonneg (Real.log q)]

theorem exists_last (hr : 0 < r) (hW : r ≤ W) (h5 : W ≤ 5*r) (hq : 0 < q)
    (hu : q ≤ 1/8000) :
    ∃ J : ℕ, 1 ≤ J ∧ q^2*r/16 < scale W J ∧ scale W J ≤ q^2*r/8 ∧
      (J:ℝ)+1 ≤ 100*(1+|Real.log q|) := by
  have he : ∃ j : ℕ, scale W j ≤ q^2*r/8 := by
    obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt (W / (q^2*r/8)) (by norm_num : (1:ℝ) < 2)
    exact ⟨j,(div_le_iff₀ (by positivity)).mpr
      ((div_lt_iff₀' (by positivity)).mp hj).le⟩
  let J := Nat.find he
  have hj : scale W J ≤ q^2*r/8 := Nat.find_spec he
  have hp : 1 ≤ J := by
    by_contra hf
    rw [show J = 0 by omega,scale_zero] at hj
    have hq' : q^2 ≤ 1 := by nlinarith
    linarith [mul_le_mul_of_nonneg_right hq' hr.le]
  have hl : q^2*r/16 < scale W J := by
    have hn : q^2*r/8 < scale W (J-1) :=
      lt_of_not_ge (Nat.find_min he (Nat.sub_lt hp Nat.one_pos))
    rw [← Nat.sub_add_cancel hp,scale_succ]
    linarith
  exact ⟨J,hp,hl,hj,count hr h5 hq hl⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rim.Band
end
