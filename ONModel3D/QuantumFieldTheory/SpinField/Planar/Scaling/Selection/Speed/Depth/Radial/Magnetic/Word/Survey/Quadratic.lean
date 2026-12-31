module

import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Direction

/-! The integer gap in a quadratic annulus exceeds each fixed
multiple of the zoom eventually. This absorbs the polynomial
loss even for an arbitrarily prescribed exponential precision. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey

open Filter
open scoped Topology

theorem gap_zoom (d n : ℕ) :
    ∀ᶠ j : ℕ in atTop, n*j ≤ (max 1 j)^2/(d+1) := by
  filter_upwards [eventually_ge_atTop 1,eventually_ge_atTop (n*(d+1))] with j hj hj'
  rw [max_eq_right hj,Nat.le_div_iff_mul_le (Nat.succ_pos _),sq,mul_right_comm]
  exact Nat.mul_le_mul_right _ hj'

theorem gap_exp {c B : ℝ} (hc : 0 < c) (hB : 0 < B) (d : ℕ) :
    ∀ᶠ j : ℕ in atTop,
      Real.exp (-(c * (((max 1 j)^2/(d+1) : ℕ):ℝ))) ≤ (B⁻¹)^j := by
  obtain ⟨n,hn⟩ := exists_nat_gt (Real.log B / c)
  have he := (div_lt_iff₀ hc).mp hn
  filter_upwards [gap_zoom d n] with j hj
  rw [inv_pow,← Real.exp_log hB,← Real.exp_natCast_mul,← Real.exp_neg,Real.exp_le_exp,neg_le_neg_iff]
  have hh : (n:ℝ)*j ≤ (((max 1 j)^2/(d+1) : ℕ):ℝ) := by exact_mod_cast hj
  exact (mul_le_mul_of_nonneg_left he.le (Nat.cast_nonneg j)).trans
    ((show (j:ℝ)*(n*c) = c*(n*j) by ring).le.trans
      (mul_le_mul_of_nonneg_left hh hc.le))

theorem gap_small {c C B : ℝ} (hc : 0 < c) (hC : 0 ≤ C) (hB : 1 ≤ B) (k : ℕ) :
    ∀ᶠ j : ℕ in atTop,
      4*(2*(C*(1+((max 1 j : ℕ):ℝ)^2)^2 *
        Real.exp (-(c * (((max 1 j)^2/(4*(k+1)) : ℕ):ℝ))))) ≤ (B⁻¹)^j := by
  have hb := zero_lt_one.trans_le hB
  have hp := (tendsto_pow_const_mul_const_pow_of_lt_one 4
    (by norm_num : (0:ℝ) ≤ 2⁻¹) (by norm_num)).const_mul (32*C)
  rw [mul_zero] at hp
  have he := gap_exp hc (show 0 < 2*B by positivity) (4*k+3)
  rw [show 4*k+3+1 = 4*(k+1) by ring] at he
  filter_upwards [he,eventually_ge_atTop 1,hp.eventually (gt_mem_nhds zero_lt_one)]
    with j hj hj' hj''
  have hs : (1+(j:ℝ)^2)^2 ≤ (2*(j:ℝ)^2)^2 := by
    rw [two_mul]
    exact pow_le_pow_left₀ (by positivity)
      (add_le_add (one_le_pow₀ (by exact_mod_cast hj')) le_rfl) _
  rw [max_eq_right hj'] at hj ⊢
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul
    (mul_le_mul_of_nonneg_left hs hC) hj (Real.exp_pos _).le (by positivity))
      (by norm_num : (0:ℝ) ≤ 2)) (by norm_num : (0:ℝ) ≤ 4)) ?_
  rw [mul_inv,mul_pow]
  refine le_trans ?_ (mul_le_of_le_one_left (by positivity) hj''.le)
  exact (by ring : _ = _).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey
end
