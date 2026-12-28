module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Jump.Step

/-! A fixed minimum delay absorbs the comparison with an earlier
peak. After the maximum delay is known the sixth-power term can be
paid by one threshold for every such pair of radii. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote

open Filter
open Weak.Lower (allowance allowance_pos)
open Current.Twist.Row.Jump (ceiling discount)

theorem delay {c : ℝ} (hc : 0 < c) (d ξ H C : ℝ) (L M : ℕ) :
    ∃ a : ℕ, M ≤ 2^a ∧ ∀ b : ℕ, ∃ R > (0:ℝ), ∀ K ≥ R, ∀ i j : ℕ,
      j+a ≤ i → i ≤ j+b →
      ceiling c d ξ H (C*K) L (2^i) (2^j) ≤ K := by
  have hp := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)
  have ht := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/6)).comp hp
  obtain ⟨a,ha,hc'⟩ := ((tendsto_pow_atTop_atTop_of_one_lt (by decide : (1:ℕ) < 2)
    |>.eventually_ge_atTop M).and (ht.eventually_ge_atTop (discount c d ξ H L * C))).exists
  have he := allowance_pos hc
  refine ⟨a,ha,fun b => ⟨2/allowance c * ((2:ℝ)^b)^6,by positivity,?_⟩⟩
  intro K hK i j hi hj
  have hK' : 0 < K := (show 0 < 2/allowance c * ((2:ℝ)^b)^6 by positivity).trans_le hK
  have hmin : (2:ℝ)^a ≤ (2:ℝ)^i / (2:ℝ)^j := by
    rw [le_div_iff₀ (by positivity),mul_comm,← pow_add]
    exact pow_le_pow_right₀ one_le_two hi
  have hmax : (2:ℝ)^i / (2:ℝ)^j ≤ (2:ℝ)^b := by
    rw [div_le_iff₀ (by positivity),mul_comm,← pow_add]
    exact pow_le_pow_right₀ one_le_two hj
  have hv : discount c d ξ H L * C ≤ ((2:ℝ)^i / (2:ℝ)^j)^(1/6:ℝ) :=
    le_trans hc' (Real.rpow_le_rpow (by positivity) hmin (by positivity))
  rw [ceiling,max_le_iff]
  simp only [Nat.cast_pow,Nat.cast_two]
  refine ⟨(mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hmax 6)
    (by positivity)).trans hK,?_⟩
  rw [Real.rpow_neg (by positivity)]
  refine le_trans (le_of_eq ?_) (mul_le_of_le_one_left hK'.le
    ((div_le_one (by positivity : 0 < ((2:ℝ)^i / (2:ℝ)^j)^(1/6:ℝ))).mpr hv))
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote
