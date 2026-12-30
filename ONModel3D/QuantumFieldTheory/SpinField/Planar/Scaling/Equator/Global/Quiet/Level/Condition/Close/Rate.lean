module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Condition.Close.Collar
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Condition.Mesh.Power
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The number of interpolation steps and both square roots cost
only an increase in the order of the required angle bound. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Close

open Filter

variable {C Δ τ : ℝ}

theorem rate (hτ : τ < 1) (hΔ : 0 < Δ) (hC : 0 ≤ C) (K : ℝ) (k : ℕ) :
    ∃ l : ℕ, ∀ᶠ M : ℝ in atTop, ∀ b : ℝ, M^(-τ) ≤ b →
      let t := 1/(M*b)^l
      let N := ⌊C*M^(3-Δ)⌋₊ + 1
      0 < M ∧ 0 < b ∧ 0 < t ∧ t ≤ 1 ∧
        2 * (6 * √(error N t K)) ≤ 1/(M*b)^k := by
  let V := 288 * (1 + (C+1) * price K)
  obtain ⟨p,hp⟩ := Mesh.threshold hτ V 1 k
  refine ⟨p+k*2,?_⟩
  filter_upwards [hp 1] with M h b hb
  obtain ⟨h₁,h₂,_,h₃,_,_⟩ := h b hb
  have hm := zero_lt_one.trans_le h₁
  have hb' := (Real.rpow_pos_of_pos hm _).trans_le hb
  have hL : 1 ≤ M*b := by linarith only [h₂]
  have hv := h₃.trans (pow_le_pow_left₀ (by positivity)
    (div_le_self (mul_nonneg hm.le hb'.le) (by norm_num)) p)
  intro t N
  have hN : (N:ℝ) ≤ (C+1)*M^6 := by
    have hk : M^(3-Δ) ≤ M^(6:ℕ) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le h₁ (by push_cast; linarith only [hΔ])
    rw [add_mul,one_mul]
    unfold N
    push_cast
    exact add_le_add ((Nat.floor_le (by positivity)).trans
      (mul_le_mul_of_nonneg_left hk hC)) (one_le_pow₀ h₁)
  have hk := zero_lt_one.trans (price_one K)
  have he : 288*(1+N*price K) ≤ (M*b)^p := by
    refine le_trans ?_ hv
    unfold V
    linarith only [one_le_pow₀ h₁ (n := 6),mul_le_mul_of_nonneg_right hN hk.le]
  have ht : 0 < t := by unfold t; positivity
  refine ⟨hm,hb',ht,div_le_one_of_le₀ (one_le_pow₀ hL) (by positivity),?_⟩
  have hq : 288*(1+N*price K)*t ≤ (1/(M*b)^k)^2 := by
    refine (mul_le_mul_of_nonneg_right he ht.le).trans_eq ?_
    unfold t
    rw [pow_add,pow_mul,div_pow,one_pow,← mul_div_assoc,
      mul_div_mul_left _ _ (show (M*b)^p ≠ 0 by positivity)]
  rw [← sq_le_sq₀ (by positivity) (by positivity),mul_pow,mul_pow,
    Real.sq_sqrt (show 0 ≤ error N t K from by unfold error; positivity)]
  unfold error
  linarith only [hq]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Close
end
