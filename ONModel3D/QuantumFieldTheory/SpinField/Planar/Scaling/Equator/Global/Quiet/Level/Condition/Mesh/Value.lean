module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Condition.Mesh.Power
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The polynomial cost of the moment is absorbed by increasing
the order of classical decay. The order is uniform in the spacing
and in the prescribed range of gaps. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Mesh

open Filter

variable {C D τ p : ℝ}

theorem absorb (hτ : τ < 1) (hC : 0 ≤ C) (hD : 0 ≤ D) (hp : 0 < p) (k : ℕ) :
    ∃ l : ℕ, ∀ᶠ M : ℝ in atTop, ∀ b : ℝ, M^(-τ) ≤ b → 0 < M ∧ 0 < b ∧
      1/(M*b)^l ≤ 1/(M*b)^k ∧ C*(1+D*M^2)*(1/(M*b)^l)^p ≤ 1/(M*b)^k := by
  obtain ⟨r,hr⟩ := threshold hτ (C*(1+D)) 1 k
  obtain ⟨n,hn⟩ := exists_nat_ge (((r+k:ℕ):ℝ)/p)
  let l := n+k
  have he : ((r+k:ℕ):ℝ) ≤ l*p :=
    ((div_le_iff₀ hp).mp hn).trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (show n ≤ l by unfold l; omega)) hp.le)
  refine ⟨l,?_⟩
  filter_upwards [hr 1] with M h b hb
  obtain ⟨hm,h₁,_,hv,_,_⟩ := h b hb
  have hM := zero_lt_one.trans_le hm
  have hb' : 0 < b := (Real.rpow_pos_of_pos hM _).trans_le hb
  have hl : 1 ≤ M*b := by linarith only [h₁]
  have hx : C*(1+D*M^2) ≤ (M*b)^r := by
    refine le_trans ?_ (hv.trans (pow_le_pow_left₀ (by positivity)
      (div_le_self (by positivity) (by norm_num)) r))
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hC
    rw [add_mul,one_mul]
    exact add_le_add (one_le_pow₀ hm)
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hm (by decide : 2 ≤ 6)) hD)
  have hy : (M*b)^r * (M*b)^k ≤ ((M*b)^l)^p := by
    rw [← pow_add,← Real.rpow_natCast,← Real.rpow_natCast (M*b) l,← Real.rpow_mul (by positivity)]
    exact Real.rpow_le_rpow_of_exponent_le hl he
  refine ⟨hM,hb',one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ hl (show k ≤ l by unfold l; omega)),?_⟩
  rw [Real.div_rpow zero_le_one (by positivity),Real.one_rpow,← mul_div_assoc,mul_one,
    div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact (mul_le_mul_of_nonneg_right hx (by positivity)).trans hy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Mesh
