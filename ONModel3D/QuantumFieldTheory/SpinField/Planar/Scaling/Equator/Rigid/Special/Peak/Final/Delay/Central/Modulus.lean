module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Variation.Sample
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! An exponential loss in the scale parameter can be replaced by an arbitrarily
small power loss in the modulus. The degree is chosen before the aperture. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Delay.Central

open Source.Expansion
open Filter Real Set
open scoped Topology

variable {K A H J t σ r b : ℝ} {u v w : ℝ → ℝ}

def Modulus (H A : ℝ) := ∀ {σ J : ℝ} {u : ℝ → ℝ},
  σ ∈ Ioc (0:ℝ) 1 → 0 ≤ J → Series (J*σ^(-H)) u →
    (∀ t : ℝ, |t| ≤ 1/2 → |u t| ≤ 2*J) →
    ∀ t : ℝ, |t| ≤ 1/2 → |u t-u 0| ≤ A * J * σ^(-(1/64:ℝ)) * |t|

theorem modulus (H : ℝ) : ∃ A ≥ (1:ℝ), Modulus H A := by
  obtain ⟨k,hk⟩ := exists_nat_gt (128*H)
  let n := k+2
  obtain ⟨C,hC,h⟩ := Variation.Jet.sample (n := n) (by unfold n; omega)
  have hc := zero_lt_one.trans_le hC
  refine ⟨24*C,by linarith only [hC],?_⟩
  intro σ J u hs hJ hu he t ht
  let r := σ^((1:ℝ)/128)/2
  have hp := hs.1
  have hr : 0 < r := by unfold r; positivity
  have hi : r ≤ 1/2 := div_le_div_of_nonneg_right
    (rpow_le_one hs.1.le hs.2 (by norm_num)) two_pos.le
  have hv := h hr hi (by positivity : 0 ≤ 2*J) (Variation.Jet.of_series hu) he
  have hn : H ≤ 1/128 * (n:ℝ) := by unfold n; push_cast; linarith only [hk]
  have hb : r^n ≤ σ^H := by
    refine (pow_le_pow_left₀ hr.le (div_le_self (by positivity) (by norm_num)) n).trans ?_
    rw [← rpow_mul_natCast hp.le]
    exact rpow_le_rpow_of_exponent_ge hp hs.2 hn
  have hy : J*σ^(-H)*r^n ≤ J := by
    refine (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ J*σ^(-H))).trans_eq ?_
    rw [mul_assoc,rpow_neg hp.le,inv_mul_cancel₀ (by positivity),mul_one]
  refine (hv.change ht).trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
  have hl : 2*J+J*σ^(-H)*r^n ≤ 3*J := by linarith only [hy]
  refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hl hc.le) (sq_nonneg _)) two_pos.le).trans_eq ?_
  unfold r
  rw [div_pow,← rpow_mul_natCast hp.le,rpow_neg hp.le]
  norm_num
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Delay.Central
end
