module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The outer boxes and the two shoulder chains have the same
geometric ratio after raising their heights to a fixed power. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Shoulder.Rate

open Real Filter
open scoped Topology

private theorem dyadic {q s : ℝ} (hq : 0 ≤ q) (hs : 0 < s) :
    HasSum (fun j : ℕ => (q/2^j)^s) (q^s * (1-(1/2:ℝ)^s)⁻¹) := by
  have h₁ : 0 ≤ (1/2:ℝ) := by norm_num
  have h₂ := rpow_lt_one h₁ (by norm_num) hs
  refine ((hasSum_geometric_of_lt_one (rpow_nonneg h₁ _) h₂).mul_left (q^s)).congr_fun
    (fun j => ?_)
  rw [show q/2^j = q*(1/2)^j by rw [div_pow,one_pow,mul_one_div],
    mul_rpow hq (pow_nonneg h₁ _),← rpow_natCast_mul h₁,← rpow_mul_natCast h₁,mul_comm (j:ℝ)]

theorem tail {C q s : ℝ} {f : ℕ → ℝ} (hq : 0 < q) (hs : 0 < s)
    (hf : Tendsto f atTop (𝓝 0))
    (hd : ∀ n : ℕ, f n - f (n+1) ≤ C*(q/2^n)^s) :
    f 0 ≤ C/(1-(1/2:ℝ)^s)*q^s := by
  have hi (n : ℕ) : f 0 ≤ f n + ∑ j ∈ Finset.range n, C*(q/2^j)^s := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      linarith only [ih,hd n]
  have h := ge_of_tendsto' (hf.add ((dyadic hq.le hs).mul_left C).tendsto_sum_nat) hi
  exact h.trans_eq (by ring)

theorem nodes {M ε L ν : ℝ} (hM : 0 ≤ M) (he : 0 < ε) (hL : 0 < L) (hν : 0 < ν)
    (N : ℕ) :
    (∑ j ∈ Finset.range N, (2*M*(Real.sqrt ε*L/2^j)/L)^(ν/4)) ≤
      (2*M)^(ν/4)/(1-(1/2:ℝ)^(ν/4))*ε^(ν/8) := by
  have heq (j : ℕ) : 2*M*(Real.sqrt ε*L/2^j)/L = 2*M*Real.sqrt ε/2^j := by
    field_simp
  simp only [heq]
  have hd := dyadic (show 0 ≤ 2*M*Real.sqrt ε by positivity) (show 0 < ν/4 by positivity)
  refine (hd.summable.sum_le_tsum (Finset.range N) (fun j _ => by positivity)).trans_eq ?_
  rw [hd.tsum_eq,mul_rpow (by positivity) (by positivity),sqrt_eq_rpow,
    ← rpow_mul he.le,show (1/2:ℝ)*(ν/4) = ν/8 by ring]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Shoulder.Rate
end
