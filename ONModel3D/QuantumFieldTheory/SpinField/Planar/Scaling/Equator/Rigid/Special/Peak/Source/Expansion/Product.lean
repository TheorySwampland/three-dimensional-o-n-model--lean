module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Expansion.Series
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A factor of two in the parameter pays for a Cauchy
product, with no loss in the price of the coefficients.
Multiplication by a linear source costs no radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Expansion

open Filter Real Set Finset
open scoped Topology

variable {K B : ℝ} {f g : ℝ → ℝ}

theorem Series.times (h : Series K f) : Series K (fun t => t*f t) := by
  have hk := h.nonneg
  obtain ⟨c,hc,ht⟩ := h
  let d : ℕ → ℝ := fun n => Nat.casesOn n 0 c
  refine ⟨d,?_,fun t hh => ?_⟩
  · rintro (_ | n)
    · simpa [d] using hk
    exact hc n
  rw [← hasSum_nat_add_iff' 1,sum_range_one]
  change HasSum (fun n => c n * t^(n+1)) (t*f t - 0*t^0)
  rw [zero_mul,sub_zero]
  exact ((ht t hh).mul_left t).congr_fun fun n => by rw [pow_succ]; ring

theorem Series.affine (h : Series K f) (a b : ℝ) :
    Series ((|a|+|b|)*K) (fun t => (a+t*b)*f t) := by
  rw [add_mul]
  exact ((h.scale a).add (h.times.scale b)).congr fun _ _ => by ring

theorem Series.narrow (h : Series K f) : Series K (fun t => f (t/2)) := by
  obtain ⟨c,hc,ht⟩ := h
  refine ⟨fun n => c n/2^n,fun n => ?_,fun t hh => ?_⟩
  · rw [abs_div,abs_of_pos (by positivity : 0 < (2:ℝ)^n)]
    exact (div_le_self (abs_nonneg _) (one_le_pow₀ (by norm_num))).trans (hc n)
  exact (ht _ (by rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]; linarith only [hh] :
    |t/2| < 1)).congr_fun fun n => by rw [div_pow]; ring

theorem Series.product (h : Series K f) (k : Series B g) :
    Series (K*B) (fun t => f (t/2) * g (t/2)) := by
  have hk := h.nonneg
  have hb := k.nonneg
  obtain ⟨c,hc,ht⟩ := h
  obtain ⟨d,hd,hs⟩ := k
  let a (n : ℕ) := (∑ j ∈ antidiagonal n, c j.1 * d j.2) / 2^n
  refine ⟨a,fun n => ?_,fun t hh => ?_⟩
  · unfold a
    rw [abs_div,abs_of_pos (by positivity : 0 < (2:ℝ)^n),
      div_le_iff₀ (by positivity)]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun _ => K*B) ?_).trans ?_)
    · intro j _
      rw [abs_mul]
      exact mul_le_mul (hc _) (hd _) (abs_nonneg _) hk
    rw [sum_const,nsmul_eq_mul,Nat.card_antidiagonal,mul_comm]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast (show n+1 ≤ 2^n from Nat.lt_two_pow_self))
      (mul_nonneg hk hb)
  have hu : |t/2| < 1 := by rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]; linarith only [hh]
  have hn (v : ℕ → ℝ) (Q : ℝ) (hv : ∀ n, |v n| ≤ Q) : Summable (fun n => ‖v n * (t/2)^n‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ ((summable_geometric_of_lt_one (abs_nonneg _) hu).mul_left Q)
    intro n
    rw [Real.norm_eq_abs,abs_mul,abs_pow]
    exact mul_le_mul_of_nonneg_right (hv n) (by positivity)
  have hp := hn c K hc
  have hq := hn d B hd
  change HasSum _ (f (t/2) * g (t/2))
  rw [← (ht _ hu).tsum_eq,← (hs _ hu).tsum_eq,
    tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hp hq]
  refine (summable_norm_sum_mul_antidiagonal_of_summable_norm hp hq).of_norm.hasSum.congr_fun
    fun n => ?_
  unfold a
  rw [div_eq_mul_inv,sum_mul,sum_mul]
  refine sum_congr rfl fun j hj => ?_
  rw [← mem_antidiagonal.mp hj,pow_add,pow_add,div_pow,div_pow]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Expansion
end
