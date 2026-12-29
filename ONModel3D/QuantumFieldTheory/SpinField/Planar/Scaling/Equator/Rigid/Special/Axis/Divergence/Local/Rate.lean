module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Local.Product
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-! For tests of Gevrey order two the optimal number of derivatives makes
the local error a stretched exponential of the radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Local

open Filter Finset
open scoped Topology Nat

def Gevrey (a : ℕ → ℝ) (A : ℝ) : Prop := ∀ j, a j ≤ A^(j+1) * (j ! : ℝ)^2

/-- The number of derivatives used at the radius b. -/
def order (b : ℝ) : ℕ := ⌈b^(-(1/3:ℝ))⌉₊

variable {a : ℕ → ℝ} {A b τ : ℝ} {n : ℕ}

theorem order_low (b : ℝ) : b^(-(1/3:ℝ)) ≤ order b := Nat.le_ceil _

theorem order_small : Tendsto (fun b : ℝ => ((order b+1:ℕ):ℝ)^2 * b) (𝓝[>] 0) (𝓝 0) := by
  have hs : Tendsto (fun b : ℝ => 9 * b^(1/3:ℝ)) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous fun b : ℝ => 9 * b^(1/3:ℝ) :=
      continuous_const.mul (Real.continuous_rpow_const (by norm_num))
    have hh := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    rwa [Real.zero_rpow (by norm_num),mul_zero] at hh
  refine squeeze_zero' (eventually_mem_nhdsWithin.mono fun b hb => ?_) ?_ hs
  · exact mul_nonneg (by positivity) (le_of_lt hb)
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with b hb
  have h₁ : 1 ≤ b^(-(1/3:ℝ)) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hb.1 hb.2.le (by norm_num)
  have h₂ : ((order b+1:ℕ):ℝ) ≤ 3 * b^(-(1/3:ℝ)) := by
    have := (Nat.ceil_lt_add_one (zero_le_one.trans h₁)).le
    push_cast
    unfold order
    linarith only [this,h₁]
  have h₃ : (b^(-(1/3:ℝ)))^2 * b = b^(1/3:ℝ) := by
    rw [← Real.rpow_natCast,← Real.rpow_mul hb.1.le]
    nth_rewrite 2 [← Real.rpow_one b]
    rw [← Real.rpow_add hb.1]
    norm_num
  have hb' := hb.1.le
  calc
    _ ≤ (3 * b^(-(1/3:ℝ)))^2 * b := by gcongr
    _ = _ := by rw [mul_pow,mul_assoc,h₃]; norm_num

private theorem factorial_bound (n : ℕ) : ((n+1)! : ℝ) ≤ ((n+1:ℕ):ℝ)^(n+1) := by
  exact_mod_cast Nat.factorial_le_pow (n+1)

private theorem count_bound (n : ℕ) : ((n+1:ℕ):ℝ) ≤ 2^(n+1) := by
  exact_mod_cast (Nat.lt_two_pow_self (n := n+1)).le

theorem error_power (hA : 0 ≤ A) (hb : 0 ≤ b) (hτ : 0 < τ) (ha : Gevrey a A) (n : ℕ) :
    error a n b τ ≤ 4 * Real.exp 1 * A * (2 * ((n+1:ℕ):ℝ)^2 * b * max A τ⁻¹)^(n+1) := by
  let N : ℝ := ((n+1:ℕ):ℝ)
  let Q := max A τ⁻¹
  have hN : 1 ≤ N := by simp [N]
  have hQ : 0 < Q := lt_max_of_lt_right (inv_pos.mpr hτ)
  have hAQ : A ≤ Q := le_max_left _ _
  have hτQ : τ⁻¹ ≤ Q := le_max_right _ _
  have hf := factorial_bound n
  have hc := count_bound n
  have hfac : ((n+1)! : ℝ) = N * n ! := by simp [N,Nat.factorial_succ]
  have h₁ : (N*b)^(n+1) / n ! * a (n+1) ≤ A * (2*N^2*b*Q)^(n+1) := by
    calc
      _ ≤ (N*b)^(n+1) / n ! * (A^(n+1+1) * ((n+1)! : ℝ)^2) := by gcongr; exact ha _
      _ = A * ((N*b)^(n+1) * A^(n+1) * (N * ((n+1)! : ℝ))) := by
        rw [sq,hfac]
        field_simp
        ring
      _ ≤ A * ((N*b)^(n+1) * Q^(n+1) * (2^(n+1) * N^(n+1))) := by gcongr
      _ = _ := by rw [← mul_pow,← mul_pow,← mul_pow]; ring
  have h₂ : (N*b/τ)^(n+1) * ∑ j ∈ range (n+1), τ^j / j ! * a j ≤ A * (2*N^2*b*Q)^(n+1) := by
    have hs : ∑ j ∈ range (n+1), τ^j / j ! * a j ≤ N * (A * (max 1 (τ*A) * N)^(n+1)) := by
      have hj (j : ℕ) (hj : j ∈ range (n+1)) :
          τ^j / j ! * a j ≤ A * (max 1 (τ*A) * N)^(n+1) := by
        have hj' : j ≤ n+1 := (mem_range.mp hj).le
        have hjf : (j ! : ℝ) ≤ N^j := by
          refine (show (j ! : ℝ) ≤ (j:ℝ)^j by exact_mod_cast Nat.factorial_le_pow j).trans ?_
          exact pow_le_pow_left₀ (Nat.cast_nonneg j) (Nat.cast_le.mpr hj') j
        calc
          _ ≤ τ^j / j ! * (A^(j+1) * (j ! : ℝ)^2) := by gcongr; exact ha _
          _ = A * ((τ*A)^j * j !) := by rw [mul_pow,pow_succ]; field_simp
          _ ≤ A * ((max 1 (τ*A))^j * N^j) := by gcongr; exact le_max_right _ _
          _ = A * (max 1 (τ*A) * N)^j := by rw [mul_pow]
          _ ≤ _ := by
            gcongr
            exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) hN
      refine (sum_le_card_nsmul _ _ _ hj).trans_eq ?_
      rw [card_range,nsmul_eq_mul]
    have hq : max 1 (τ*A) = τ * Q := by
      rw [mul_max_of_nonneg _ _ hτ.le,mul_inv_cancel₀ hτ.ne',max_comm]
    calc
      _ ≤ (N*b/τ)^(n+1) * (N * (A * (max 1 (τ*A) * N)^(n+1))) := by gcongr
      _ ≤ (N*b/τ)^(n+1) * (2^(n+1) * (A * (max 1 (τ*A) * N)^(n+1))) := by gcongr
      _ = A * ((N*b/τ) * 2 * (max 1 (τ*A) * N))^(n+1) := by rw [mul_pow,mul_pow]; ring
      _ = _ := by rw [hq]; congr 2; field_simp
  rw [error]
  have he := Real.exp_pos 1
  calc
    _ ≤ 2 * Real.exp 1 * (A * (2*N^2*b*Q)^(n+1) + A * (2*N^2*b*Q)^(n+1)) := by gcongr
    _ = _ := by ring

theorem error_rate (hA : 0 ≤ A) (hτ : 0 < τ) (ha : Gevrey a A) :
    ∀ᶠ b in 𝓝[>] (0:ℝ), error a (order b) b τ ≤ 4 * Real.exp 1 * A * Real.exp (-(b^(-(1/3:ℝ)))) := by
  let Q := max A τ⁻¹
  have hQ : 0 < Q := lt_max_of_lt_right (inv_pos.mpr hτ)
  have ht : Tendsto (fun b : ℝ => 2*Q*(((order b+1:ℕ):ℝ)^2 * b)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using order_small.const_mul (2*Q)
  filter_upwards [ht.eventually_le_const (Real.exp_pos (-1)),self_mem_nhdsWithin] with b hb hb'
  have hp : 0 ≤ b := le_of_lt hb'
  refine (error_power hA hp hτ ha (order b)).trans ?_
  gcongr
  calc
    _ ≤ (Real.exp (-1))^(order b+1) := by
      refine pow_le_pow_left₀ (by positivity) (le_of_eq_of_le ?_ hb) _
      ring
    _ = Real.exp (-((order b+1:ℕ):ℝ)) := by rw [← Real.exp_natCast_mul]; ring_nf
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      push_cast
      linarith only [order_low b]

/-- The smearing polynomial has uniformly bounded total weight. -/
theorem polynomial_bound (hA : 0 ≤ A) (ha : Gevrey a A) (m : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ b in 𝓝[>] (0:ℝ), ∑ j ∈ range (order b+1), b^j / j ! * a (j+m) ≤ B := by
  let D := A^(m+1) * 4^m * (m ! : ℝ)^2
  refine ⟨D*2,by positivity,?_⟩
  have ht : Tendsto (fun b : ℝ => 4*A*(((order b+1:ℕ):ℝ)^2 * b)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using order_small.const_mul (4*A)
  filter_upwards [ht.eventually_le_const (by norm_num : (0:ℝ) < 1/2),self_mem_nhdsWithin] with b hb hb'
  have hp : 0 ≤ b := le_of_lt hb'
  have hj (j : ℕ) (hj : j ∈ range (order b+1)) : b^j / j ! * a (j+m) ≤ D * (1/2:ℝ)^j := by
    have hj' : j ≤ order b+1 := (mem_range.mp hj).le
    have h₁ : ((j+m)! : ℝ) ≤ 2^(j+m) * j ! * m ! := by
      have hc : (j+m)! = (j+m).choose m * j ! * m ! := (Nat.add_choose_mul_factorial_mul_factorial j m).symm
      rw [hc]
      push_cast
      gcongr
      exact_mod_cast Nat.choose_le_two_pow (j+m) m
    have h₂ : (j ! : ℝ) ≤ (((order b+1:ℕ):ℝ)^2)^j := by
      refine (show (j ! : ℝ) ≤ (j:ℝ)^j by exact_mod_cast Nat.factorial_le_pow j).trans ?_
      gcongr
      refine (show (j:ℝ) ≤ ((order b+1:ℕ):ℝ) by exact_mod_cast hj').trans ?_
      exact le_self_pow₀ (by simp) two_ne_zero
    calc
      _ ≤ b^j / j ! * (A^(j+m+1) * ((j+m)! : ℝ)^2) := by gcongr; exact ha _
      _ ≤ b^j / j ! * (A^(j+m+1) * (2^(j+m) * j ! * m !)^2) := by gcongr
      _ = D * ((4*A*b)^j * j !) := by
        have h4 : ((2:ℝ)^(j+m))^2 = 4^j * 4^m := by
          rw [← pow_mul,mul_comm,pow_mul,← pow_add]
          norm_num
        rw [mul_pow,mul_pow,h4,mul_pow,mul_pow]
        unfold D
        field_simp
        ring
      _ ≤ D * ((4*A*b)^j * (((order b+1:ℕ):ℝ)^2)^j) := by gcongr
      _ = D * (4*A*(((order b+1:ℕ):ℝ)^2*b))^j := by rw [← mul_pow]; ring_nf
      _ ≤ _ := by gcongr
  refine (sum_le_sum hj).trans ?_
  rw [← mul_sum]
  gcongr
  exact (summable_geometric_two.sum_le_tsum _ fun _ _ => by positivity).trans_eq tsum_geometric_two

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Local
end
