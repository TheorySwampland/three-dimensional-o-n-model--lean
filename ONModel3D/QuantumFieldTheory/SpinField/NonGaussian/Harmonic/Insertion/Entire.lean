module

public import NonzeroQFT.InsertionGraph

/-! Squared logarithmic growth per insertion still gives entire vectors. A fourth logarithmic power is absorbed by the factorial, also after any fixed finite shift. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Insertion

open Filter
open scoped Topology
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {B : ℝ} {k : ℕ}

theorem log_decay (a b : ℝ) :
    Tendsto (fun n : ℕ => b * Real.log (a + n)^4 / n) atTop (𝓝 0) := by
  have hs : Tendsto (fun n : ℕ => a+(n:ℝ)) atTop atTop := by
    refine tendsto_atTop.mpr fun y => ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (y-a)] with n hn
    linarith
  have ht := (Real.tendsto_pow_log_div_mul_add_atTop 1 (-a) 4 one_ne_zero).comp hs
  simpa only [Function.comp_apply,one_mul,add_right_comm a _ (-a),add_neg_cancel,zero_add,
    mul_div_assoc,mul_zero] using ht.const_mul b

theorem entire {u : ℕ → H} (hb : 1 ≤ B)
    (hu : ∀ n : ℕ, ‖u n‖ ≤
      (B * Real.log (Real.exp 1 + (n:ℝ) + k)^2)^(n+k)) (m : ℕ) (z : ℂ) :
    Summable (fun n : ℕ => ‖(z^n / (n.factorial:ℂ)) • u (n+m)‖) := by
  have hg := summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  refine hg.of_norm_bounded_eventually_nat ?_
  let r := ‖z‖
  have hr : 0 ≤ r := norm_nonneg _
  let a := Real.exp 1 + m + k
  filter_upwards [eventually_ge_atTop (1+m+k),
    (log_decay a (r * Real.exp 1 * B^2)).eventually_le_const (show 0 < (1:ℝ)/2 by norm_num)]
    with n hn ht
  have hn' : 0 < n := by omega
  have hp : (0:ℝ) < n := by positivity
  have hh : (0:ℝ) < n.factorial := by positivity
  have hfac : (n:ℝ)^n / n.factorial ≤ Real.exp 1 ^ n := by
    rw [← Real.exp_mul_natCast,one_mul]
    exact Real.pow_div_factorial_le_exp _ hp.le _
  have hw : r^n / n.factorial ≤ (r * Real.exp 1 / (n:ℝ))^n := by
    rw [div_pow,mul_pow,div_le_div_iff₀ hh (by positivity),mul_assoc]
    exact mul_le_mul_of_nonneg_left ((div_le_iff₀ hh).mp hfac) (by positivity)
  have he : Real.exp 1 + ((n+m:ℕ):ℝ) + k = a + n := by unfold a; push_cast; ring
  let D := B * Real.log (a+n)^2
  have hL : 1 ≤ Real.log (a+n) := by
    apply (Real.le_log_iff_exp_le (by unfold a; positivity)).mpr
    unfold a
    linarith only [Nat.cast_nonneg (α := ℝ) m,Nat.cast_nonneg (α := ℝ) k,hp]
  have hd : 1 ≤ D := one_le_mul_of_one_le_of_one_le hb (one_le_pow₀ hL)
  have hu' : ‖u (n+m)‖ ≤ D^(2*n) := by
    have ht := hu (n+m)
    rw [he] at ht
    exact ht.trans (pow_le_pow_right₀ hd (by omega))
  have hm : r * Real.exp 1 / (n:ℝ) * D^2 ≤ 1/2 := by
    refine le_trans (le_of_eq ?_) ht
    unfold D
    ring
  rw [Real.norm_of_nonneg (norm_nonneg _),norm_smul,norm_div,norm_pow,Complex.norm_natCast]
  exact (mul_le_mul hw hu' (norm_nonneg _) (by positivity)).trans
    (by rw [pow_mul,← mul_pow]; exact pow_le_pow_left₀ (by positivity) hm _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Insertion
end
