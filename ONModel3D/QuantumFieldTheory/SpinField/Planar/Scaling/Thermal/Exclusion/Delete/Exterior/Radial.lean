module

public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Along a ray the Cauchy form of the Taylor remainder retains the
distance to the intermediate point. The resulting power cancels the
common singular power in the derivative estimates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Radial

open Set Filter
open scoped Topology
variable {f : ℝ → ℝ} {a x d M : ℝ} {n : ℕ}

/-- All these derivatives have the same growth exponent. -/
structure Growth (f : ℝ → ℝ) (a d M : ℝ) (n : ℕ) : Prop where
  smooth : ∀ y ∈ Ioc 0 a, ContDiffAt ℝ (n + 1 : ℕ) f y
  bound : ∀ k : ℕ, k ≤ n + 1 → ∀ y ∈ Ioc 0 a,
    |iteratedDeriv k f y| ≤ M * y ^ (-d)

def cost (a d M : ℝ) (n : ℕ) := ((n + 1 : ℕ) : ℝ) * (M * a ^ (-d)) + M

theorem cost_pos (ha : 0 < a) (hM : 0 < M) (d : ℝ) (n : ℕ) :
    0 < cost a d M n := by unfold cost; positivity

private theorem small (hx : 0 < x) (hxa : x < a) {y : ℝ} (hy : y ∈ uIcc a x) :
    y ∈ Ioc 0 a := by
  rw [uIcc_of_ge hxa.le] at hy
  exact ⟨hx.trans_le hy.1,hy.2⟩

private theorem poly (hf : Growth f a d M n) (ha : a ≤ 1) (hx : 0 < x) (hxa : x < a) :
    |taylorWithinEval f n (uIcc a x) a x| ≤ ((n + 1 : ℕ) : ℝ) * (M * a ^ (-d)) := by
  have hd := uniqueDiffOn_uIcc hxa.ne'
  have ht : |x - a| ≤ 1 := by rw [abs_sub_comm,abs_of_pos (sub_pos.mpr hxa)]; linarith
  have h₀ : a ∈ Ioc 0 a := ⟨hx.trans hxa,le_rfl⟩
  rw [taylor_within_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  conv_rhs => rw [← Finset.card_range (n + 1),← nsmul_eq_mul,← Finset.sum_const]
  refine Finset.sum_le_sum fun k hk => ?_
  have hk' := (Finset.mem_range.mp hk).le
  have hc : ContDiffAt ℝ k f a := (hf.smooth a h₀).of_le (by exact_mod_cast hk')
  rw [smul_eq_mul,iteratedDerivWithin_eq_iteratedDeriv hd hc left_mem_uIcc,
    abs_mul,abs_mul,abs_inv,Nat.abs_cast,abs_pow]
  refine (mul_le_of_le_one_left (abs_nonneg _) ?_).trans (hf.bound k hk' a h₀)
  exact (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (abs_nonneg _) ht)).trans
    (inv_le_one_of_one_le₀ (by exact_mod_cast (show 1 ≤ k.factorial from Nat.factorial_pos k)))

private theorem remainder (hf : Growth f a d M n) (ha : a ≤ 1) (hM : 0 ≤ M)
    (hn : d ≤ n) (hx : 0 < x) (hxa : x < a) :
    |f x - taylorWithinEval f n (uIcc a x) a x| ≤ M := by
  have hd := uniqueDiffOn_uIcc hxa.ne'
  have hi : ContDiffOn ℝ (n + 1 : ℕ) f (uIcc a x) :=
    fun _ h => (hf.smooth _ (small hx hxa h)).contDiffWithinAt
  have hj : ContDiffOn ℝ n f (uIcc a x) := hi.of_le (by exact_mod_cast Nat.le_succ n)
  have hD := hi.differentiableOn_iteratedDerivWithin (m := n) (by exact_mod_cast n.lt_succ_self) hd
  obtain ⟨y,hy,he⟩ := taylor_mean_remainder_cauchy hxa.ne' hj (hD.mono uIoo_subset_uIcc_self)
  have hm := uIoo_subset_uIcc_self hy
  have hy' := small hx hxa hm
  have hpow : |x - y| ^ n ≤ y ^ d := by
    have hxy : x ≤ y := by rw [uIcc_of_ge hxa.le] at hm; exact hm.1
    have hv : |x - y| ≤ y := by rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hxy)]; linarith
    refine (pow_le_pow_left₀ (abs_nonneg _) hv n).trans ?_
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hy'.1 (hy'.2.trans ha) hn
  rw [he,iteratedDerivWithin_eq_iteratedDeriv hd (hf.smooth y hy') hm,
    abs_mul,abs_div,abs_mul,abs_pow,Nat.abs_cast]
  have hb : |x - a| ≤ 1 := by rw [abs_sub_comm,abs_of_pos (sub_pos.mpr hxa)]; linarith
  refine (mul_le_of_le_one_right (by positivity) hb).trans ?_
  refine (div_le_self (by positivity)
    (by exact_mod_cast (show 1 ≤ n.factorial from Nat.factorial_pos n))).trans ?_
  have hp := Real.rpow_pos_of_pos hy'.1 d
  refine (mul_le_mul (hf.bound (n+1) le_rfl y hy') hpow (by positivity)
    (mul_nonneg hM (Real.rpow_pos_of_pos hy'.1 _).le)).trans_eq ?_
  rw [Real.rpow_neg hy'.1.le,mul_assoc,inv_mul_cancel₀ hp.ne',mul_one]

theorem Growth.bounded (hf : Growth f a d M n) (ha : a ≤ 1) (hM : 0 ≤ M)
    (hn : d ≤ n) (hx : 0 < x) (hxa : x < a) : |f x| ≤ cost a d M n := by
  let p := taylorWithinEval f n (uIcc a x) a x
  exact (congrArg abs (show f x = p + (f x - p) by ring)).trans_le
    ((abs_add_le ..).trans (add_le_add (poly hf ha hx hxa) (remainder hf ha hM hn hx hxa)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Radial
end
