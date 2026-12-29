module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Algebra.Field.GeomSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Logarithmic dyadic time steps detect the scalar first absolute moment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Pulse

open Finset Real

/-- The dyadic step in logarithmic time. -/
def step (n : ℕ) : ℝ := log (1 + ((2:ℝ)^n)⁻¹)

/-- The squared scalar unitary increment weighted by the inverse dyadic step. -/
def cost (n : ℕ) (a : ℝ) : ℝ := (2:ℝ)^n * (2 - 2 * cos (step n * a))

theorem cost_nonneg (n : ℕ) (a : ℝ) : 0 ≤ cost n a :=
  mul_nonneg (by positivity) (sub_nonneg.mpr (mul_le_of_le_one_right two_pos.le (cos_le_one _)))

private theorem step_bounds (n : ℕ) :
    ((2:ℝ)^n)⁻¹ / 2 ≤ step n ∧ step n ≤ ((2:ℝ)^n)⁻¹ := by
  let u := ((2:ℝ)^n)⁻¹
  have hu : 0 < u := by unfold u; positivity
  have hu₁ : u ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)
  change u / 2 ≤ log (1 + u) ∧ log (1 + u) ≤ u
  constructor
  · refine le_trans ((le_div_iff₀ (by positivity)).2 ?_) (le_log_one_add_of_nonneg hu.le)
    nlinarith only [mul_nonneg hu.le (sub_nonneg.mpr hu₁),hu.le]
  · linarith only [log_le_sub_one_of_pos (x := 1+u) (by positivity)]

private theorem cost_sine (n : ℕ) (a : ℝ) :
    cost n a = (2:ℝ)^n * (4 * sin (step n * a / 2)^2) := by
  rw [cost,show step n * a = 2 * (step n * a / 2) by ring,cos_two_mul_eq_one_sub]
  ring

private theorem cost_quad_le (n : ℕ) (a : ℝ) : cost n a ≤ a^2 / (2:ℝ)^n := by
  have hs := step_bounds n
  have hnon : 0 ≤ step n := (by positivity : 0 ≤ ((2:ℝ)^n)⁻¹ / 2).trans hs.1
  have hsq := pow_le_pow_left₀ hnon hs.2 2
  calc
    cost n a = (2:ℝ)^n * (4 * sin (step n * a / 2)^2) := cost_sine n a
    _ ≤ (2:ℝ)^n * (4 * (step n * a / 2)^2) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left sin_sq_le_sq (by norm_num)) (by positivity)
    _ = (2:ℝ)^n * (step n)^2 * a^2 := by ring
    _ ≤ (2:ℝ)^n * (((2:ℝ)^n)⁻¹)^2 * a^2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (by positivity)) (sq_nonneg a)
    _ = a^2 / (2:ℝ)^n := by field_simp

private theorem dyadic_bracket {b : ℝ} (hb : 1 ≤ b) :
    ∃ k : ℕ, b ≤ (2:ℝ)^k ∧ (2:ℝ)^k ≤ 2*b := by
  have hex : ∃ n : ℕ, b ≤ (2:ℝ)^n := by
    obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt b (one_lt_two (α := ℝ))
    exact ⟨n,hn.le⟩
  refine ⟨Nat.find hex,Nat.find_spec hex,?_⟩
  cases h : Nat.find hex with
  | zero =>
    simp only [pow_zero]
    linarith only [hb]
  | succ j =>
    have hj : j < Nat.find hex := by rw [h]; exact Nat.lt_succ_self _
    have hlt : (2:ℝ)^j < b := lt_of_not_ge (Nat.find_min hex hj)
    rw [pow_succ]
    linarith only [hlt]

private theorem prefix_le (a : ℝ) (k : ℕ) :
    ∑ n ∈ range k, cost n a ≤ 4 * ((2:ℝ)^k - 1) := calc
  _ ≤ ∑ n ∈ range k, 4 * (2:ℝ)^n := by
    apply sum_le_sum
    intro n _
    rw [cost,mul_comm 4]
    exact mul_le_mul_of_nonneg_left (by linarith only [neg_one_le_cos (step n * a)]) (by positivity)
  _ = _ := by
    rw [← mul_sum,geom_sum_eq (by norm_num : (2:ℝ) ≠ 1)]
    norm_num

private theorem tail_le (a : ℝ) (k N : ℕ) :
    ∑ n ∈ range N, cost (k+n) a ≤ (a^2 / (2:ℝ)^k) * 2 := by
  have hgeo : ∑ n ∈ range N, (1/2:ℝ)^n ≤ 2 := by
    rw [geom_sum_eq (by norm_num : (1/2:ℝ) ≠ 1)]
    norm_num
    linarith only [pow_nonneg (by norm_num : 0 ≤ (1/2:ℝ)) N]
  calc
    _ ≤ ∑ n ∈ range N, a^2 / (2:ℝ)^(k+n) := sum_le_sum fun n _ => cost_quad_le (k+n) a
    _ = (a^2 / (2:ℝ)^k) * ∑ n ∈ range N, (1/2:ℝ)^n := by
      rw [mul_sum]
      apply sum_congr rfl
      intro n _
      rw [pow_add,div_pow,one_pow]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hgeo (by positivity)

/-- The finite dyadic costs are bounded uniformly by the absolute spectral parameter. -/
theorem sum_le (a : ℝ) (N : ℕ) :
    ∑ n ∈ range N, cost n a ≤ 32 * |a| := by
  by_cases h : |a| ≤ 1
  · have ht := tail_le a 0 N
    simp only [zero_add,pow_zero,div_one,← sq_abs a] at ht
    nlinarith only [ht,mul_nonneg (abs_nonneg a) (sub_nonneg.mpr h),abs_nonneg a]
  obtain ⟨k,hk,hk'⟩ := dyadic_bracket (le_of_lt (lt_of_not_ge h))
  have ht : ∑ n ∈ range N, cost n a ≤ ∑ n ∈ range (k+N), cost n a :=
    sum_le_sum_of_subset_of_nonneg (range_mono (Nat.le_add_left N k))
      fun n _ _ => cost_nonneg n a
  rw [sum_range_add] at ht
  have hq : a^2 / (2:ℝ)^k ≤ |a| := by
    apply (div_le_iff₀ (by positivity : 0 < (2:ℝ)^k)).2
    rw [← sq_abs a,pow_two]
    exact mul_le_mul_of_nonneg_left hk (abs_nonneg a)
  linarith only [ht,prefix_le a k,tail_le a k N,hq,hk',abs_nonneg a]

private theorem cost_abs (n : ℕ) (a : ℝ) : cost n |a| = cost n a := by
  rcases le_total 0 a with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h,cost,cost,mul_neg,cos_neg]

/-- One finite dyadic prefix controls the absolute spectral parameter. -/
theorem le_sum (a : ℝ) : ∃ N : ℕ, |a| ≤ 128 * (1 + ∑ n ∈ range N, cost n a) := by
  by_cases h : |a| ≤ 1
  · exact ⟨0,by simp; linarith only [h]⟩
  obtain ⟨k,hk,hk'⟩ := dyadic_bracket (le_of_lt (lt_of_not_ge h))
  let θ := step k * |a| / 2
  have hpow : 0 < (2:ℝ)^k := by positivity
  have hratio₁ : (1:ℝ)/2 ≤ |a| * ((2:ℝ)^k)⁻¹ := by
    rw [← div_eq_mul_inv]
    exact (le_div_iff₀ hpow).2 (by linarith only [hk'])
  have hratio₂ : |a| * ((2:ℝ)^k)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv]
    exact (div_le_one hpow).2 hk
  have hlo : (1:ℝ)/8 ≤ θ := by
    unfold θ
    linarith only [hratio₁,mul_le_mul_of_nonneg_right (step_bounds k).1 (abs_nonneg a)]
  have hhi : θ ≤ (1:ℝ)/2 := by
    unfold θ
    linarith only [hratio₂,mul_le_mul_of_nonneg_right (step_bounds k).2 (abs_nonneg a)]
  have hpi : (1:ℝ)/2 ≤ 2 / π := (le_div_iff₀ pi_pos).2 (by linarith only [pi_le_four])
  have hθ : 0 ≤ θ := by linarith only [hlo]
  have hs : (1:ℝ)/16 ≤ sin θ := by
    have hsin := mul_le_sin hθ (by linarith only [hhi,one_le_pi_div_two])
    linarith only [hlo,hsin,mul_le_mul_of_nonneg_right hpi hθ]
  have hcost : (2:ℝ)^k / 64 ≤ cost k a := by
    rw [← cost_abs k a,cost_sine]
    change (2:ℝ)^k / 64 ≤ (2:ℝ)^k * (4 * sin θ^2)
    have hsq := pow_le_pow_left₀ (by norm_num : 0 ≤ (1:ℝ)/16) hs 2
    have hd : (1:ℝ)/64 ≤ 4 * sin θ^2 := by norm_num at hsq; linarith only [hsq]
    simpa only [mul_one_div] using mul_le_mul_of_nonneg_left hd hpow.le
  refine ⟨k+1,?_⟩
  rw [sum_range_succ]
  have hsum : 0 ≤ ∑ n ∈ range k, cost n a := sum_nonneg fun n _ => cost_nonneg n a
  linarith only [hk,hcost,hsum,abs_nonneg a]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Pulse
end
