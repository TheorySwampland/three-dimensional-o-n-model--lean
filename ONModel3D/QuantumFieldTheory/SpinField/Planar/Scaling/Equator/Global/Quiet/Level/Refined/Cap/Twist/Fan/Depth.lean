module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Fan.Index
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Order.Filter.AtTopBot.Tendsto
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The final angular width is comparable to the reciprocal
rapidity parameter. A fixed small prefactor leaves room on either
side of every radial transition. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Fan

open Real Set Filter

variable {k n j N : ℕ} {u s c : ℝ}

def relative (N n : ℕ) := (1/2:ℝ)^(N-n)

theorem width_eq (k : ℕ) (h : n ≤ N) : width k N = width k n * relative N n := by
  rw [level k N,level k n,relative,mul_assoc,← pow_add,Nat.add_sub_of_le h]

theorem relative_mem (N n : ℕ) : relative N n ∈ Ioc (0:ℝ) 1 :=
  ⟨by unfold relative; positivity,pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)⟩

structure Height (k N : ℕ) (c u : ℝ) : Prop where
  low : c * width k N / 2 < u
  high : u ≤ c * width k N

theorem Height.controls (h : Height k N c u) (hl : n ≤ N) :
    c * width k n * relative N n / 2 < u ∧ u ≤ c * width k n * relative N n := by
  rw [mul_assoc,← width_eq k hl]
  exact ⟨h.low,h.high⟩

theorem depth (hk : 0 < k) (hc : 0 < c) :
    ∃ N : ℝ → ℕ, Tendsto N atTop atTop ∧ ∃ R : ℝ, 0 < R ∧
      ∀ s : ℝ, R ≤ |s| → Height k (N s) c |s|⁻¹ := by
  let x := c * width k 0
  have hx : 0 < x := mul_pos hc (positive hk 0)
  have he (s : ℝ) (hs : x⁻¹ ≤ |s|) :
      ∃ n : ℕ, (2:ℝ)^n ≤ x * |s| ∧ x * |s| < 2^(n+1) :=
    exists_nat_pow_near ((inv_le_iff_one_le_mul₀' hx).mp hs) one_lt_two
  let N (s : ℝ) := if h : x⁻¹ ≤ |s| then (he s h).choose else 0
  have hn (s : ℝ) (hs : x⁻¹ ≤ |s|) :
      (2:ℝ)^(N s) ≤ x * |s| ∧ x * |s| < 2^(N s+1) := by
    simpa only [N,dite_eq_left hs] using (he s hs).choose_spec
  refine ⟨N,tendsto_atTop.2 (fun j => ?_),x⁻¹,by positivity,fun s hs => ?_⟩
  · filter_upwards [eventually_ge_atTop x⁻¹,eventually_ge_atTop ((2:ℝ)^j / x)] with s hs hj
    have h₁ := (div_le_iff₀' hx).mp (hj.trans (le_abs_self s))
    have h₂ := (hn s (hs.trans (le_abs_self s))).2
    exact Nat.le_of_lt_succ ((pow_lt_pow_iff_right₀ one_lt_two).mp (h₁.trans_lt h₂))
  have hp := (inv_pos.mpr hx).trans_le hs
  obtain ⟨h₁,h₂⟩ := hn s hs
  rw [pow_succ] at h₂
  have hl : c * width k (N s) = x / 2^(N s) := by
    rw [level k (N s),div_pow,one_pow,← mul_assoc,← div_eq_mul_one_div]
  constructor
  · rw [hl,← div_mul_eq_div_div,inv_eq_one_div,div_lt_div_iff₀ (by positivity) hp,one_mul]
    exact h₂
  rw [hl,inv_eq_one_div,div_le_div_iff₀ hp (by positivity),one_mul]
  exact h₁

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Fan
end
