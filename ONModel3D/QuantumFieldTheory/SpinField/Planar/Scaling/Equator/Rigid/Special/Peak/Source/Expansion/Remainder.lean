module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Expansion.Series
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform geometric remainders at a fixed scale and the first derivative at zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Expansion

open Filter Real Finset
open scoped Topology

variable {h E K B t : ℝ} {n : ℕ} {f : ℝ → ℝ} {c : ℕ → ℝ}

theorem remainder (hh : 0 < h) (hB : 0 ≤ B) (hc : ∀ i, |c i * h^i| ≤ B)
    (hs : HasSum (fun i => c i * t^i) (f t)) (ht : |t| ≤ h/2) (n : ℕ) :
    |f t - ∑ i ∈ range n, c i * t^i| ≤ 2*B*(|t|/h)^n := by
  have he := (hasSum_nat_add_iff' n).mpr hs
  rw [← Real.norm_eq_abs,show 2*B*(|t|/h)^n = (B*(|t|/h)^n)*2 by ring]
  refine he.norm_le_of_bounded (hasSum_geometric_two.mul_left _) fun i => ?_
  have hr : |t|/h ≤ 1/2 := by rw [div_le_iff₀ hh]; linarith only [ht]
  rw [Real.norm_eq_abs,abs_mul,abs_pow]
  calc
    _ = |c (i+n)*h^(i+n)| * ((|t|/h)^n * (|t|/h)^i) := by
      rw [abs_mul,abs_of_pos (by positivity : 0 < h^(i+n)),mul_comm ((|t|/h)^n),
        ← pow_add,div_pow]
      field_simp
    _ ≤ B * ((|t|/h)^n * ((1:ℝ)/2)^i) := by
      gcongr
      exact hc _
    _ = _ := (mul_assoc ..).symm

theorem at_zero (hs : ∀ t : ℝ, |t| < 1 → HasSum (fun n => c n * t^n) (f t)) :
    f 0 = c 0 := by
  have h := (hasSum_nat_add_iff' 1).mpr (hs 0 (by norm_num))
  simp at h
  exact sub_eq_zero.mp (h.unique hasSum_zero)

theorem derivative (hK : 0 ≤ K) (hc : ∀ i, |c i| ≤ K)
    (hs : ∀ t : ℝ, |t| < 1 → HasSum (fun n => c n * t^n) (f t)) :
    HasDerivAt f (c 1) 0 := by
  have he : ∀ i, |c i * (1:ℝ)^i| ≤ K := by simpa using hc
  rw [hasDerivAt_iff_tendsto]
  have ht : Tendsto (fun t : ℝ => 2*K*|t|) (𝓝 0) (𝓝 0) := by
    have hi : Tendsto (fun t : ℝ => t) (𝓝 0) (𝓝 0) := tendsto_id
    simpa only [abs_zero,mul_zero] using hi.abs.const_mul (2*K)
  refine squeeze_zero' (Eventually.of_forall (fun t => by positivity)) ?_ ht
  filter_upwards [Metric.ball_mem_nhds (0:ℝ) (by norm_num : (0:ℝ) < 1/2)] with t ht
  have hl : |t| ≤ 1/2 := by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero] at ht
    exact ht.le
  have h := remainder (f := f) one_pos hK he (hs t (by linarith only [hl])) hl 2
  rw [Finset.sum_range_succ,Finset.sum_range_one,pow_zero,mul_one,pow_one,div_one] at h
  rw [sub_zero,smul_eq_mul,mul_comm t,at_zero hs,sub_sub,Real.norm_eq_abs,Real.norm_eq_abs]
  by_cases h₀ : t = 0
  · simp [h₀]
  exact (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ |t|⁻¹)).trans_eq (by field_simp)

theorem Series.differentiableAt (h : Series K f) : DifferentiableAt ℝ f 0 :=
  (derivative h.nonneg h.choose_spec.1 h.choose_spec.2).differentiableAt

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Expansion
end
