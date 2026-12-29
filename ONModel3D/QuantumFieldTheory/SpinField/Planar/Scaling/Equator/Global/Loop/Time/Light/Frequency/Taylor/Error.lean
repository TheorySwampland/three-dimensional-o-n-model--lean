module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Frequency.Taylor.Basic
public import Mathlib.Analysis.Calculus.DiffContOnCl
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Cauchy bounds for the Taylor remainder -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Frequency

variable {f : ℂ → ℂ} {B : ℝ}

theorem series_centered_coeff_bound (hd : DiffContOnCl ℂ f (Metric.ball 1 (3/2)))
    (hb : ∀ z ∈ Metric.sphere (1 : ℂ) (3/2), ‖f z‖ ≤ B) (k : ℕ) :
    ‖((k.factorial : ℂ)⁻¹) * iteratedDeriv k f 1‖ ≤ B / (3/2 : ℝ)^k := by
  have hfact : 0 < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  calc
    _ ≤ (k.factorial : ℝ)⁻¹ * ((k.factorial : ℝ) * B / (3/2 : ℝ)^k) :=
      mul_le_mul_of_nonneg_left
        (Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k (by norm_num) hd hb)
        (inv_nonneg.mpr hfact.le)
    _ = _ := by rw [← mul_div_assoc, ← mul_assoc, inv_mul_cancel₀ hfact.ne', one_mul]

private theorem radius_ratio {z : ℂ} (hz : ‖z - 1‖ ≤ 5/4) :
    ‖z - 1‖ / (3/2 : ℝ) ≤ 5/6 :=
  (div_le_iff₀ (by norm_num)).2 (by linarith only [hz])

private theorem boundary_nonneg (hd : DiffContOnCl ℂ f (Metric.ball 1 (3/2)))
    (hb : ∀ z ∈ Metric.sphere (1 : ℂ) (3/2), ‖f z‖ ≤ B) : 0 ≤ B := by
  have h0 := series_centered_coeff_bound hd hb 0
  rw [pow_zero, div_one] at h0
  exact (norm_nonneg _).trans h0

theorem series_error_point (hd : DiffContOnCl ℂ f (Metric.ball 1 (3/2)))
    (hb : ∀ z ∈ Metric.sphere (1 : ℂ) (3/2), ‖f z‖ ≤ B) (N : ℕ)
    {z : ℂ} (hz : ‖z - 1‖ ≤ 5/4) :
    ‖(series f N).eval z - f z‖ ≤ 6 * B * (‖z - 1‖ / (3/2 : ℝ))^(N + 1) := by
  let q := ‖z - 1‖ / (3/2 : ℝ)
  let u (k : ℕ) := ((k.factorial : ℂ)⁻¹ * iteratedDeriv k f 1) * (z - 1)^k
  have hq0 : 0 ≤ q := div_nonneg (norm_nonneg _) (by norm_num)
  have hq : q ≤ 5/6 := radius_ratio hz
  have hq1 : q < 1 := hq.trans_lt (by norm_num)
  have hu (k : ℕ) : ‖u k‖ ≤ B * q^k := by
    dsimp only [u]
    rw [norm_mul, norm_pow]
    calc
      _ ≤ (B / (3/2 : ℝ)^k) * ‖z - 1‖^k :=
        mul_le_mul_of_nonneg_right (series_centered_coeff_bound hd hb k) (pow_nonneg (norm_nonneg _) _)
      _ = _ := by
        dsimp only [q]
        rw [div_pow ‖z - 1‖ (3/2 : ℝ) k, div_mul_eq_mul_div₀, mul_div_assoc]
  have hsum : Summable u :=
    ((summable_geometric_of_lt_one hq0 hq1).mul_left B).of_norm_bounded hu
  have hz' : z ∈ Metric.ball (1 : ℂ) (3/2) :=
    mem_ball_iff_norm.mpr (hz.trans_lt (by norm_num))
  have hTaylor : (∑' k, u k) = f z := Complex.taylorSeries_eq_on_ball' hz' hd.differentiableOn
  have he : (series f N).eval z - f z = -(∑' k, u (k + (N + 1))) := by
    rw [← hTaylor, ← hsum.sum_add_tsum_nat_add (N + 1), series_eval]
    change (∑ k ∈ Finset.range (N + 1), u k) -
      ((∑ k ∈ Finset.range (N + 1), u k) + ∑' k, u (k + (N + 1))) = _
    rw [sub_add_eq_sub_sub, sub_self, zero_sub]
  have hg : HasSum (fun k : ℕ => B * q^(k + (N + 1))) (B * q^(N + 1) * (1 - q)⁻¹) := by
    have heq (k : ℕ) : B * q^(k + (N + 1)) = (B * q^(N + 1)) * q^k := by
      rw [pow_add]
      ac_rfl
    simp_rw [heq]
    exact (hasSum_geometric_of_lt_one hq0 hq1).mul_left _
  have hi : (1 - q)⁻¹ ≤ 6 := by
    have hden : (1/6 : ℝ) ≤ 1 - q := by linarith only [hq]
    have hinv := inv_anti₀ (by norm_num : 0 < (1/6 : ℝ)) hden
    norm_num at hinv
    exact hinv
  rw [he, norm_neg]
  calc
    _ ≤ B * q^(N + 1) * (1 - q)⁻¹ := tsum_of_norm_bounded hg fun k => hu (k + (N + 1))
    _ ≤ B * q^(N + 1) * 6 :=
      mul_le_mul_of_nonneg_left hi (mul_nonneg (boundary_nonneg hd hb) (pow_nonneg hq0 _))
    _ = _ := by dsimp only [q]; ring

theorem series_error (hd : DiffContOnCl ℂ f (Metric.ball 1 (3/2)))
    (hb : ∀ z ∈ Metric.sphere (1 : ℂ) (3/2), ‖f z‖ ≤ B) (N : ℕ)
    {z : ℂ} (hz : ‖z - 1‖ ≤ 5/4) : ‖(series f N).eval z - f z‖ ≤ 6 * B * (5/6)^(N + 1) :=
  (series_error_point hd hb N hz).trans
    (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (div_nonneg (norm_nonneg _) (by norm_num)) (radius_ratio hz) _)
      (mul_nonneg (by norm_num) (boundary_nonneg hd hb)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Frequency
end
