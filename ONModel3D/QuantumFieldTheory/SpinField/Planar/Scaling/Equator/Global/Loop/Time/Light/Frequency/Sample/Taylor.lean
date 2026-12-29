module

public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Calculus.DiffContOnCl
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Taylor approximation from a circle bound -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Frequency

open Polynomial

private def originSeries (g : ℂ → ℂ) (N : ℕ) : Polynomial ℂ :=
  ∑ k ∈ Finset.range (N+1), monomial k (((k.factorial : ℂ)⁻¹) * iteratedDeriv k g 0)

private theorem origin_coeff_bound {g : ℂ → ℂ} {B R : ℝ} (hR : 0 < R)
    (hd : DiffContOnCl ℂ g (Metric.ball 0 R))
    (hb : ∀ z ∈ Metric.sphere (0 : ℂ) R, ‖g z‖ ≤ B) (k : ℕ) :
    ‖((k.factorial : ℂ)⁻¹) * iteratedDeriv k g 0‖ ≤ B / R^k := by
  have hfact : 0 < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  calc
    _ ≤ (k.factorial : ℝ)⁻¹ * ((k.factorial : ℝ) * B / R^k) :=
      mul_le_mul_of_nonneg_left
        (Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k hR hd hb) (inv_nonneg.mpr hfact.le)
    _ = _ := by rw [← mul_div_assoc, ← mul_assoc, inv_mul_cancel₀ hfact.ne', one_mul]

private theorem origin_error {g : ℂ → ℂ} {B R q : ℝ} (hR : 0 < R)
    (hd : DiffContOnCl ℂ g (Metric.ball 0 R))
    (hb : ∀ z ∈ Metric.sphere (0 : ℂ) R, ‖g z‖ ≤ B)
    (hq₀ : 0 ≤ q) (hq : q ≤ 1/2) (N : ℕ) {z : ℂ} (hz : ‖z‖ ≤ q*R) :
    ‖g z - (originSeries g N).eval z‖ ≤ 2*B*q^(N+1) := by
  let u (k : ℕ) := ((k.factorial : ℂ)⁻¹) * iteratedDeriv k g 0 * z^k
  have hB : 0 ≤ B := by
    have h := origin_coeff_bound hR hd hb 0
    rw [pow_zero, div_one] at h
    exact (norm_nonneg _).trans h
  have hq₁ : q < 1 := hq.trans_lt (by norm_num)
  have hu (k : ℕ) : ‖u k‖ ≤ B*q^k := by
    dsimp only [u]
    rw [norm_mul, norm_pow]
    calc
      _ ≤ (B/R^k) * ‖z‖^k :=
        mul_le_mul_of_nonneg_right (origin_coeff_bound hR hd hb k) (pow_nonneg (norm_nonneg _) _)
      _ = B*(‖z‖/R)^k := by rw [div_pow, div_mul_eq_mul_div₀, mul_div_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (div_nonneg (norm_nonneg _) hR.le) ((div_le_iff₀ hR).mpr hz) k) hB
  have hsum : Summable u :=
    ((summable_geometric_of_lt_one hq₀ hq₁).mul_left B).of_norm_bounded hu
  have hz' : z ∈ Metric.ball (0 : ℂ) R := by
    rw [mem_ball_iff_norm, sub_zero]
    exact hz.trans_lt (mul_lt_of_lt_one_left hR hq₁)
  have ht : (∑' k, u k) = g z := by
    simpa only [sub_zero, u] using Complex.taylorSeries_eq_on_ball' hz' hd.differentiableOn
  have he : g z - (originSeries g N).eval z = ∑' k, u (k + (N+1)) := by
    rw [← ht, ← hsum.sum_add_tsum_nat_add (N+1)]
    simp only [originSeries, eval_finsetSum, eval_monomial]
    change (∑ k ∈ Finset.range (N+1), u k) + (∑' k, u (k + (N+1))) -
      (∑ k ∈ Finset.range (N+1), u k) = _
    rw [add_sub_cancel_left]
  have hg : HasSum (fun k : ℕ => B*q^(k+(N+1))) (B*q^(N+1)*(1-q)⁻¹) := by
    have hsplit (k : ℕ) : B*q^(k+(N+1)) = (B*q^(N+1))*q^k := by
      rw [pow_add]
      ac_rfl
    simp_rw [hsplit]
    exact (hasSum_geometric_of_lt_one hq₀ hq₁).mul_left _
  have hi : (1-q)⁻¹ ≤ 2 := by
    have hden : (1/2 : ℝ) ≤ 1-q := by linarith only [hq]
    have hinv := inv_anti₀ (by norm_num : 0 < (1/2 : ℝ)) hden
    norm_num at hinv
    exact hinv
  rw [he]
  calc
    _ ≤ B*q^(N+1)*(1-q)⁻¹ := tsum_of_norm_bounded hg fun k => hu (k+(N+1))
    _ ≤ B*q^(N+1)*2 :=
      mul_le_mul_of_nonneg_left hi (mul_nonneg hB (pow_nonneg hq₀ _))
    _ = _ := by ring

/-- A function bounded on the circle admits a Taylor polynomial with a geometric error bound. -/
theorem analytic_polynomial {g : ℂ → ℂ} {B R q : ℝ} (hR : 0 < R)
    (hd : DiffContOnCl ℂ g (Metric.ball 0 R))
    (hb : ∀ z ∈ Metric.sphere (0 : ℂ) R, ‖g z‖ ≤ B)
    (hq₀ : 0 ≤ q) (hq : q ≤ 1/2) (N : ℕ) :
    ∃ P : Polynomial ℂ, P.natDegree ≤ N ∧
      ∀ z : ℂ, ‖z‖ ≤ q*R → ‖g z - P.eval z‖ ≤ 2*B*q^(N+1) := by
  refine ⟨originSeries g N, ?_, fun z hz => origin_error hR hd hb hq₀ hq N hz⟩
  exact natDegree_sum_le_of_forall_le _ _ fun _ hk =>
    (natDegree_monomial_le _).trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Frequency
end
