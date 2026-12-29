module

public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A sequence driven by a source of prescribed growth keeps that growth
when its own propagation is strictly smaller. The constant does not see
the number of steps. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Smooth

open Finset

theorem forced_sum {θ G : ℝ} (hθ : 0 ≤ θ) (hG : 0 < G) (h : θ*G < 1) (N : ℕ) :
    ∃ D ≥ (0:ℝ), (∀ j : ℕ, (j+1:ℝ)^N*(θ*G)^j ≤ D) ∧
      ∀ (C : ℝ) (_ : 0 ≤ C) (j n : ℕ) (_ : j ≤ n) (F : ℕ → ℝ),
        (∀ l < j, |F (l+1)-F l| ≤ C*((j-(l+1):ℕ)+1:ℝ)^N*θ^(j-(l+1))*G^(n-l)) →
          |F j-F 0| ≤ C*D*G^(n-j) := by
  have hx : 0 ≤ θ*G := mul_nonneg hθ hG.le
  have hs : Summable (fun j : ℕ => (j+1:ℝ)^N*(θ*G)^j) := by
    have h₀ := summable_pow_mul_geometric_of_norm_lt_one N
      (r := θ*G) (by rwa [Real.norm_of_nonneg hx])
    rcases hx.eq_or_lt with hz | hp
    · refine summable_of_ne_finset_zero (s := {0}) fun j hj => ?_
      rw [← hz,zero_pow (by simpa using hj),mul_zero]
    have h₁ := ((summable_nat_add_iff 1).mpr h₀).mul_left (θ*G)⁻¹
    have ht : θ ≠ 0 := left_ne_zero_of_mul hp.ne'
    refine h₁.congr fun j => ?_
    rw [pow_succ]
    push_cast
    field_simp
  let T := ∑' j : ℕ, (j+1:ℝ)^N*(θ*G)^j
  have hp (j : ℕ) : 0 ≤ (j+1:ℝ)^N*(θ*G)^j := by positivity
  have hT : 0 ≤ T := tsum_nonneg hp
  refine ⟨(G+1)*T,by positivity,fun j => (hs.le_tsum j fun i _ => hp i).trans ?_,?_⟩
  · exact le_mul_of_one_le_left hT (le_add_of_nonneg_left hG.le)
  intro C hC j n hj F hF
  have hd : |F j-F 0| ≤ ∑ l ∈ range j, |F (l+1)-F l| := by
    rw [← sum_range_sub]
    exact abs_sum_le_sum_abs ..
  refine hd.trans ?_
  have he : ∑ l ∈ range j, |F (l+1)-F l| ≤ C*((G+1)*T)*G^(n-j) := by
    refine (sum_le_sum fun l hl => hF l (mem_range.mp hl)).trans ?_
    rw [← sum_range_reflect]
    have hi (i : ℕ) (hi : i ∈ range j) :
        C*((j-((j-1-i)+1):ℕ)+1:ℝ)^N*θ^(j-((j-1-i)+1))*G^(n-(j-1-i)) =
          C*G*G^(n-j)*((i+1:ℝ)^N*(θ*G)^i) := by
      have hi' := mem_range.mp hi
      rw [show j-((j-1-i)+1) = i by omega,show n-(j-1-i) = (n-j)+1+i by omega,
        pow_add,pow_succ,mul_pow]
      ring
    rw [sum_congr rfl hi,← mul_sum]
    have ht : ∑ i ∈ range j, (i+1:ℝ)^N*(θ*G)^i ≤ T := hs.sum_le_tsum _ fun i _ => hp i
    calc
      _ ≤ C*G*G^(n-j)*T := mul_le_mul_of_nonneg_left ht (by positivity)
      _ ≤ C*(G+1)*G^(n-j)*T := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hC) (by positivity)) hT
      _ = _ := by ring
  exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Smooth
