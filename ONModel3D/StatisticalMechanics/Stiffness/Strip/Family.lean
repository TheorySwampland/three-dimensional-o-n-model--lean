module

public import ONModel3D.StatisticalMechanics.Stiffness.Strip.Row
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Moments of a row of small random variables whose means have a stretched
exponential decay in the distance. The sum is estimated with stretched weights. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Strip

open MeasureTheory
open Frozen (stretched stretched_nonneg stretched_dist)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

variable {Ω : Type*} [MeasurableSpace Ω] {C₀ c : ℝ}

/-- A power of a sum in terms of the sum of the powers, with weights. -/
theorem sum_pow_le {ι : Type*} (s : Finset ι) {w z : ι → ℝ} (hw : ∀ i, 0 < w i) (hz : ∀ i, 0 ≤ z i)
    (q : ℕ) : (∑ i ∈ s, z i) ^ (q + 1) ≤ (∑ i ∈ s, w i) ^ q * ∑ i ∈ s, z i ^ (q + 1) / w i ^ q := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  let W := ∑ i ∈ s, w i
  have hW : 0 < W := Finset.sum_pos (fun i _ => hw i) hs
  have h := Real.pow_arith_mean_le_arith_mean_pow s (fun i => w i / W) (fun i => z i * W / w i)
    (fun i _ => (div_pos (hw i) hW).le) (by rw [← Finset.sum_div, div_self hW.ne'])
      (fun i _ => div_nonneg (mul_nonneg (hz i) hW.le) (hw i).le) (q + 1)
  have e1 : ∑ i ∈ s, w i / W * (z i * W / w i) = ∑ i ∈ s, z i :=
    Finset.sum_congr rfl fun i _ => by have := (hw i).ne'; field_simp
  rw [e1] at h
  refine h.trans_eq ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := (hw i).ne'
  change w i / W * (z i * W / w i) ^ (q + 1) = W ^ q * (z i ^ (q + 1) / w i ^ q)
  rw [div_pow, mul_pow, pow_succ W, pow_succ (w i)]
  field_simp

/-- Every moment of the row sum decays like a stretched exponential. -/
theorem exists_family_moment (hC₀ : 0 ≤ C₀) (hc : 0 < c) (q : ℕ) :
    ∃ C b : ℝ, 0 ≤ C ∧ 0 < b ∧ ∀ (μ : Measure Ω) [IsProbabilityMeasure μ] (f : Site → Ω → ℝ)
      (Q : Finset Site) (x : Site) (l : ℕ), (∀ y, Measurable (f y)) →
        (∀ y ω, f y ω ∈ Set.Icc (0:ℝ) 1) → (∀ y, ∫ ω, f y ω ∂μ ≤ C₀ * stretched c (y - x)) →
          (∀ y ∈ Q, (l:ℝ) ≤ dist x y) → ∫ ω, (∑ y ∈ Q, f y ω) ^ (q + 1) ∂μ ≤
            C * Real.exp (-(b * (l:ℝ) ^ (1/4 : ℝ))) := by
  let c₁ := c / (2 * (q + 1))
  have hc₁ : 0 < c₁ := by positivity
  let S₁ := ∑' z, stretched c₁ z
  let S₂ := ∑' z, stretched (c / 2 / 2) z
  have hS₁ : 0 ≤ S₁ := total_nonneg _
  have hS₂ : 0 ≤ S₂ := total_nonneg _
  refine ⟨S₁ ^ q * (C₀ * S₂), c / 2 / 2, by positivity, by positivity,
    fun μ _ f Q x l hm hf h0 hl => ?_⟩
  have hw (y : Site) : 0 < stretched c₁ (y - x) := Real.exp_pos _
  have hi (y : Site) : Integrable (f y) μ :=
    Integrable.of_bound (hm y).aestronglyMeasurable 1 (.of_forall fun ω => by
      rw [Real.norm_of_nonneg (hf y ω).1]
      exact (hf y ω).2)
  have key (ω : Ω) : (∑ y ∈ Q, f y ω) ^ (q + 1) ≤
      S₁ ^ q * ∑ y ∈ Q, f y ω / stretched c₁ (y - x) ^ q := by
    refine (sum_pow_le Q hw (fun y => (hf y ω).1) q).trans ?_
    refine mul_le_mul (pow_le_pow_left₀ (Finset.sum_nonneg fun y _ => (hw y).le) (row_le hc₁ Q x) q)
      (Finset.sum_le_sum fun y _ => ?_) (Finset.sum_nonneg fun y _ =>
        div_nonneg (pow_nonneg (hf y ω).1 _) (pow_nonneg (hw y).le _)) (pow_nonneg hS₁ q)
    refine div_le_div_of_nonneg_right ?_ (pow_nonneg (hw y).le _)
    rw [pow_succ]
    exact mul_le_of_le_one_left (hf y ω).1 (pow_le_one₀ (hf y ω).1 (hf y ω).2)
  have hsum : Integrable (fun ω => S₁ ^ q * ∑ y ∈ Q, f y ω / stretched c₁ (y - x) ^ q) μ :=
    (integrable_finsetSum _ fun y _ => (hi y).div_const _).const_mul _
  refine (integral_mono_of_nonneg (.of_forall fun ω => pow_nonneg
    (Finset.sum_nonneg fun y _ => (hf y ω).1) _) hsum (.of_forall key)).trans ?_
  rw [integral_const_mul, integral_finsetSum _ fun y _ => (hi y).div_const _, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hS₁ q)
  have hterm (y : Site) (_ : y ∈ Q) :
      ∫ ω, f y ω / stretched c₁ (y - x) ^ q ∂μ ≤ C₀ * stretched (c / 2) (y - x) := by
    rw [integral_div, div_le_iff₀ (pow_pos (hw y) q)]
    refine (h0 y).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hC₀
    rw [stretched_dist, stretched_dist, stretched_dist, ← Real.exp_natCast_mul, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    let r := dist x y ^ (1/4 : ℝ)
    have hr : 0 ≤ r := Real.rpow_nonneg dist_nonneg _
    have h2 : (q:ℝ) * (c₁ * r) ≤ c / 2 * r := by
      have h3 : (q:ℝ) * c₁ ≤ c / 2 := by
        change (q:ℝ) * (c / (2 * (q + 1))) ≤ c / 2
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]
        nlinarith
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right h3 hr
    change -(c * r) ≤ -(c / 2 * r) + (q:ℝ) * -(c₁ * r)
    linarith
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.mul_sum, mul_assoc]
  refine mul_le_mul_of_nonneg_left ((row_far (half_pos hc) (Nat.cast_nonneg l) hl).trans_eq ?_) hC₀
  exact mul_comm _ _

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Strip
end
