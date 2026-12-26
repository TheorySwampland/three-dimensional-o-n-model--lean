module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Shift.Entropy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Selecting the signs of the conditional means converts the entropy
bound to an absolute first moment, then to a quadratic drift cost. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Shift

open MeasureTheory Leaf
open Five.Change (Moment)

variable {Ω Γ : Type*} [MeasurableSpace Ω] [MeasurableSpace Γ] {E : Type}

structure Reads (ν : Measure Ω) (r : Ω → Γ) (H : Ω → Side E → ℝ) (m : Γ → Side E → ℝ) : Prop where
  record : Measurable r
  mean : Measurable m
  raw : ∀ i, Integrable (fun ω => H ω i) ν
  projected : ∀ i, Integrable (fun ω => m (r ω) i) ν
  identity : ∀ i (l : Γ → ℝ), Measurable l → (∀ x, |l x| ≤ 1) →
    (∫ ω, l (r ω) * H ω i ∂ν) = ∫ ω, l (r ω) * m (r ω) i ∂ν

variable [Fintype E] {s y B K : ℝ}
  {r : Ω → Γ} {H T : Ω → Side E → ℝ} {m : Γ → Side E → ℝ}
  {ν μ : Measure Ω} [IsProbabilityMeasure ν]

def Tests (μ : Measure Ω) (r : Ω → Γ) (H T : Ω → Side E → ℝ) (s y : ℝ) : Prop :=
  ∀ l : Γ → Side E → ℝ, Measurable l → (∀ x i, |l x i| ≤ 1) →
    Moment μ (fun ω => (y * (∑ i, l (r ω) i * H ω i) - expense s y (T ω))/3) 0

theorem Reads.absolute (h : Reads ν r H m) (he : Entropy ν μ B) (hs : 0 < s)
    (hy : 0 < y) (hy' : y < 1/4) (ht : ∀ᵐ ω ∂ν, ∀ i, T ω i ∈ Set.Icc (1/2:ℝ) 2)
    (hm : Tests μ r H T s y) :
    y * (∫ ω, ∑ i, |m (r ω) i| ∂ν) ≤ 3 * B + 64 * (Fintype.card (Side E) : ℝ) * y^2 / s := by
  let l (x : Γ) (i : Side E) : ℝ := if 0 ≤ m x i then 1 else -1
  have hl (i) : Measurable fun x => l x i :=
    Measurable.ite (measurableSet_le measurable_const ((measurable_pi_apply i).comp h.mean))
      measurable_const measurable_const
  have hu (x i) : |l x i| ≤ 1 := by unfold l; split <;> simp
  have hi (i) : Integrable (fun ω => l (r ω) i * H ω i) ν :=
    (h.raw i).bdd_mul ((hl i).comp h.record).aestronglyMeasurable
      (ae_of_all _ fun ω => hu (r ω) i)
  have hv := tested he hs hy hy' ht (integrable_finsetSum _ fun i _ => hi i)
    (hm l (Measurable.of_eval hl) hu)
  have h0 (x i) : l x i * m x i = |m x i| := by
    unfold l
    split
    · next hx => rw [one_mul, abs_of_nonneg hx]
    · next hx => rw [neg_one_mul, abs_of_neg (not_le.mp hx)]
  rw [integral_finsetSum _ (fun i _ => hi i)] at hv
  rw [integral_finsetSum _ (fun i _ => (h.projected i).abs)]
  simp only [fun i => h.identity i _ (hl i) (fun x => hu x i), h0] at hv
  exact hv

private theorem sq_cost {z t : ℝ} (ht : 1/2 ≤ t) (hk : |z / t| ≤ K) :
    (z / t)^2 ≤ 2*K*|z| := by
  have hp : 0 < t := by linarith
  have hb : |z/t| ≤ 2*|z| := by
    rw [abs_div, abs_of_pos hp, div_le_iff₀ hp]
    linarith only [mul_le_mul_of_nonneg_left ht (abs_nonneg z)]
  rw [← sq_abs, sq]
  exact (mul_le_mul hk hb (abs_nonneg _) ((abs_nonneg _).trans hk)).trans_eq (by ring)

theorem Reads.square (h : Reads ν r H m) (he : Entropy ν μ B) (hs : 0 < s)
    (hy : 0 < y) (hy' : y < 1/4) (ht : ∀ᵐ ω ∂ν, ∀ i, T ω i ∈ Set.Icc (1/2:ℝ) 2)
    (hm : Tests μ r H T s y) (hK : 0 ≤ K) (hk : ∀ᵐ ω ∂ν, ∀ i, |m (r ω) i / T ω i| ≤ K) :
    y * (∫ ω, ∑ i, (m (r ω) i / T ω i)^2 ∂ν) ≤
      2*K*(3 * B + 64 * (Fintype.card (Side E) : ℝ) * y^2 / s) := by
  have hi : Integrable (fun ω => ∑ i, |m (r ω) i|) ν :=
    integrable_finsetSum _ fun i _ => (h.projected i).abs
  have hz : ∀ᵐ ω ∂ν, (∑ i, (m (r ω) i / T ω i)^2) ≤ 2*K * ∑ i, |m (r ω) i| := by
    filter_upwards [ht,hk] with ω ht' hk'
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => sq_cost (ht' i).1 (hk' i)
  have hs' := integral_mono_of_nonneg (ae_of_all _ fun _ => Finset.sum_nonneg
    fun _ _ => sq_nonneg _) (hi.const_mul (2*K)) hz
  rw [integral_const_mul] at hs'
  refine (mul_le_mul_of_nonneg_left hs' hy.le).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (h.absolute he hs hy hy' ht hm) (by positivity)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Shift
end
