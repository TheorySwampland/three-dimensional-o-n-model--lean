module

public import ONModel3D.StatisticalMechanics.Stiffness.Color.Tail
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! All moments of the source of the potential equation decay like a stretched
exponential in the distance from the given source, uniformly in that source,
continuity/scalar-variance/potential.md (5). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Color

open MeasureTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin (sign)
open Directional (adjacent)
open Local (profile Decays)
open Mark (Axes)

variable {N : ℕ+} {β s : ℝ} {Q : Finset Site} {g : Site → ℝ} {x y : Site}
  {E : Axes N} {ν : ProbabilityMeasure (SpinConfiguration N)} {C c : ℝ}

theorem measurable_force (hβ : 0 ≤ β) (s : ℝ) (u : Spin N) (x : Site) :
    Measurable fun σ : SpinConfiguration N => force β s (amplitude u.val σ) x :=
  ((measurable_magnet hβ s u x).const_mul s).add ((Finset.measurable_sum _ fun z _ =>
    (measurable_amplitude u z).mul (measurable_correlation hβ s u x z)).const_mul β)

theorem measurable_response (hβ : 0 ≤ β) (s : ℝ) (u : Spin N) (x y : Site) :
    Measurable fun σ : SpinConfiguration N => response β s (amplitude u.val σ) x y := by
  simp only [response_eq, integral_mul_torque β s _ x (Frozen.continuous_sign y)]
  refine Measurable.sub (Measurable.add ?_ ?_)
    ((measurable_magnet hβ s u y).mul (measurable_force hβ s u x))
  · exact (measurable_correlation hβ s u y x).const_mul s
  · exact (Finset.measurable_sum _ fun z _ => (measurable_amplitude u z).mul
      (measurable_law_reading hβ s u ((Frozen.continuous_sign y).mul (continuous_pair x z)))).const_mul β

theorem measurable_pull (hβ : 0 ≤ β) (s : ℝ) (u : Spin N) (Q : Finset Site) (g : Site → ℝ)
    (x : Site) : Measurable fun σ : SpinConfiguration N => pull β s (amplitude u.val σ) Q g x := by
  unfold pull
  refine Measurable.add ?_ (Finset.measurable_sum _ fun y _ =>
    ((measurable_amplitude u y).const_mul _).mul (measurable_response hβ s u x y))
  split_ifs
  exacts [(measurable_magnet hβ s u x).const_mul _, measurable_const]

theorem measurable_excess (hβ : 0 ≤ β) (hs : 0 ≤ s) (u : Spin N) (x y : Site) :
    Measurable fun σ : SpinConfiguration N => excess β s (amplitude u.val σ) x y :=
  (measurable_kernel hβ hs (fun σ => amplitude_nonneg u.val σ)
    (continuous_amplitude u.val).measurable x y).sub
      (((measurable_amplitude u x).mul (measurable_amplitude u y)).mul
        (measurable_covariance hβ s u x y))

/-- The potential is a measurable function of the environment. -/
theorem measurable_potential (hβ : 0 ≤ β) (hs : 0 ≤ s) (u : Spin N) (R : ℝ) (Q : Finset Site)
    (g : Site → ℝ) (x : Site) :
    Measurable fun σ : SpinConfiguration N => potential β s (amplitude u.val σ) R Q g x :=
  (Finset.measurable_sum _ fun y _ => (measurable_excess hβ hs u x y).mul_const _).div
    ((measurable_height hβ s u x).const_mul _)

/-- The source of the potential is bounded for every environment. -/
theorem abs_pull_le_card (hβ : 0 ≤ β) (hs : 0 ≤ s) (u : Spin N) (hg : ∀ y ∈ Q, |g y| ≤ 1)
    (x : Site) (σ : SpinConfiguration N) :
    |pull β s (amplitude u.val σ) Q g x| ≤ 1 + (s + 6 * β) * (Q.card * 7) := by
  have ha := amplitude_mem u σ
  refine (abs_pull_le hβ hs ha hg x).trans (add_le_add (by split_ifs <;> simp) ?_)
  refine mul_le_mul_of_nonneg_left ((Finset.sum_le_card_nsmul _ _ 1 fun j _ =>
    covariance_le_one hβ hs (amplitude_nonneg _ σ) _ _).trans ?_) (by positivity)
  rw [nsmul_eq_mul, mul_one, Finset.card_product]
  push_cast
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast Local.card_star x) (Nat.cast_nonneg _)

theorem integrable_pull_pow (hβ : 0 ≤ β) (hs : 0 ≤ s) (u : Spin N) (hg : ∀ y ∈ Q, |g y| ≤ 1)
    (x : Site) (n : ℕ) :
    Integrable (fun σ => |pull β s (amplitude u.val σ) Q g x| ^ n) ν.toMeasure := by
  refine Integrable.of_bound ((measurable_pull hβ s u Q g x).abs.pow_const n).aestronglyMeasurable
    ((1 + (s + 6 * β) * (Q.card * 7)) ^ n) (Filter.Eventually.of_forall fun σ => ?_)
  rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) n)]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_pull_le_card hβ hs u hg x σ) n

/-- The moments of the source of the potential equation. -/
theorem pull_moment (h : Decays β s E ν C c) (hβ : 0 ≤ β) (hs : 0 ≤ s) (n : ℕ) :
    ∃ K c' : ℝ, 0 ≤ K ∧ 0 < c' ∧ ∀ (Q : Finset Site) (g : Site → ℝ) (x : Site) (r : ℝ),
      (∀ y ∈ Q, |g y| ≤ 1) → 0 ≤ r → (∀ y ∈ Q, r ≤ dist x y) →
        ∫ σ, |pull β s (amplitude E.p σ) Q g x| ^ (n + 1) ∂ν.toMeasure ≤ K * profile c' r := by
  obtain ⟨K, c', hK, hc', hmom⟩ := covariance_sum_moment h hβ hs n
  let L := s + 6 * β
  have hL : 0 ≤ L := by positivity
  refine ⟨2 ^ n * (1 + L ^ (n + 1) * K), c', by positivity, hc', fun Q g x r hg hr hQ => ?_⟩
  let S (σ : SpinConfiguration N) : ℝ :=
    ∑ j ∈ Q ×ˢ Local.star x, covariance β s (amplitude E.p σ) j.2 j.1
  have hcov (σ : SpinConfiguration N) (j : Site × Site) :
      covariance β s (amplitude E.p σ) j.2 j.1 ∈ Set.Icc (0:ℝ) 1 :=
    ⟨covariance_nonneg hβ hs (amplitude_nonneg _ σ) _ _,
      covariance_le_one hβ hs (amplitude_nonneg _ σ) _ _⟩
  have hS0 (σ : SpinConfiguration N) : 0 ≤ S σ := Finset.sum_nonneg fun j _ => (hcov σ j).1
  have hSi : Integrable (fun σ => S σ ^ (n + 1)) ν.toMeasure := by
    refine Integrable.of_bound ((Finset.measurable_sum _ fun j _ =>
      measurable_covariance hβ s (Local.axisP E) j.2 j.1).pow_const _).aestronglyMeasurable
        (((Q ×ˢ Local.star x).card : ℝ) ^ (n + 1)) (Filter.Eventually.of_forall fun σ => ?_)
    rw [Real.norm_of_nonneg (pow_nonneg (hS0 σ) _)]
    refine pow_le_pow_left₀ (hS0 σ) ((Finset.sum_le_card_nsmul _ _ 1 fun j _ =>
      (hcov σ j).2).trans_eq ?_) _
    rw [nsmul_eq_mul, mul_one]
  have hP := Local.profile_pos c' r
  have hone : (if x ∈ Q then (1:ℝ) else 0) ≤ profile c' r := by
    split_ifs with hx
    · have : r = 0 := le_antisymm ((hQ x hx).trans_eq (dist_self x)) hr
      rw [this, profile, Real.zero_rpow (by norm_num), mul_zero, neg_zero, Real.exp_zero]
    · exact hP.le
  have hpt (σ : SpinConfiguration N) : |pull β s (amplitude E.p σ) Q g x| ^ (n + 1) ≤
      2 ^ n * (profile c' r + L ^ (n + 1) * S σ ^ (n + 1)) := by
    have h1 : (0:ℝ) ≤ if x ∈ Q then (1:ℝ) else 0 := by split_ifs <;> norm_num
    have h2 := pow_le_pow_left₀ (abs_nonneg _)
      (abs_pull_le hβ hs (amplitude_mem (Local.axisP E) σ) hg x) (n + 1)
    refine h2.trans ((add_pow_le h1 (mul_nonneg hL (hS0 σ)) (n + 1)).trans ?_)
    rw [Nat.add_sub_cancel, mul_pow]
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) (by positivity)
    refine le_trans (le_of_eq ?_) hone
    split_ifs <;> simp
  refine (integral_mono (integrable_pull_pow hβ hs (Local.axisP E) hg x (n + 1))
    (((integrable_const _).add (hSi.const_mul _)).const_mul _) hpt).trans ?_
  rw [integral_const_mul]
  change 2 ^ n * ∫ σ, (profile c' r + L ^ (n + 1) * S σ ^ (n + 1)) ∂ν.toMeasure ≤ _
  rw [integral_add (integrable_const _) (hSi.const_mul _), integral_const, probReal_univ, one_smul,
    integral_const_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h3 := mul_le_mul_of_nonneg_left (hmom Q x r hr hQ) (pow_nonneg hL (n + 1))
  calc _ ≤ profile c' r + L ^ (n + 1) * (K * profile c' r) := add_le_add le_rfl h3
    _ = _ := by ring

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Color
end
