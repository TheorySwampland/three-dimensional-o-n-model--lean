module

public import ONModel3D.StatisticalMechanics.Stiffness.Span.Product
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The influence of a distant set of signs on the heights in the window of a
site, relative to these heights and cut off at one. Its product with the weight
of the site is a stretched exponential of the distance in the mean, of every
order below 7/4. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Span

open MeasureTheory
open Color (amplitude covariance height shade)
open Mark (Axes)
open Retain (stretch stretch_pos stretch_le_one HasPowerTail)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

variable {N : ℕ+} {β : ℝ} {E : Axes N} {ν : ProbabilityMeasure (SpinConfiguration N)} {n : ℕ}
  {v : SpinSpace N}

/-- The covariances of the sign at z with the signs in S, relative to the height
at z and cut off at one. -/
def portion (β : ℝ) (v : SpinSpace N) (S : Finset Site) (z : Site) (η : SpinConfiguration N) : ℝ :=
  min 1 ((∑ w ∈ S, covariance β 0 (amplitude v η) z w) / height β 0 (amplitude v η) z)

/-- The sum of the portions of both colours in the window of a site. -/
def dose (β : ℝ) (E : Axes N) (n : ℕ) (S : Finset Site) (i : Site) (η : SpinConfiguration N) : ℝ :=
  ∑ z ∈ move i (box (reach n)), (portion β E.p S z η + portion β E.q S z η)

theorem portion_mem (hβ : 0 ≤ β) (v : SpinSpace N) (S : Finset Site) (z : Site)
    (η : SpinConfiguration N) : portion β v S z η ∈ Set.Icc (0:ℝ) 1 :=
  ⟨le_min zero_le_one (div_nonneg (Finset.sum_nonneg fun w _ => covariance_nonneg hβ v η z w)
    (Color.height_nonneg hβ le_rfl (Local.amplitude_nonneg v η) z)), min_le_left _ _⟩

theorem measurable_portion (hβ : 0 ≤ β) (v : SpinSpace N) (S : Finset Site) (z : Site) :
    Measurable (portion β v S z) :=
  measurable_const.min ((Finset.measurable_sum _ fun w _ => measurable_covariance hβ v z w).div
    (measurable_lifted hβ none v z))

theorem dose_mem (hβ : 0 ≤ β) (E : Axes N) (n : ℕ) (S : Finset Site) (i : Site)
    (η : SpinConfiguration N) : dose β E n S i η ∈ Set.Icc (0:ℝ) (2 * (box (reach n)).card) := by
  have hp (z) := portion_mem hβ E.p S z η
  have hq (z) := portion_mem hβ E.q S z η
  refine ⟨Finset.sum_nonneg fun z _ => add_nonneg (hp z).1 (hq z).1, ?_⟩
  refine (Finset.sum_le_card_nsmul _ _ 2 fun z _ => by linarith only [(hp z).2, (hq z).2]).trans_eq ?_
  rw [card_window, nsmul_eq_mul, mul_comm]

theorem measurable_dose (hβ : 0 ≤ β) (E : Axes N) (n : ℕ) (S : Finset Site) (i : Site) :
    Measurable (dose β E n S i) :=
  Finset.measurable_sum _ fun z _ => (measurable_portion hβ E.p S z).add (measurable_portion hβ E.q S z)

/-- The mean of a portion. -/
theorem exists_portion (hβ : 0 ≤ β) (h : HasDecay β E ν v) (ht : HasPowerTail β E ν v) :
    ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧ ∀ (z : Site) (l : ℝ) (S : Finset Site), 0 ≤ l →
      (∀ w ∈ S, l ≤ dist z w) → ∫⁻ η, ENNReal.ofReal (portion β v S z η) ∂(shade E ν).toMeasure ≤
        ENNReal.ofReal (C * stretch c l) := by
  obtain ⟨K, κ, hK, hκ, h1⟩ := h.sum_le hβ
  obtain ⟨C, c, hc, hc1, h2⟩ := ht
  have hC : 0 ≤ C := by
    have h3 := measureReal_nonneg.trans (h2 0 1 one_pos)
    rwa [Real.one_rpow, mul_one] at h3
  refine ⟨C + K, κ * (c / 2), add_nonneg hC hK, by positivity, fun z l S hl hS => ?_⟩
  have h3 := lintegral_ratio_le (μ := (shade E ν).toMeasure) (Q := portion β v S z)
    (X := fun η => height β 0 (amplitude v η) z)
    (d := fun η => ∑ w ∈ S, covariance β 0 (amplitude v η) z w) (measurable_lifted hβ none v z)
    (fun η => Finset.sum_nonneg fun w _ => covariance_nonneg hβ v η z w)
    (integrable_finsetSum _ fun w _ => integrable_covariance hβ v z w) zero_le_one hK hc1
    (stretch_pos κ l) (stretch_le_one hκ.le hl) (h1 z l S hl hS) (ae_of_all _ fun η => ?_)
    fun t ht => h2 z t ht
  · rwa [one_mul, stretch_rpow] at h3
  · refine ⟨min_le_left _ _, ?_⟩
    have h4 : 0 ≤ height β 0 (amplitude v η) z :=
      Color.height_nonneg hβ le_rfl (Local.amplitude_nonneg v η) z
    have h5 : 0 ≤ ∑ w ∈ S, covariance β 0 (amplitude v η) z w :=
      Finset.sum_nonneg fun w _ => covariance_nonneg hβ v η z w
    refine (mul_le_mul_of_nonneg_right (min_le_right _ _) h4).trans ?_
    rcases h4.eq_or_lt with h6 | h6
    · rw [← h6, mul_zero]
      exact h5
    · rw [div_mul_cancel₀ _ h6.ne']

/-- The mean of the product of the weight and the dose. -/
theorem exists_dose (hβ : 0 ≤ β) (hn : 1 ≤ n) (hm : HasMoments β E ν n) (h : HasDecay β E ν E.p)
    (h' : HasDecay β E ν E.q) (ht : HasPowerTail β E ν E.p) (ht' : HasPowerTail β E ν E.q) {p : ℝ}
    (hp : 1 ≤ p) (hp' : p < 7/4) : ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧
      ∀ (i : Site) (l : ℝ) (S : Finset Site), 0 ≤ l →
        (∀ z ∈ move i (box (reach n)), ∀ w ∈ S, l ≤ dist z w) →
          ∫⁻ η, ENNReal.ofReal ((cost β E n i η * dose β E n S i η) ^ p) ∂(shade E ν).toMeasure ≤
            ENNReal.ofReal (C * stretch c l) := by
  obtain ⟨M, hM⟩ := hm (7/4) (by norm_num) (by norm_num)
  obtain ⟨C₁, c₁, hC₁, hc₁, h1⟩ := exists_portion hβ h ht
  obtain ⟨C₂, c₂, hC₂, hc₂, h2⟩ := exists_portion hβ h' ht'
  have h0 (i η) : 0 ≤ cost β E n i η ^ (7/4 : ℝ) :=
    Real.rpow_nonneg (zero_le_one.trans (one_le_cost hβ E n i η)) _
  have hM0 : 0 ≤ M := (integral_nonneg (h0 0)).trans (hM 0).2
  let W : ℝ := (box (reach n)).card
  let c := min c₁ c₂
  have hc : 0 < c := lt_min hc₁ hc₂
  let r := 1 - p / (7/4)
  have hr : 0 < r := sub_pos.mpr ((div_lt_one (by norm_num)).mpr hp')
  let B := (2 * W) ^ (p * (7/4) / (7/4 - p) - 1)
  have hB : 0 ≤ B := Real.rpow_nonneg (by positivity) _
  let C := B * (W * (C₁ + C₂))
  have hC : 0 ≤ C := mul_nonneg hB (mul_nonneg (Nat.cast_nonneg _) (add_nonneg hC₁ hC₂))
  refine ⟨M ^ (p / (7/4)) * C ^ r, c * r, by positivity, by positivity, fun i l S hl hS => ?_⟩
  have h3 : ∫⁻ η, ENNReal.ofReal (dose β E n S i η) ∂(shade E ν).toMeasure ≤
      ENNReal.ofReal (W * (C₁ + C₂) * stretch c l) := by
    have e1 (η) : ENNReal.ofReal (dose β E n S i η) = ∑ z ∈ move i (box (reach n)),
        (ENNReal.ofReal (portion β E.p S z η) + ENNReal.ofReal (portion β E.q S z η)) := by
      rw [dose, ENNReal.ofReal_sum_of_nonneg fun z _ => add_nonneg (portion_mem hβ E.p S z η).1
        (portion_mem hβ E.q S z η).1]
      exact Finset.sum_congr rfl fun z _ => ENNReal.ofReal_add (portion_mem hβ E.p S z η).1
        (portion_mem hβ E.q S z η).1
    simp only [e1]
    have hmz (z : Site) : Measurable fun η => ENNReal.ofReal (portion β E.p S z η) +
        ENNReal.ofReal (portion β E.q S z η) :=
      (measurable_portion hβ E.p S z).ennreal_ofReal.add (measurable_portion hβ E.q S z).ennreal_ofReal
    rw [lintegral_finsetSum _ fun z _ => hmz z]
    have h4 (z) (hz : z ∈ move i (box (reach n))) :
        ∫⁻ η, (ENNReal.ofReal (portion β E.p S z η) + ENNReal.ofReal (portion β E.q S z η))
          ∂(shade E ν).toMeasure ≤ ENNReal.ofReal ((C₁ + C₂) * stretch c l) := by
      rw [lintegral_add_left (measurable_portion hβ E.p S z).ennreal_ofReal, add_mul,
        ENNReal.ofReal_add (mul_nonneg hC₁ (stretch_pos _ _).le)
          (mul_nonneg hC₂ (stretch_pos _ _).le)]
      have hst {κ : ℝ} (hκ : c ≤ κ) : stretch κ l ≤ stretch c l :=
        Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hκ (Real.rpow_nonneg hl _)))
      exact add_le_add ((h1 z l S hl (hS z hz)).trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left (hst (min_le_left _ _)) hC₁)))
          ((h2 z l S hl (hS z hz)).trans (ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_left (hst (min_le_right _ _)) hC₂)))
    refine (Finset.sum_le_sum h4).trans_eq ?_
    rw [Finset.sum_const, card_window, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _), mul_assoc]
  have h5 : ∫⁻ η, ENNReal.ofReal (cost β E n i η ^ (7/4 : ℝ)) ∂(shade E ν).toMeasure ≤
      ENNReal.ofReal M := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hM i).1 (ae_of_all _ (h0 i))]
    exact ENNReal.ofReal_le_ofReal (hM i).2
  refine (lintegral_product_le (measurable_cost hβ E hn i) (measurable_dose hβ E n S i)
    (fun η => zero_le_one.trans (one_le_cost hβ E n i η)) (fun η => (dose_mem hβ E n S i η).1)
    (fun η => (dose_mem hβ E n S i η).2) (by positivity) hp hp' hM0
    (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (add_nonneg hC₁ hC₂)) (stretch_pos _ _).le)
    h5 h3).trans_eq ?_
  refine congrArg ENNReal.ofReal ?_
  change M ^ (p / (7/4)) * (B * (W * (C₁ + C₂) * stretch c l)) ^ r = _
  rw [← mul_assoc B, Real.mul_rpow hC (stretch_pos _ _).le, stretch_rpow, mul_assoc]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Span
end
