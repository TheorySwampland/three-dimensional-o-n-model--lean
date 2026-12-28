module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Correction
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! On a late interval, the smoothing and boundary errors share the
same exponential comparison as the envelope. A peak visible above the
error supplies a whole block of integer sites with a uniform gain. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak

open Selection.Speed Filter Set Real

/-- A physical lower bound on the signal near a half maximizer. -/
def Width (b : ℝ → ℝ) (t₀ β ν L R κ : ℝ) : Prop :=
  ∀ s ∈ Icc L R, exponential b t₀ ν s ≤ 2 * b s → error β s ≤ b s →
    ∀ t : ℝ, |t - s| ≤ 2 * (⌈1 / ν⌉₊ : ℝ) → κ * b s ≤ b t

/-- The threshold in the positive part of the one-step estimate.
It is independent of the rate of the exponential. -/
def fraction (κ : ℝ) : ℝ := κ / (3 * exp 2)

/-- On the late half-line, weighting an error by the displacement to
a second point makes it no larger than the error at that point. -/
def Slow (β ν L : ℝ) : Prop :=
  ∀ x ≥ L, ∀ y ≥ L, weight ν x y * error β x ≤ error β y

variable {b : ℝ → ℝ} {t₀ β ν L R κ B : ℝ}

theorem eventually_slow (hβ : 0 < β) (hβ' : β < 1) (hν : 0 < ν) :
    ∀ᶠ L in atTop, Slow β ν L := by
  have ht := tendsto_rpow_neg_atTop (sub_pos.mpr hβ')
  rw [neg_sub] at ht
  filter_upwards [eventually_gt_atTop 0, ht.eventually (ge_mem_nhds hν)] with L hL hl
  intro x hx y hy
  have hx' := hL.trans_le hx
  rcases le_total x y with h | h
  · have hxy := Real.rpow_le_rpow_of_nonpos hx' h (sub_nonpos.mpr hβ'.le)
    have hxν := (Real.rpow_le_rpow_of_nonpos hL hx (sub_nonpos.mpr hβ'.le)).trans hl
    have hy' := hL.trans_le hy
    have he := mul_le_mul_of_nonneg_right hxy hy'.le
    rw [Real.rpow_sub_one hy'.ne', div_mul_cancel₀ _ hy'.ne'] at he
    have eq : x ^ (β - 1) * x = x ^ β := by
      rw [Real.rpow_sub_one hx'.ne', div_mul_cancel₀ _ hx'.ne']
    rw [weight, error, error, ← exp_add, exp_le_exp, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr h)]
    linarith only [he, eq, mul_le_mul_of_nonneg_right hxν (sub_nonneg.mpr h)]
  · exact (mul_le_of_le_one_left (error_pos _ _).le (weight_le_one hν.le _ _)).trans
      (error_antitone hβ (hL.le.trans hy) hx'.le h)

theorem Slow.sigma_le (he : Slow β ν L) (hν : 0 ≤ ν) (R : ℝ)
    {x y : ℝ} (hx : L ≤ x) (hy : L ≤ y) :
    weight ν x y * sigma β ν L R x ≤ sigma β ν L R y := by
  rw [sigma, sigma, mul_add]
  apply add_le_add (he _ hx _ hy)
  rw [weight, boundary, boundary, ← exp_add, exp_le_exp, ← mul_add]
  apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr hν)
  rcases le_total (x - L) (R - x) with h | h
  · rw [min_eq_left h]
    exact (min_le_left _ _).trans (by linarith only [neg_le_abs (x - y)])
  · rw [min_eq_right h]
    exact (min_le_right _ _).trans (by linarith only [le_abs_self (x - y)])

theorem exp_le_weight (hν : 0 < ν) (hν' : ν ≤ 1) {s t : ℝ}
    (hd : |s - t| ≤ (⌈1 / ν⌉₊ : ℝ)) : exp (-2) ≤ weight ν s t := by
  have hm := Nat.ceil_lt_add_one (div_nonneg zero_le_one hν.le)
  have hh := mul_le_mul_of_nonneg_left (hd.trans hm.le) hν.le
  rw [mul_add, mul_div_cancel₀ _ hν.ne', mul_one] at hh
  rw [weight, exp_le_exp, neg_mul, neg_le_neg_iff]
  linarith only [hh, hν']

theorem weight_exponential (hν : 0 ≤ ν) (hb : ∀ s ≥ t₀, 0 ≤ b s) (hB : ∀ s ≥ t₀, b s ≤ B)
    (s t : ℝ) : weight ν s t * exponential b t₀ ν s ≤ exponential b t₀ ν t := by
  refine (mul_le_mul_of_nonneg_left (exponential_le_mul hν hb hB s t)
    (weight_pos _ _ _).le).trans ?_
  rw [← mul_assoc, weight, ← exp_add, neg_mul, neg_add_cancel, exp_zero, one_mul]

theorem amplitude_nonneg (hν : 0 ≤ ν) (hb : ∀ s ≥ t₀, 0 ≤ b s) (hB : ∀ s ≥ t₀, b s ≤ B)
    (β L R t : ℝ) : 0 ≤ amplitude b t₀ β ν L R t :=
  add_nonneg (exponential_nonneg hν hb hB _) (sigma_pos _ _ _ _ _).le

/-- Exposure of the peak at its own center follows from the half
maximum at the observation time. This also pays for both errors. -/
theorem exposure (hν : 0 ≤ ν) (hb : ∀ s ≥ t₀, 0 ≤ b s) (hB : ∀ s ≥ t₀, b s ≤ B)
    (he : Slow β ν L) {s j : ℝ} (hs : L ≤ s) (hj : L ≤ j)
    (hmax : exponential b t₀ ν j ≤ 2 * (weight ν s j * b s))
    (hhigh : 2 * sigma β ν L R j ≤ exponential b t₀ ν j) :
    exponential b t₀ ν s ≤ 2 * b s ∧ sigma β ν L R s ≤ b s := by
  constructor
  · apply le_of_mul_le_mul_left _ (weight_pos ν s j)
    rw [mul_left_comm]
    exact (weight_exponential hν hb hB s j).trans hmax
  · apply le_of_mul_le_mul_left _ (weight_pos ν s j)
    exact (he.sigma_le hν R hs hj).trans (by linarith only [hmax, hhigh])

/-- Every site within one peak width is above the fixed fraction of
its own amplitude, provided that it is still inside the outer interval. -/
theorem Width.active (hw : Width b t₀ β ν L R κ) (hκ : 0 < κ)
    (hν : 0 < ν) (hν' : ν ≤ 1) (hb : ∀ s ≥ t₀, 0 ≤ b s) (hB : ∀ s ≥ t₀, b s ≤ B)
    (he : Slow β ν L) {s t : ℝ} (hs : s ∈ Icc L R) (ht : L ≤ t)
    (hm : exponential b t₀ ν s ≤ 2 * b s) (hσ : sigma β ν L R s ≤ b s)
    (hd : |t - s| ≤ (⌈1 / ν⌉₊ : ℝ)) :
    fraction κ * amplitude b t₀ β ν L R t ≤ b t := by
  have he' : error β s ≤ b s :=
    (le_add_of_nonneg_right (exp_pos _).le).trans hσ
  have hh := hw s hs hm he' t (hd.trans (by linarith only [hd, abs_nonneg (t - s)]))
  have hy : weight ν t s * amplitude b t₀ β ν L R t ≤ 3 * b s := by
    rw [amplitude, mul_add]
    exact (add_le_add ((weight_exponential hν.le hb hB t s).trans hm)
      ((he.sigma_le hν.le R ht hs.1).trans hσ)).trans_eq (by ring)
  have hz := (mul_le_mul_of_nonneg_right (exp_le_weight hν hν' hd)
    (amplitude_nonneg hν.le hb hB β L R t)).trans hy
  rw [exp_neg, inv_mul_le_iff₀ (exp_pos _)] at hz
  refine le_trans ?_ hh
  rw [fraction, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  calc
    _ ≤ κ * (exp 2 * (3 * b s)) := mul_le_mul_of_nonneg_left hz hκ.le
    _ = _ := by ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak
