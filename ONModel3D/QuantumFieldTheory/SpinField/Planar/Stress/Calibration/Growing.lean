module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Calibration.Probe

/-!
# Growing-width replacement on an arbitrary mesh

The comparison is applied to a whole family of six-pair templates. A fixed
proportion of the physical separation controls the prediction, although the
width in lattice steps tends to infinity at an arbitrary rate.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed

open Critical Critical.Interaction NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

open Scaling Construction

namespace Calibrated

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {Δ B ε C M ρ : ℝ}
    {z : Spacing → Spacing} {D : Calibration} {c : Part}
    {a : ℕ → Spacing} {p : ℕ → ℕ} {X : Observable}

local notation "U" => fun R => template Δ B z R (polarization c)
local notation "V" => template Δ B z (D.base c) (polarization c)
local notation "w" => D.factor c
local notation "L" => D.coefficient c

/-- A single bound for all wide templates. The threshold is a fixed multiple
of the original width, not a constant chosen separately for each probe. -/
theorem template_decay (h : Calibrated ν Δ B z D) (hε : 0 < ε)
    (hf : FiniteComparison ν Δ c ε C) (hs : TemplateStart ν Δ B z c ε M) :
    ∃ K : ℕ, 0 < K ∧ ∃ A : ℝ, 0 < A ∧ ∀ᶠ R : ℕ+ in atTop, ∀ n, K * R.val ≤ n →
      (n : ℝ) ^ 3 * prediction (U R - L (U R) • V) n ≤
        A * ((R.val : ℝ) / n) ^ (ε / 2) := by
  obtain ⟨H, θ, e, t₀, ht, href, he⟩ := h.reference hε hf
  obtain ⟨K₀, hK₀, hcomp⟩ := href.uniform ht hf one_pos
  obtain ⟨K, hK, hstart⟩ := hs 1 one_pos K₀
  let j := K * 16
  have hj : 0 < j := Nat.mul_pos (hK₀.trans_le hK) (by decide)
  let B₀ := |M| + 2 * H * 2
  have hB₀ : 0 < B₀ := by
    have := ht.height
    unfold B₀
    positivity
  refine ⟨j, hj, 4 * 2 ^ (ε / 2) * (j : ℝ) ^ (ε / 2) * B₀,
    by positivity, ?_⟩
  have hr := tendsto_PNat_val_atTop_atTop.eventually (eventually_ge_atTop (D.base c).val)
  filter_upwards [hstart, hr] with R hR hrR n hn
  let r := 16 * R.val
  let t := K * r
  have et : t = j * R.val := (Nat.mul_assoc K 16 R.val).symm
  have htn : t ≤ n := et ▸ hn
  have hrt : r ≤ t := Nat.le_mul_of_pos_left r (hK₀.trans_le hK)
  have hRr : R.val ≤ r := Nat.le_mul_of_pos_left _ (by decide)
  have hu := admissible_template Δ B z R c
  have eq : L (U R) = leading ν Δ c (antipodal ν Δ c V) (U R) :=
    (h.coefficient_eq_leading hu).trans (leading_congr (eventually_atTop.mpr ⟨t₀, he⟩))
  have hp₀ := (hcomp r (hrR.trans hRr) t (Nat.mul_le_mul_right _ hK)
    (U R) hu (dependsOn_box_mono hRr (template_dependsOn _ _ _ _ _)) M hR.1).2 n htn
  have hb : |antipodal ν Δ c (U R) t| ≤ 2 := by
    have h₁ : |antipodal ν Δ c (U R) t - 1| ≤ 1 := hR.2
    exact abs_le.mpr ⟨by linarith [(abs_le.mp h₁).1], by linarith [(abs_le.mp h₁).2]⟩
  have hb₀ : M + 2 * H * |antipodal ν Δ c (U R) t| ≤ B₀ :=
    add_le_add (le_abs_self M) (mul_le_mul_of_nonneg_left hb (by linarith [ht.height]))
  rw [eq]
  refine (hp₀.last (hrt.trans htn) ((Nat.mul_pos hj R.pos).trans_le hn)).trans ?_
  refine (mul_le_mul_of_nonneg_left hb₀ (by positivity)).trans ?_
  rw [et, Nat.cast_mul, mul_div_assoc, Real.mul_rpow (by positivity) (by positivity)]
  exact le_of_eq (by ring)

/-- Replace a coefficient in the residual, keeping its sign and its absolute
prediction error separate. -/
theorem prediction_recombine {Y : Observable} (hX : IsBoundedObservable X)
    (hY : IsBoundedObservable Y) (d b : ℝ) (n : ℕ) :
    prediction (d • X - Y) n ≤ |d| * prediction (X - b • Y) n +
      |d * b - 1| * prediction Y n := by
  have hb := prediction_add_le ((hX.sub (hY.smul b)).smul d) (hY.smul (d * b - 1)) n
  have he : d • (X - b • Y) + (d * b - 1) • Y = d • X - Y := by
    rw [smul_sub, smul_smul, sub_smul, one_smul]
    abel
  rwa [he, prediction_smul, prediction_smul] at hb

/-- Vanishing normalized error at any radius growing faster than the width. -/
theorem growing_error (h : Calibrated ν Δ B z D) (hε : 0 < ε)
    (hf : FiniteComparison ν Δ c ε C) (hs : TemplateStart ν Δ B z c ε M)
    {R : ℕ → ℕ+} (hR : Tendsto R atTop atTop) (hp : Tendsto p atTop atTop)
    (hr : Tendsto (fun k => ((R k).val : ℝ) / p k) atTop (𝓝 0)) :
    Tendsto (fun k => (p k : ℝ) ^ 3 *
      prediction (w (R k).val • U (R k) - V) (p k) / w (p k)) atTop (𝓝 0) := by
  obtain ⟨K, hK, A, hA, hdec⟩ := h.template_decay hε hf hs
  obtain ⟨F, hF, href⟩ := h.reference_bound hε hf
  obtain ⟨_, _, hcal⟩ := h
  obtain ⟨hw, _, hslow, _, _, hunit, _⟩ := hcal c
  have hpow := (hslow.tendsto_weighted_width hw hR hp hr (half_pos hε)).const_mul A
  have hcoeff := (((hunit.comp hR).sub_const 1).abs).mul_const F
  have hlim := hpow.add hcoeff
  rw [mul_zero, sub_self, abs_zero, zero_mul, add_zero] at hlim
  refine squeeze_zero' (.of_forall fun k =>
    div_nonneg (mul_nonneg (by positivity) (prediction_nonneg _ _)) (hw _).le) ?_ hlim
  have hkr := hr.const_mul (K : ℝ)
  rw [mul_zero] at hkr
  filter_upwards [hR.eventually hdec, hp.eventually href,
    hp.eventually (eventually_gt_atTop 0), hkr.eventually_lt_const zero_lt_one]
    with k hdk hfk hpk hsmall
  have hpos : 0 < (p k : ℝ) := by exact_mod_cast hpk
  rw [← mul_div_assoc, div_lt_one hpos] at hsmall
  have hle : K * (R k).val ≤ p k := by exact_mod_cast hsmall.le
  have hu := hdk (p k) hle
  have hsub := prediction_recombine (template_bounded Δ B z (R k) (polarization c))
    (template_bounded Δ B z (D.base c) (polarization c)) (w (R k).val) (L (U (R k))) (p k)
  rw [abs_of_pos (hw _), mul_comm (w (R k).val) (L (U (R k)))] at hsub
  have hw₁ := hw (p k)
  have hw₂ := hw (R k).val
  refine (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hsub (by positivity : (0 : ℝ) ≤ (p k : ℝ) ^ 3)) hw₁.le).trans ?_
  rw [mul_add, add_div]
  apply add_le_add
  · have hv := mul_le_mul_of_nonneg_left hu (div_pos hw₂ hw₁).le
    exact (le_of_eq (by ring)).trans (hv.trans (le_of_eq (by ring)))
  · rw [mul_left_comm, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hfk (abs_nonneg _)

/-- At a fixed positive physical radius, the growing and reference readings
have a prediction difference tending to zero. -/
theorem tendsto_growing_width (h : Calibrated ν Δ B z D) (hε : 0 < ε)
    (hf : FiniteComparison ν Δ c ε C) (hs : TemplateStart ν Δ B z c ε M)
    (ha : Vanishing a) {R : ℕ → ℕ+} (hR : Fits D a (.growing R))
    (hρ : 0 < ρ) (hp : Tendsto (fun k => (a k).val * (p k : ℝ)) atTop (𝓝 ρ)) :
    Tendsto (fun k => prediction
      (readPart Δ B z D (a k) k (polarization c) c (.growing R) -
        readPart Δ B z D (a k) k (polarization c) c .reference) (p k))
      atTop (𝓝 0) := by
  have he := h.growing_error hε hf hs hR.1 (tendsto_radius_steps ha hρ hp)
    (tendsto_width_div_radius hR.2 hρ hp)
  have ht := h.tendsto_prediction_multiplier (X := fun k => w (R k).val • U (R k) - V) ha hρ hp he
  simpa only [readPart, component_polarization, smul_sub] using ht

end Calibrated

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed
end
