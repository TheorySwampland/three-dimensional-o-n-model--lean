module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Variation.Wedge.Angle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Power.Corner
import Mathlib.Tactic.Linarith

/-! The first moment of the genuine one-sided corner increment.
Its dependence on the turning angle is monotone, including the end
of zero turn. Thus one angular band controls the full radial tail
needed at the fixed obtuse vertex. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Variation.Wedge

open MeasureTheory Real Set
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Shoulder.Corner

variable {S : Finset Sweep.Site → ℝ} {M a b u : ℝ}

theorem corner_mono (hs : StripEntropy S M) (l : ℝ) :
    MonotoneOn (fun θ => Lo S θ l) (Icc 0 (π/2)) := by
  intro α hα β hβ hab
  apply Inner.Polygon.rootCost_antitone hs.submod hs.site (measurable_sharp β) (measurable_sharp α)
  rcases hα.1.eq_or_lt with h | h
  · rw [← h]
    intro z hz
    exact ⟨hz.1, by simpa only [sin_zero, cos_zero, zero_mul, one_mul, gt_iff_lt] using
      (show z.im < 0 from hz.1)⟩
  have ht := hβ.2.trans_lt (half_lt_self pi_pos)
  rw [sharp_eq_left ⟨h.trans_le hab, ht⟩, sharp_eq_left ⟨h, hab.trans_lt ht⟩]
  exact Shoulder.left_antitone 0 h hab ht

theorem integrable_radial (hs : StripEntropy S M) (θ : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun l => l * Lo S θ l) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  refine Integrable.of_bound (measurable_id'.mul (measurable_Lo S θ)).aestronglyMeasurable
    (b*M) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with l hl
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (ha.trans hl.1.le)]
  exact mul_le_mul hl.2 (Inner.Polygon.rootCost_bound hs.site _ _) (abs_nonneg _) (ha.trans hab)

def radial (S : Finset Sweep.Site → ℝ) (a b θ : ℝ) :=
  ∫ l in a..b, l * Lo S θ l

def moment (S : Finset Sweep.Site → ℝ) (b : ℝ) :=
  ∫ θ in (0:ℝ)..π/2, radial S 0 b θ

theorem radial_mono (hs : StripEntropy S M) (ha : 0 ≤ a) (hab : a ≤ b) :
    MonotoneOn (radial S a b) (Icc 0 (π/2)) :=
  fun _ hα _ hβ h => intervalIntegral.integral_mono_on hab
    (integrable_radial hs _ ha hab) (integrable_radial hs _ ha hab) fun l hl =>
      mul_le_mul_of_nonneg_left (corner_mono hs l hα hβ h) (ha.trans hl.1)

theorem integrable_angle (hs : StripEntropy S M) (ha : 0 ≤ a) (hab : a ≤ b)
    (hu : u ∈ Icc 0 (π/2)) :
    IntervalIntegrable (radial S a b) volume 0 u := by
  apply MonotoneOn.intervalIntegrable
  rw [uIcc_of_le hu.1]
  exact (radial_mono hs ha hab).mono (Icc_subset_Icc_right hu.2)

theorem moment_sub (hs : StripEntropy S M) (ha : 0 ≤ a) (hab : a ≤ b) :
    moment S b - moment S a = ∫ θ in (0:ℝ)..π/2, radial S a b θ := by
  have hp := right_mem_Icc.mpr pi_div_two_pos.le
  rw [moment, moment, ← intervalIntegral.integral_sub
    (integrable_angle hs le_rfl (ha.trans hab) hp) (integrable_angle hs le_rfl ha hp)]
  simp only [radial, intervalIntegral.integral_interval_sub_left
    (integrable_radial hs _ le_rfl (ha.trans hab)) (integrable_radial hs _ le_rfl ha)]

theorem radial_nonneg (hs : StripEntropy S M) (he : ExteriorDecay S)
    (ha : 0 ≤ a) (hab : a ≤ b) (θ : ℝ) : 0 ≤ radial S a b θ :=
  intervalIntegral.integral_nonneg hab fun _ hl =>
    mul_nonneg (ha.trans hl.1) (Lo_nonneg hs.submod hs.site he _ _)

theorem moment_mono (hs : StripEntropy S M) (he : ExteriorDecay S)
    (ha : 0 ≤ a) (hab : a ≤ b) : moment S a ≤ moment S b :=
  sub_nonneg.mp ((moment_sub hs ha hab).symm ▸
    intervalIntegral.integral_nonneg_of_forall pi_div_two_pos.le (radial_nonneg hs he ha hab))

theorem kernel (hs : StripEntropy S M) (he : ExteriorDecay S) {D B : ℝ}
    (hd : 0 ≤ D) (hh : ∀ q > 0, q^2 * TwoSided.pressure S (Step.halfDisk q) 0 ≤ D)
    (hb : B ≤ π/2) : Potential.Power.Corner (Lo S) B D := by
  refine ⟨hd, fun _ hθ l hl => ?_, fun θ _ z => integrable_radial hs θ le_rfl (exp_pos z).le,
    fun _ hu z => integrable_angle hs le_rfl (exp_pos z).le ⟨hu.1.le, hu.2.trans hb⟩⟩
  exact (mul_le_mul_of_nonneg_left (Lo_half hs.submod hs.site he
    ⟨hθ.1, hθ.2.trans hb⟩ (le_refl l)) (sq_nonneg l)).trans (hh _ hl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Variation.Wedge
end
