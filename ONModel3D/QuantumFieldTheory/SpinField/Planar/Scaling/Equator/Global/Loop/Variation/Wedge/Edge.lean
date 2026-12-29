module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Variation.Wedge.Middle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Reserve the middle third of the slanted edge for a half-disk
reading. At the two ends use the same arclength cutoff R/3, so the
discarded parts are tails of a single infinite corner integral. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Variation.Wedge

open Filter MeasureTheory Real Set
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Shoulder.Corner

variable {S : Finset Sweep.Site → ℝ} {M R : ℝ}

private theorem edge_end (hs : StripEntropy S M) (hf : Inner.FlipInvariant S)
    (hr : 0 < R) {a : ℝ} (ha : 0 ≤ a) (hb : a ≤ R) :
    2 * (∫ y in (0 : ℝ)..a, Lo S angle (y / projection)) ≤
      (∫ y in (0 : ℝ)..a, read S R (7*R) roof y) +
      ∫ y in (R-a)..R, read S R (7*R) roof y := by
  let F := read S R (7*R) roof
  have hi : IntervalIntegrable (fun y => Lo S angle (y/projection)) volume 0 a := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le ha]
    exact Integrable.of_bound ((measurable_Lo S angle).comp
      (measurable_id'.div_const projection)).aestronglyMeasurable M
      (.of_forall fun _ => by rw [Real.norm_eq_abs]; exact Inner.Polygon.rootCost_bound hs.site _ _)
  have hj : IntervalIntegrable F volume 0 a :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le ha).mpr
      (integrable_read hs.site measurable_roof _ _ _ _)
  have hk : IntervalIntegrable (fun y => F (R-y)) volume 0 a := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le ha]
    exact Integrable.of_bound ((measurable_read S measurable_roof R (7*R)).comp
      (measurable_const.sub measurable_id')).aestronglyMeasurable M
      (.of_forall fun _ => by rw [Real.norm_eq_abs]; exact TwoSided.inside_bound hs.site _ _)
  have he := intervalIntegral.integral_comp_sub_left (a := 0) (b := a) F R
  rw [sub_zero] at he
  rw [two_mul, ← he]
  refine add_le_add (intervalIntegral.integral_mono_on ha hi hj fun _ hy => center hs hy.1)
    (intervalIntegral.integral_mono_on ha hi hk fun y hy => ?_)
  have hu := end_vertex hs hf hr.le (sub_nonneg.mpr (hy.2.trans hb))
  rwa [sub_sub_cancel] at hu

theorem edge (hs : StripEntropy S M) (hf : Inner.FlipInvariant S)
    (he : ExteriorDecay S) (hr : 0 < R) :
    2 * projection * (∫ x in (0:ℝ)..R/3, Lo S angle x) +
      R/3 * TwoSided.pressure S (Step.halfDisk (10*R)) 0 ≤
        ∫ y in (0:ℝ)..R, read S R (7*R) roof y := by
  let a := R/3 * projection
  have ha : 0 ≤ a := (mul_pos (by positivity) projection_pos).le
  have hb : a ≤ R/3 := mul_le_of_le_one_right (by positivity) projection_le
  have h₁ : a ≤ R-a := by linarith only [hb, hr]
  have h₂ : R-a ≤ R := sub_le_self _ ha
  let F := read S R (7*R) roof
  have hi (x y) (hx : x ≤ y) : IntervalIntegrable F volume x y :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hx).mpr
      (integrable_read hs.site measurable_roof _ _ _ _)
  have ht := edge_end hs hf hr ha (h₁.trans h₂)
  have hu := intervalIntegral.integral_comp_div (a := 0) (b := a) (Lo S angle) projection_pos.ne'
  rw [zero_div, show a / projection = R/3 from mul_div_cancel_right₀ _ projection_pos.ne',
    smul_eq_mul] at hu
  rw [hu] at ht
  have hm := intervalIntegral.integral_mono_on_of_le_Ioo h₁
    (intervalIntegrable_const (c := TwoSided.pressure S (Step.halfDisk (10*R)) 0))
    (hi _ _ h₁) (fun y hy => middle hs he ⟨ha.trans_lt hy.1, hy.2.trans_le h₂⟩)
  rw [intervalIntegral.integral_const, smul_eq_mul] at hm
  have hp := (abs_nonneg _).trans
    (Lo_half hs.submod hs.site he (Ioo_subset_Ioc_self angle_mem) (le_refl (10*R)))
  have hd := mul_le_mul_of_nonneg_right
    (show R/3 ≤ R-a-a by linarith only [hb]) hp
  have h₃ := intervalIntegral.integral_add_adjacent_intervals (hi _ _ ha) (hi _ _ h₁)
  have h₄ := intervalIntegral.integral_add_adjacent_intervals (hi _ _ (ha.trans h₁)) (hi _ _ h₂)
  dsimp only [F] at hm h₃ h₄
  linarith only [ht, hm, hd, h₃, h₄]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Variation.Wedge
