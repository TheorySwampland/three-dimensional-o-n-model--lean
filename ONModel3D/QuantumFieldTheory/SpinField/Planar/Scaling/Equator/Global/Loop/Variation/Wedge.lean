module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Variation.Wedge.Edge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Variation.Wedge.Motion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Variation.Wedge.Strip
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The two slanted edges remove the strip ceiling exactly. At every
radius the remaining half-disk cost is controlled by one straight arm
and the tail of an obtuse corner. No straight-band bound is used. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Variation.Wedge

open MeasureTheory Real Set
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Shoulder.Corner

variable {S : Finset Sweep.Site → ℝ} {M R K B A : ℝ}

private theorem pair (hs : StripEntropy S M) (hf : Inner.FlipInvariant S) (hr : 0 < R) :
    (∫ y in Ioo (-R) R, read S R (7*R) roof y) =
      2 * ∫ y in (0:ℝ)..R, read S R (7*R) roof y := by
  have h₁ := (intervalIntegrable_iff_integrableOn_Ioo_of_le (neg_nonpos.mpr hr.le)).mpr
    (integrable_read hs.site measurable_roof R (7*R) _ _)
  have h₂ := (intervalIntegrable_iff_integrableOn_Ioo_of_le hr.le).mpr
    (integrable_read hs.site measurable_roof R (7*R) _ _)
  have ht := intervalIntegral.integral_comp_neg (a := 0) (b := R) (read S R (7*R) roof)
  simp only [neg_zero, reflect hf] at ht
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le (neg_le_self hr.le),
    ← intervalIntegral.integral_add_adjacent_intervals h₁ h₂, ← ht, two_mul]

theorem gap (hs : StripEntropy S M) (hf : Inner.FlipInvariant S) (he : ExteriorDecay S)
    (hk : 0 ≤ K) (hh : Step.HalfBound S K) (hr : 1 ≤ R) :
    2/3 * R^2 * TwoSided.pressure S (Step.halfDisk (10*R)) 0 ≤
      excess S R (8*R) + 4 * projection * (R * ∫ x in Ioi (R/3), Lo S angle x) := by
  have hR := zero_lt_one.trans_le hr
  have hm := mass_eq hs hf he hk hh
  have hi := integrable_Lo hs.submod hs.site he hk hh (Ioo_subset_Ioc_self angle_mem)
  rw [← intervalIntegral.integral_interval_add_Ioi hi
    (hi.mono_set (Ioi_subset_Ioi (by positivity : 0 ≤ R/3)))] at hm
  have hu := (sweep hs measurable_roof (fun _ => roof_bound) hr (untied R)).trans
    (strip hs hf he hk hh hr)
  rw [pair hs hf hR] at hu
  have h : 2/3 * R * TwoSided.pressure S (Step.halfDisk (10*R)) 0 ≤
      excess S R (8*R) / R + 4 * projection * (∫ x in Ioi (R/3), Lo S angle x) := by
    linarith only [edge hs hf he hR, hu, hm]
  have ht := mul_le_mul_of_nonneg_left h hR.le
  rw [mul_add, mul_div_cancel₀ _ hR.ne'] at ht
  linarith only [ht]

theorem half_bound (hs : StripEntropy S M) (hf : Inner.FlipInvariant S) (he : ExteriorDecay S)
    (hk : 0 ≤ K) (hh : Step.HalfBound S K)
    (hx : ∀ R ≥ (1:ℝ), excess S R (8*R) ≤ B)
    (ht : ∀ R ≥ (1:ℝ), R * (∫ x in Ioi (R/3), Lo S (π/3) x) ≤ A) :
    ∃ D, 0 ≤ D ∧ ∀ q > 0, q ^ 2 * TwoSided.pressure S (Step.halfDisk q) 0 ≤ D := by
  have hm := (abs_nonneg _).trans (hs.site 0 ∅)
  refine ⟨max (100*M) (150*(B + 4*projection*A)), le_max_of_le_left (by positivity), ?_⟩
  intro q hq
  rcases le_total q 10 with h | h
  · exact le_max_of_le_left (mul_le_mul (by nlinarith only [h,hq])
      ((le_abs_self _).trans (TwoSided.pressure_bound hs.site _ _)) (by
        exact (abs_nonneg _).trans
          (Lo_half hs.submod hs.site he (Ioo_subset_Ioc_self angle_mem) (le_refl q))) (by norm_num))
  have hr : 1 ≤ q/10 := by linarith only [h]
  have hg := gap hs hf he hk hh hr
  rw [show 10 * (q/10) = q by ring] at hg
  have hu := hg.trans (add_le_add (hx _ hr)
    (mul_le_mul_of_nonneg_left (ht _ hr) (mul_pos (by norm_num) projection_pos).le))
  exact le_max_of_le_right (by linarith only [hu])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Variation.Wedge
