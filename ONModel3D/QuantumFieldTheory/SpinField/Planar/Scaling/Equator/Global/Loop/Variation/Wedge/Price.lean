module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Variation.Wedge.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Variation.Wedge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The half-disk gap and the first moment of one obtuse corner suffice
for a recurrence with a strict contraction in the forward direction.
The recurrence also holds below unit scale by the site estimate. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Variation.Wedge

open MeasureTheory Real Set
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Arm.Slot.Step.Jump.Flat

variable {S : Finset Sweep.Site → ℝ} {M K r : ℝ}

theorem scaled_gap (hs : StripEntropy S M) (hf : Inner.FlipInvariant S) (he : ExteriorDecay S)
    (hk : 0 ≤ K) (hh : Step.HalfBound S K) (hr : 0 < r) :
    r^2 * Erase.B S r ≤ 100*M + 150*excess S (r/10) (8*(r/10)) + 1800 * rayTail S (r/30) := by
  have hx := excess_nonneg hs.submod hs.translate hs.nonneg (r/10)
    (show 0 ≤ 8*(r/10) by positivity)
  have hm := (abs_nonneg _).trans (hs.site 0 ∅)
  have ht := ray_nonneg hs he (show 0 < r/30 by positivity)
  rcases le_total r 10 with h | h
  · have hu := mul_le_mul (show r^2 ≤ 100 by nlinarith only [h,hr])
      ((le_abs_self _).trans (TwoSided.pressure_bound hs.site (Step.halfDisk r) 0))
      (Erase.B_nonneg hs he r) (by norm_num)
    change r^2 * Erase.B S r ≤ 100*M at hu
    linarith only [hu,hx,ht]
  have hu := gap hs hf he hk hh (show 1 ≤ r/10 by linarith only [h])
  rw [show 10*(r/10) = r by ring, show r/10/3 = r/30 by ring] at hu
  have hv := mul_le_of_le_one_left ht projection_le
  unfold rayTail at hv ⊢
  unfold Erase.B
  linarith only [hu,hv,hm]

theorem price_next (hs : StripEntropy S M) (hf : Inner.FlipInvariant S) (he : ExteriorDecay S)
    (hk : 0 ≤ K) (hh : Step.HalfBound S K) (hr : 0 < r) :
    price S r ≤ 3/4 * price S (2*r) + 100*M + 150*excess S (r/10) (8*(r/10)) +
      10000 * radial S (r/30) (2*r/30) angle := by
  have h₀ : 0 < r/30 := by positivity
  have ht := ray_next hs he hk hh h₀
  have hh' := radial_nonneg hs he h₀.le (show r/30 ≤ 2 * (r/30) by linarith) angle
  have hu := ray_nonneg hs he (mul_pos two_pos h₀)
  rw [show 2 * (r/30) = 2*r/30 by ring] at ht hh' hu
  unfold price
  linarith only [disk_next hs he hk hh hr, scaled_gap hs hf he hk hh hr, ht, hh', hu,
    disk_nonneg hs he (mul_pos two_pos hr)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Variation.Wedge
