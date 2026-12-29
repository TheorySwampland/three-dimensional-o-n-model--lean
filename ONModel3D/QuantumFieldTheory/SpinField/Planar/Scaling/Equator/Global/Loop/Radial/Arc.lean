module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Radial.Arc.Reading
public import UniqueCFT.Entropy.Loop.Fillet.Jacobian
public import UniqueCFT.Entropy.Loop.Fillet.Charge
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith

/-! Angular projection of the unit force. Both straight extensions are
read on the same horizontal ray after reflecting the tilted end. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Radial.Arc

open MeasureTheory Set Real
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Shoulder Shoulder.Fillet Shoulder.Corner

variable {S : Finset Sweep.Site → ℝ} {M r L K : ℝ}
    (hs : StripEntropy S M) (hf : Inner.FlipInvariant S) (hi : UnitForce S (1/2))
    (hr : 0 < r) (hL : L ∈ Ioc 0 (1/2:ℝ))

private theorem acute (h : L ∈ Ioc 0 (1/2:ℝ)) : L ∈ Ioo 0 (π/2) :=
  ⟨h.1, by linarith only [pi_gt_three,h.2]⟩

include hf hi hr hL in
private theorem ray_integrable :
    IntegrableOn (fun x : ℝ => TwoSided.pressure S (left r L) (x : ℂ)) (Ioi 0) :=
  (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (acute_sine (acute hL)).ne') _).mp
    ((side_change hf (acute hL) r).1.mp
      ((hi r hr L hL).1.mono_set (Ioi_subset_Ioi (rise_nonneg hr.le L))))

include hs hf hi hr hL in
theorem ray_mono (hK : K ∈ Ioc 0 (1/2:ℝ)) (hLK : L ≤ K) :
    c S r L ≤ c S r K :=
  integral_mono_ae (ray_integrable hf hi hr hL) (ray_integrable hf hi hr hK)
    (.of_forall fun x => corner_pressure_mono hs (acute hL) (acute hK) hLK r (x : ℂ))

include hf hi hr hL in
theorem project :
    r * (∫ θ in Ioc 0 L, sin θ * p S r L θ) + sin L * c S r L =
      stripCeiling S / 2 * (1 - cos L) := by
  have h := leftReading_split hf hr.le (acute hL) (hi r hr L hL).1
  rw [(rise_integral hr hL (leftReading S r L)).2] at h
  simp only [sideReading, mul_assoc, integral_const_mul] at h
  exact h.symm.trans (hi r hr L hL).2.1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Radial.Arc
