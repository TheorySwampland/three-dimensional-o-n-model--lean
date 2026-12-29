module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Variation.Wedge.Envelope
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Variation.Wedge.Band
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Retain the actual tails at the two ends of a radial window.
A running maximum would count a single large value at every later
endpoint, even if all the intervening shells had small cost. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Variation.Wedge

open MeasureTheory Real Set
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Arm.Slot.Step.Jump.Flat
open Shoulder.Corner

def diskTail (S : Finset Sweep.Site → ℝ) (r : ℝ) := r * Erase.tail S r

def rayTail (S : Finset Sweep.Site → ℝ) (r : ℝ) := r * (∫ x in Ioi r, Lo S angle x)

def price (S : Finset Sweep.Site → ℝ) (r : ℝ) := diskTail S r + 8192 * rayTail S (r/30)

variable {S : Finset Sweep.Site → ℝ} {M K r : ℝ}

theorem disk_nonneg (hs : StripEntropy S M) (he : ExteriorDecay S) (hr : 0 < r) :
    0 ≤ diskTail S r := mul_nonneg hr.le (integral_nonneg (Erase.B_nonneg hs he))

theorem ray_nonneg (hs : StripEntropy S M) (he : ExteriorDecay S) (hr : 0 < r) :
    0 ≤ rayTail S r := mul_nonneg hr.le (integral_nonneg (Lo_nonneg hs.submod hs.site he angle))

theorem disk_le_price (hs : StripEntropy S M) (he : ExteriorDecay S) (hr : 0 < r) :
    diskTail S r ≤ price S r :=
  le_add_of_nonneg_right (mul_nonneg (by norm_num) (ray_nonneg hs he (by positivity)))

theorem price_nonneg (hs : StripEntropy S M) (he : ExteriorDecay S) (hr : 0 < r) :
    0 ≤ price S r := (disk_nonneg hs he hr).trans (disk_le_price hs he hr)

theorem ray_le (hs : StripEntropy S M) (he : ExteriorDecay S)
    (hk : 0 ≤ K) (hh : Step.HalfBound S K) (hr : 0 < r) :
    rayTail S r ≤ diskTail S r := by
  have hi := integrable_Lo hs.submod hs.site he hk hh (Ioo_subset_Ioc_self angle_mem)
  have hu (x : ℝ) : Lo S angle x ≤ Erase.B S x := (le_abs_self _).trans
    (Lo_half hs.submod hs.site he (Ioo_subset_Ioc_self angle_mem) (le_refl x))
  exact mul_le_mul_of_nonneg_left (integral_mono (hi.mono_set (Ioi_subset_Ioi hr.le))
    ((Erase.integrable_B hs he hk hh).mono_set (Ioi_subset_Ioi hr.le)) hu) hr.le

theorem price_le (hs : StripEntropy S M) (he : ExteriorDecay S)
    (hk : 0 ≤ K) (hh : Step.HalfBound S K) (hr : 0 < r) :
    price S r ≤ 8193 * budget S r := by
  have hp : 0 < r/30 := by positivity
  have hu := (ray_le hs he hk hh hp).trans ((budget_tail hs he hk hh hp).trans
    (budget_mono hs he hk hh hp hr (by linarith only [hr])))
  unfold price diskTail
  linarith only [hu, budget_tail hs he hk hh hr]

theorem disk_next (hs : StripEntropy S M) (he : ExteriorDecay S)
    (hk : 0 ≤ K) (hh : Step.HalfBound S K) (hr : 0 < r) :
    diskTail S r ≤ r^2 * Erase.B S r + diskTail S (2*r) / 2 := by
  have h₂ : r ≤ 2*r := by linarith
  have hi := (Erase.integrable_B hs he hk hh).mono_set (Ioi_subset_Ioi hr.le)
  have hu : (∫ x in r..2*r, Erase.B S x) ≤ r * Erase.B S r := by
    have hl := intervalIntegral.integral_mono_on h₂
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le h₂).mpr (hi.mono_set Ioc_subset_Ioi_self))
      (intervalIntegrable_const (c := Erase.B S r)) fun x hx =>
        TwoSided.pressure_antitone hs.submod hs.site (Step.window_halfDisk r).measurable
          (Step.window_halfDisk x).measurable
          (inter_subset_inter_left _ (Metric.ball_subset_ball hx.1)) _
    simpa only [intervalIntegral.integral_const, show 2*r-r = r by ring, smul_eq_mul] using hl
  rw [diskTail, Erase.tail, ← intervalIntegral.integral_interval_add_Ioi hi
    (hi.mono_set (Ioi_subset_Ioi h₂)), diskTail, Erase.tail]
  linarith only [mul_le_mul_of_nonneg_left hu hr.le]

theorem ray_next (hs : StripEntropy S M) (he : ExteriorDecay S)
    (hk : 0 ≤ K) (hh : Step.HalfBound S K) (hr : 0 < r) :
    rayTail S r ≤ radial S r (2*r) angle + rayTail S (2*r) / 2 := by
  have h₂ : r ≤ 2*r := by linarith
  have hi := (integrable_Lo hs.submod hs.site he hk hh (Ioo_subset_Ioc_self angle_mem)).mono_set
    (Ioi_subset_Ioi hr.le)
  have hu := intervalIntegral.integral_mono_on h₂ ((corner_interval hs r _ h₂).const_mul r)
    (integrable_radial hs angle hr.le h₂) fun x hx =>
      mul_le_mul_of_nonneg_right hx.1 (Lo_nonneg hs.submod hs.site he _ _)
  rw [intervalIntegral.integral_const_mul] at hu
  rw [rayTail, ← intervalIntegral.integral_interval_add_Ioi hi
    (hi.mono_set (Ioi_subset_Ioi h₂)), rayTail, radial]
  linarith only [hu]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Variation.Wedge
end
