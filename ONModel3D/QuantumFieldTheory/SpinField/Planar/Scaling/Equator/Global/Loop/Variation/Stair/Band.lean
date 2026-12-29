module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Variation.Wedge.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Aperture
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The entries of the staircase are radial blocks of the
first moment of an infinite corner. Decreasing the angular label
lowers every entry, even at negative spatial indices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Variation.Stair

open MeasureTheory Real Set
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Shoulder.Corner
open Potential.Power (Corner firstMoment)

def band (S : Finset Sweep.Site → ℝ) (b : ℕ → ℝ) (j : ℕ) (m : ℤ) :=
  Wedge.radial S (2^m) (2^(m+1)) (b j)

variable {S : Finset Sweep.Site → ℝ} {b : ℕ → ℝ} {M B D : ℝ}

theorem double (m : ℤ) : (2:ℝ)^(m+1) = 2 * 2^m := by
  rw [zpow_add₀ two_ne_zero, zpow_one, mul_comm]

theorem increase (m : ℤ) : (2:ℝ)^m ≤ 2^(m+1) := by
  rw [double]
  exact le_mul_of_one_le_left (by positivity) one_le_two

theorem nonneg (hs : StripEntropy S M) (he : ExteriorDecay S) (j : ℕ) (m : ℤ) :
    0 ≤ band S b j m :=
  Wedge.radial_nonneg hs he (by positivity) (increase m) (b j)

theorem antitone (hs : StripEntropy S M) (hb : Potential.Aperture b B) (hB : B ≤ π/2)
    (m : ℤ) : Antitone (fun j => band S b j m) := by
  have hv (j) : b j ∈ Icc 0 (π/2) := ⟨(hb.valid j).1.le, (hb.valid j).2.trans hB⟩
  exact fun _ _ h => Wedge.radial_mono hs (by positivity) (increase m) (hv _) (hv _) (hb.order h)

theorem upper (hs : StripEntropy S M) (hb : Potential.Aperture b B)
    (hc : Corner (Lo S) B D) (j : ℕ) (m : ℤ) : band S b j m ≤ D * log 2 := by
  have h₀ : 0 < (2:ℝ)^m := by positivity
  have h₁ : 0 < (2:ℝ)^(m+1) := by positivity
  have hp := hc.moment (hb.valid j) (log (2^(m+1))) (log (2^m))
  rw [firstMoment, firstMoment, exp_log h₁, exp_log h₀,
    intervalIntegral.integral_interval_sub_left (Wedge.integrable_radial hs _ le_rfl h₁.le)
      (Wedge.integrable_radial hs _ le_rfl h₀.le),
    ← log_div h₁.ne' h₀.ne', double, mul_div_cancel_right₀ _ h₀.ne',
    abs_of_nonneg (log_nonneg one_le_two)] at hp
  rw [band, Wedge.radial, double]
  exact (le_abs_self _).trans hp

theorem pays (hs : StripEntropy S M) (he : ExteriorDecay S) (j : ℕ) (m : ℤ) :
    2^m * (∫ x in (2:ℝ)^m..(2:ℝ)^(m+1), Lo S (b j) x) ≤ band S b j m := by
  have hi : IntervalIntegrable (Lo S (b j)) volume ((2:ℝ)^m) (2^(m+1)) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (increase m)]
    exact Integrable.of_bound (measurable_Lo S _).aestronglyMeasurable M
      (.of_forall fun _ => by rw [Real.norm_eq_abs]; exact Inner.Polygon.rootCost_bound hs.site _ _)
  rw [← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_mono_on (increase m) (hi.const_mul _)
    (Wedge.integrable_radial hs _ (by positivity) (increase m))
    fun _ hx => mul_le_mul_of_nonneg_right hx.1 (Lo_nonneg hs.submod hs.site he _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Variation.Stair
end
