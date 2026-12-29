module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Variation.Stair.Ramp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Only one side of the local corner comparison is used. Enlarging
the environment outside a ball decreases the corner increment. On
a shorter ray the error in its first moment has an extra ratio of
the two lengths. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Variation.Stair

open MeasureTheory Real Set
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Shoulder.Corner

def Clip (S : Finset Sweep.Site → ℝ) (c C : ℝ) : Prop :=
  ∀ β ∈ Ioc 0 (1/16 : ℝ), ∀ H ≥ (1:ℝ),
    H * (∫ x in (0:ℝ)..H/c, Lo S β x - clipped S β H x) ≤ C

def Torque (S : Finset Sweep.Site → ℝ) (A : ℝ) : Prop :=
  ∀ R ≥ (1:ℝ), ∀ b ≥ R, (∫ x in R..b, x * reading S R x) ≤ A

variable {S : Finset Sweep.Site → ℝ} {M R H a b β c C : ℝ}

theorem integrable_error (hs : StripEntropy S M) (β H a b : ℝ) :
    IntervalIntegrable (fun x => Lo S β x - clipped S β H x) volume a b :=
  (horizontal hs (measurable_sharp β) a b).sub (horizontal hs (measurable_exterior β H) a b)

theorem Clip.cost (h : Clip S c C) (hs : StripEntropy S M)
    (hβ : β ∈ Ioc 0 (1/16)) (hH : 1 ≤ H) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ H/c) :
    (∫ x in a..b, Lo S β x - clipped S β H x) ≤ C / H := by
  have hd := h β hβ H hH
  exact (intervalIntegral.integral_mono_interval ha hab hb
    (.of_forall fun x => sub_nonneg.mpr (clipped_le hs β H x))
    (integrable_error hs β H _ _)).trans
      ((le_div_iff₀' (zero_lt_one.trans_le hH)).mpr hd)

theorem Clip.compare (h : Clip S c C) (hs : StripEntropy S M)
    (hβ : β ∈ Ioc 0 (1/16)) (hH : 1 ≤ H) (hr : 2 * β * H ≤ R)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ H/c) :
    Wedge.radial S a b β ≤ (∫ x in a..b, x * reading S R x) + b * (C / H) := by
  have he := h.cost hs hβ hH ha hab hb
  rw [Wedge.radial, ← sub_le_iff_le_add', ← intervalIntegral.integral_sub
    (Wedge.integrable_radial hs β ha hab) (integrable_reading hs _ _ _)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he (ha.trans hab))
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on hab ((Wedge.integrable_radial hs β ha hab).sub
    (integrable_reading hs _ _ _)) ((integrable_error hs β H _ _).const_mul _) ?_
  intro x hx
  rw [← mul_sub]
  have hu := mul_le_mul_of_nonneg_left (sub_le_sub_left (reading_ge hs hβ hr x) (Lo S β x))
    (ha.trans hx.1)
  exact hu.trans (mul_le_mul_of_nonneg_right hx.2 (sub_nonneg.mpr (clipped_le hs β H x)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Variation.Stair
end
