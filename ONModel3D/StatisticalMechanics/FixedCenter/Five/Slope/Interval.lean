module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith

/-! Scalar calculus on the unit interval. The one-sided derivatives at zero
and one are retained throughout the polynomial approximation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Slope

open MeasureTheory Set

local notation "U" => Set.Icc (0 : ℝ) 1

variable {f g f' g' : ℝ → ℝ} {a b : ℝ}

theorem integral_unit_const (c : ℝ) : (∫ _ in U, c) = c := by
  rw [setIntegral_const, Real.volume_real_Icc]
  simp

theorem integral_unit_id : (∫ x in U, x) = 1/2 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one, integral_id]
  norm_num

theorem integral_unit_pow (n : ℕ) : (∫ x in U, x ^ n) = 1/((n : ℝ)+1) := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one, integral_pow]
  simp

theorem integral_unit_mono (hf : ContinuousOn f U) (hg : ContinuousOn g U)
    (h : ∀ x ∈ U, f x ≤ g x) : (∫ x in U, f x) ≤ ∫ x in U, g x :=
  setIntegral_mono_on hf.integrableOn_Icc hg.integrableOn_Icc measurableSet_Icc h

theorem integral_unit_nonneg (h : ∀ x ∈ U, 0 ≤ f x) : 0 ≤ ∫ x in U, f x :=
  setIntegral_nonneg measurableSet_Icc h

theorem integral_unit_sub (hf : ContinuousOn f U) (hg : ContinuousOn g U) :
    (∫ x in U, f x - g x) = (∫ x in U, f x) - ∫ x in U, g x :=
  integral_sub hf.integrableOn_Icc hg.integrableOn_Icc

theorem integral_unit_add (hf : ContinuousOn f U) (hg : ContinuousOn g U) :
    (∫ x in U, f x + g x) = (∫ x in U, f x) + ∫ x in U, g x :=
  integral_add hf.integrableOn_Icc hg.integrableOn_Icc

/-- A continuously varying derivative on the closed interval. -/
structure Regular (f f' : ℝ → ℝ) : Prop where
  slope : ContinuousOn f' U
  deriv : ∀ x ∈ U, HasDerivWithinAt f (f' x) U x

namespace Regular

theorem cont (h : Regular f f') : ContinuousOn f U :=
  fun x hx => (h.deriv x hx).continuousWithinAt

theorem mono (h : Regular f f') (hp : ∀ x ∈ U, 0 ≤ f' x) : MonotoneOn f U :=
  monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) h.cont
    (fun x hx => (h.deriv x (interior_subset hx)).mono interior_subset)
    fun x hx => hp x (interior_subset hx)

theorem sub (h : Regular f f') (k : Regular g g') :
    Regular (fun x => f x - g x) (fun x => f' x - g' x) :=
  ⟨h.slope.sub k.slope, fun x hx => (h.deriv x hx).sub (k.deriv x hx)⟩

theorem mul (h : Regular f f') (k : Regular g g') :
    Regular (fun x => f x * g x) (fun x => f' x * g x + f x * g' x) :=
  ⟨(h.slope.mul k.cont).add (h.cont.mul k.slope), fun x hx => (h.deriv x hx).mul (k.deriv x hx)⟩

theorem scale (h : Regular f f') (c : ℝ) : Regular (fun x => c * f x) (fun x => c * f' x) :=
  ⟨continuousOn_const.mul h.slope, fun x hx => (h.deriv x hx).const_mul c⟩

theorem integral (h : Regular f f') (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a ≤ b) :
    (∫ x in Icc a b, f' x) = f b - f a := by
  have hs : Icc a b ⊆ U := Icc_subset_Icc ha hb
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab (h.cont.mono hs) (fun x hx => ?_) ?_
  · exact (h.deriv x (hs (Ioo_subset_Icc_self hx))).hasDerivAt
      (Filter.mem_of_superset (Icc_mem_nhds hx.1 hx.2) hs)
  · exact ContinuousOn.intervalIntegrable (by rw [uIcc_of_le hab]; exact h.slope.mono hs)

theorem integral_unit (h : Regular f f') : (∫ x in U, f' x) = f 1 - f 0 :=
  h.integral le_rfl le_rfl zero_le_one

theorem diff_le (h : Regular f f') {L : ℝ} (hL : ∀ x ∈ U, |f' x| ≤ L)
    (ha : a ∈ U) (hb : b ∈ U) : |f b - f a| ≤ L * |b-a| := by
  simp only [← Real.norm_eq_abs] at hL ⊢
  exact (convex_Icc _ _).norm_image_sub_le_of_norm_hasDerivWithin_le h.deriv hL ha hb

end Regular

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Slope
end
