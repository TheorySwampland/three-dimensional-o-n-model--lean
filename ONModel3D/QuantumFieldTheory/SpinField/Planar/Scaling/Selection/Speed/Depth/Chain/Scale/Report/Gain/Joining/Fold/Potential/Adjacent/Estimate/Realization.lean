module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Adjacent.Estimate.Covariance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Adjacent.Evaluation.Actual
import Mathlib.Tactic.Ring

/-! Restrict a finite real covariance to the common panel and commute it with the varying insertion direction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Adjacent.Estimate

open Finset Filter Reference
open Selection.Speed.Depth.Radial.Magnetic.Actual
open Actual.Reverse (Test normAt normAt_nonneg normAt_mono normAt_power normAt_bound lift Cost)
open Evaluation (moment covariance)
open Meet.Taylor (table)
open Meet.Reading (Hilbert positive)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p q : Letters A} {hq : ∀ L x, 0 < entries q L x}
    {k j n r s u v a b : ℕ} {U V F G : Reverse.Row A s}
    {f g h : Test A n} {hn : n ≤ s} {δ D E : ℝ}

open Actual.Update (average)
open Center (observe)
open Chain.Scale.Report.Gain.Carrier.Feedback (summed)
open Actual.Update (Layers)

omit [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem covariance_scale (U : Reverse.Row A s) (hn : n ≤ s) (f g : Test A n) (a : ℝ) :
    covariance U hn f (a • g) = a*covariance U hn f g := by
  rw [covariance,covariance,smul_mul_assoc]
  simp only [moment,map_smul,smul_eq_mul]
  ring

omit [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem sum {I : Type} [Fintype I] (U : Reverse.Row A s) (hn : n ≤ s)
    (f : Test A n) (a : I → ℝ) (g : I → Test A n) :
    covariance U hn f (∑ i, a i • g i) = ∑ i, a i*covariance U hn f (g i) := by
  simp_rw [← covariance_scale]
  simp only [covariance,moment,sum_mul,map_sum,sum_sub_distrib]

omit [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem restrict {t : ℕ} (U : Reverse.Row A s) (hs : t ≤ s) (hn : n ≤ t)
    (f g : Test A n) :
    covariance (U.comp (lift hs)) hn f g = covariance U (hn.trans hs) f g := rfl

theorem restrict_average (hq : ∀ L x, 0 < entries q L x) (U : Reverse.Row A s)
    (hr : r ≤ s) : (average hq s + U).comp (lift hr) = average hq r + U.comp (lift hr) := by
  apply LinearMap.ext
  intro f
  rw [LinearMap.comp_apply,LinearMap.add_apply,Update.Clip.average_lift,LinearMap.add_apply,
    LinearMap.comp_apply]

theorem realize (hp : ∀ L x, 0 < entries p L x) (hq : ∀ L x, 0 < entries q L x)
    (h : p = q) (U : Reverse.Row A s) (X : Hilbert p) (Y : Layers A)
    (ha : summed p Y = D • X)
    (hr : r ≤ s) (hn : n ≤ r) (hu : u ≤ n) (f : Test A n) :
    covariance (average hq r + U.comp (lift hr)) hn f
      (lift hu (observe hq u (summed q Y))) =
    D*covariance (average hp s+U) (hn.trans hr) f (lift hu (observe hp u X)) := by
  subst q
  rw [ha,map_smul,map_smul,covariance_scale,← restrict_average,restrict]

theorem combine {I : Type} [Fintype I]
    (hp : ∀ L x, 0 < entries p L x) (hq : ∀ L x, 0 < entries q L x)
    (h : p = q) (U : Reverse.Row A s) (X : I → Hilbert p) (Y : I → Layers A)
    (ha : ∀ i, summed p (Y i) = D • X i)
    (hr : r ≤ s) (hn : n ≤ r) (hu : u ≤ n) (f : Test A n) (a : I → ℝ) :
    covariance (average hq r + U.comp (lift hr)) hn f
      (lift hu (observe hq u (∑ i, a i • summed q (Y i)))) =
    D*∑ i, a i*covariance (average hp s+U) (hn.trans hr) f (lift hu (observe hp u (X i))) := by
  simp only [map_sum,map_smul,sum,mul_sum]
  exact sum_congr rfl fun i _ => by rw [realize hp hq h U (X i) _ (ha i),mul_left_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Adjacent.Estimate
end
