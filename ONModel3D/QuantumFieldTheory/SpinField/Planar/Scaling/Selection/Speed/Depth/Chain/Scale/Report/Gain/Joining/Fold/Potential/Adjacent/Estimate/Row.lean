module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Adjacent.Evaluation.Weighted
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Power.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Clip.Bias
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Moment bounds for two sampled rows on one test radius and one actual law. -/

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

structure Rows (q : Letters A) (k : ℕ) (δ : ℝ) (U V : Reverse.Row A s)
    (hn : n ≤ s) : Prop where
  left : moment U hn 1 = 1
  right : moment V hn 1 = 1
  size : ∀ f : Test A n, |moment U hn f| ≤ 2 * normAt q k f
  diff : ∀ f : Test A n, |moment U hn f - moment V hn f| ≤ δ * normAt q k f

theorem unit (hq : ∀ L x, 0 < entries q L x) (hf : Cost q j a E F) (hn : n ≤ s) :
    moment (Update.average hq s+F) hn 1 = 1 := by
  change (Update.average hq s + F) 1 = _
  rw [LinearMap.add_apply,hf.zero,add_zero,Update.average_apply]
  exact (table q hq (box s)).mean_const (1:ℝ)

theorem rows (hq : ∀ L x, 0 < entries q L x) (hn : n ≤ s)
    (hf : Cost q j a E F) (hg : Cost q k b D (F-G)) (hk : 1 ≤ k)
    (hj : j ≤ k) (he : E*(1+n)^a ≤ 1) (hd : D*(1+n)^b ≤ δ) :
    Rows q k δ (Update.average hq s+F) (Update.average hq s+G) hn := by
  refine ⟨unit hq hf hn,?_,fun f => ?_,fun f => ?_⟩
  · have hu := hg.zero
    rw [LinearMap.sub_apply,hf.zero,zero_sub,neg_eq_zero] at hu
    change (Update.average hq s+G) 1 = _
    rw [LinearMap.add_apply,hu,add_zero,Update.average_apply]
    exact (table q hq (box s)).mean_const (1:ℝ)
  · have ha := Update.Power.average_priced hq s hk n hn f
    rw [pow_zero,mul_one,one_mul] at ha
    rw [moment,LinearMap.add_apply,two_mul]
    exact (abs_add_le ..).trans (add_le_add ha ((hf.bound _ hn f).trans
      ((mul_le_of_le_one_left (normAt_nonneg ..) he).trans (normAt_mono q hj f))))
  rw [moment,moment,LinearMap.add_apply,LinearMap.add_apply,add_sub_add_left_eq_sub]
  exact (hg.bound _ hn f).trans (mul_le_mul_of_nonneg_right hd (normAt_nonneg ..))

theorem product (hq : ∀ L x, 0 < entries q L x) (hk : 1 ≤ k)
    (hf : ∀ y, |f y| ≤ 1) (g : Test A n) :
    normAt q k (g*f) ≤ normAt q k g := by
  refine (pow_le_pow_iff_left₀ (normAt_nonneg ..) (normAt_nonneg ..) (by omega : k ≠ 0)).mp ?_
  rw [normAt_power hq hk,normAt_power hq hk]
  refine (table q hq (box n)).mean_mono fun y => ?_
  rw [Pi.mul_apply,abs_mul]
  exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_right (abs_nonneg _) (hf y)) _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Adjacent.Estimate
end
