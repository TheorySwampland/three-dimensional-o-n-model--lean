module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Adjacent.Estimate.Row
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Bound the actual sampled covariance difference by a single common moment error. -/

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

theorem Rows.change (hR : Rows q k δ U V hn) (hp : 0 ≤ δ)
    (he : normAt q k (g-h) ≤ 3*δ) (hh : normAt q k h ≤ 1) :
    |moment U hn g - moment V hn h| ≤ 7*δ := by
  have ha := (hR.size (g-h)).trans (mul_le_mul_of_nonneg_left he zero_le_two)
  have hb := (hR.diff h).trans (mul_le_of_le_one_right hp hh)
  have hc : moment U hn (g-h) = moment U hn g - moment U hn h := by
    rw [moment,moment,moment,map_sub,map_sub]
  rw [hc] at ha
  exact (abs_sub_le _ (moment U hn h) _).trans ((add_le_add ha hb).trans_eq (by ring))

theorem Rows.covariance (hR : Rows q k δ U V hn) (hq : ∀ L x, 0 < entries q L x)
    (hk : 1 ≤ k) (hp : 0 ≤ δ) (hu : δ ≤ 1) (hf : ∀ y, |f y| ≤ 1)
    (he : normAt q k (g-h) ≤ 3*δ) (hh : normAt q k h ≤ 1) :
    |covariance U hn f g - covariance V hn f h| ≤ 24*δ := by
  have hf' := normAt_bound q k zero_le_one hf
  have ht := (hR.diff f).trans (mul_le_of_le_one_right hp hf')
  have ha := (hR.size f).trans (mul_le_of_le_one_right zero_le_two hf')
  have hb : |moment V hn h| ≤ 3 := by
    have h₁ := (hR.size h).trans (mul_le_of_le_one_right zero_le_two hh)
    have h₂ := (hR.diff h).trans ((mul_le_of_le_one_right hp hh).trans hu)
    rw [abs_sub_comm] at h₂
    have h₃ := abs_sub_le (moment V hn h) (moment U hn h) 0
    rw [sub_zero,sub_zero] at h₃
    linarith only [h₁,h₂,h₃]
  have hd : normAt q k (g*f-h*f) ≤ 3*δ := by
    rw [← sub_mul]
    exact (product hq hk hf _).trans he
  have hx := hR.change hp hd ((product hq hk hf h).trans hh)
  have hy := hR.change hp he hh
  rw [Evaluation.covariance,Evaluation.covariance,hR.left,hR.right,mul_one,mul_one]
  have hz : |moment U hn g * moment U hn f - moment V hn h * moment V hn f| ≤ 17*δ := by
    rw [show moment U hn g * moment U hn f - moment V hn h * moment V hn f =
      (moment U hn g - moment V hn h) * moment U hn f +
        moment V hn h * (moment U hn f - moment V hn f) by ring]
    refine (abs_add_le ..).trans ?_
    rw [abs_mul,abs_mul]
    exact (add_le_add (mul_le_mul hy ha (abs_nonneg _) (by positivity))
      (mul_le_mul hb ht (abs_nonneg _) (by norm_num))).trans_eq (by ring)
  rw [sub_sub_sub_comm]
  rw [sub_eq_add_neg _ (_*_-_*_)]
  refine (abs_add_le ..).trans ?_
  rw [abs_neg]
  exact (add_le_add hx hz).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Adjacent.Estimate
end
