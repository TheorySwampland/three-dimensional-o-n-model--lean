module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Change.Word
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Pay for the constant discarded by the likelihood cutoff, independently of the field projection. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Change

open Finset Filter Reference MeasureTheory
open Selection.Speed.Depth.Radial.Magnetic.Actual
open Meet.Reading (positive project Hilbert record)
open Meet.Taylor (table)
open Recovery.Letter (Word)
open Chain.Scale.Report (distance distance_nonneg moment_le)
open Chain.Scale.Report.Gain.Interior (sharp sharp_change discarded_moment good discarded)
open Chain.Scale.Report.Gain.Carrier (Decays sharpen sharp_sum word_moment)
open Chain.Scale.Report.Gain.Carrier.Tier (sharpen_decays)
open Chain.Scale.Report.Gain.Carrier.Balance (partialWord partial_expand NormLE layers_tail)
open Chain.Scale.Report.Gain.Carrier.Feedback (summed expand_one)
open Actual.Update (Layers)
open Actual.Reverse (Test normAt normAt_nonneg normAt_power)
open Real (exp)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p q : Letters A} {F : Layers A} {k J m n a : ℕ} {D C d y r : ℝ}
    (hp : ∀ L x, 0 < entries p L x) (hq : ∀ L x, 0 < entries q L x)

include hq in
theorem constant_loss (hk : 0 < k) (hm : 0 < m) (hy : Chain.Scale.Report.distance (m*k) a p q ≤ y)
    (hc : |r| ≤ C) (n : ℕ) :
    normAt q k (sharp p q (box n) (fun _ => r) - fun _ => r) ≤
      C * (2*3^(m*k)) * ((1+(n:ℝ))^a*y)^m := by
  let u := (1+(n:ℝ))^a*y
  have hx := (distance_nonneg ..).trans hy
  have hu : 0 ≤ u := by unfold u; positivity
  have hC := (abs_nonneg r).trans hc
  have hw := (moment_le (Nat.mul_pos hm hk) a p q n).trans
    (pow_le_pow_left₀ (mul_nonneg (by positivity) (distance_nonneg ..))
      (mul_le_mul_of_nonneg_left hy (by positivity)) _)
  have hd := discarded_moment (p := p) hq (box n) (m*k)
  have hD : (table q hq (box n)).mean (discarded p q (box n)) ≤
      (2*3^(m*k))^k * u^(m*k) := by
    refine hd.trans ((mul_le_mul_of_nonneg_left hw (by positivity)).trans ?_)
    exact mul_le_mul_of_nonneg_right (le_self_pow₀
      (one_le_mul_of_one_le_of_one_le one_le_two (one_le_pow₀ (by norm_num))) hk.ne')
      (pow_nonneg hu _)
  refine (pow_le_pow_iff_left₀ (normAt_nonneg ..) (by positivity) hk.ne').mp ?_
  rw [normAt_power hq hk,mul_pow,mul_pow,← pow_mul,mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hD (pow_nonneg hC k))
  rw [← UniqueCFT.Report.Law.mean_const_mul]
  refine UniqueCFT.Report.Law.mean_mono _ fun x => ?_
  change |sharp p q (box n) (fun _ => r) x - r|^k ≤ _
  by_cases h : Chain.Scale.Report.Gain.Interior.good p q (box n) x
  · simp [sharp,discarded,h,hk.ne']
  simpa only [sharp,discarded,ite_eq_right h,zero_sub,abs_neg,mul_one] using
    pow_le_pow_left₀ (abs_nonneg _) hc k

include hp hq in
theorem gate_difference (hk : 0 < k) (f : Test A n)
    (h : normAt p k (f - fun _ => r) ≤ D) :
    normAt q k (sharp p q (box n) f - sharp p q (box n) (fun _ => r)) ≤ 2*D := by
  have he : sharp p q (box n) f - sharp p q (box n) (fun _ => r) =
      sharp p q (box n) (f - fun _ => r) := by
    funext x
    by_cases ha : Chain.Scale.Report.Gain.Interior.good p q (box n) x <;> simp [sharp,ha]
  rw [he]
  have hD := (normAt_nonneg ..).trans h
  refine (pow_le_pow_iff_left₀ (normAt_nonneg ..) (by positivity) hk.ne').mp ?_
  rw [normAt_power hq hk,mul_pow]
  refine (Chain.Scale.Report.Gain.Interior.sharp_moment hp hq (box n) hk _).trans ?_
  rw [← normAt_power hp hk]
  exact mul_le_mul (le_self_pow₀ one_le_two hk.ne') (pow_le_pow_left₀ (normAt_nonneg ..) h _)
    (pow_nonneg (normAt_nonneg ..) _) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Change
end
