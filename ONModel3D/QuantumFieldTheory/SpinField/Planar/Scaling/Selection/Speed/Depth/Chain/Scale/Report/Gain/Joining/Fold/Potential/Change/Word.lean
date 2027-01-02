module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Quadratic.Partial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Energy.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Tier.Center
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Reverse.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Response
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Transfer a finite sum of layers to one common likelihood window using the high contrast moment. -/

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

include hp hq

theorem partial_moment (hd : 0 < d) (hF : Decays p (2*k) d C F)
    (hk : 0 < k) (hJ : 0 < J) (hy : Chain.Scale.Report.distance (2*J) a p q ≤ y) (n : ℕ) :
    (table q hq (box n)).mean (fun z =>
      |sharp p q (box n) (partialWord F n) z - partialWord (sharpen p q F) n z|^k) ≤
      ((n+1:ℕ):ℝ)^k * (4*3^J*C^k*((1+(n:ℝ))^a*y)^J) := by
  let f (H : Layers A) (j : ↥(range (n+1))) (z : Word A n) :=
    H j.val (project (Critical.Cut.box_subset (mem_range_succ_iff.mp j.property)) z)
  have hx := (distance_nonneg (2*J) a p q).trans hy
  have hC := lpNorm_nonneg.trans (hF.column hd 0)
  refine (sharp_sum (p := p) hq univ hk (f F) (f (sharpen p q F))
    (C := 4*3^J*C^k*((1+(n:ℝ))^a*y)^J) ?_).trans_eq ?_
  · intro j _
    have he := sharp_change hp hq (Critical.Cut.box_subset (mem_range_succ_iff.mp j.property))
      hJ hy hk (F j.val)
    refine he.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity))
    rw [word_moment hp _ _ (show 0 < 2*k by omega)]
    refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    rw [← pow_mul,Nat.mul_comm k 2]
    exact pow_le_pow_left₀ lpNorm_nonneg (hF.column hd _) _
  rw [card_univ,Fintype.card_coe,card_range]

theorem partial_bound (hd : 0 < d) (hF : Decays p (2*k) d C F)
    (hk : 0 < k) (hm : 0 < m) (hy : Chain.Scale.Report.distance (2*(m*k)) a p q ≤ y) (n : ℕ) :
    normAt q k (sharp p q (box n) (partialWord F n) - partialWord (sharpen p q F) n) ≤
      ((n+1:ℕ):ℝ) * (4*3^(m*k)) * C * ((1+(n:ℝ))^a*y)^m := by
  have hx := (distance_nonneg ..).trans hy
  have hC := lpNorm_nonneg.trans (hF.column hd 0)
  refine (pow_le_pow_iff_left₀ (normAt_nonneg ..) (by positivity) hk.ne').mp ?_
  rw [normAt_power hq hk,mul_pow,mul_pow,mul_pow,← pow_mul]
  have hb : (1:ℝ) ≤ 4*3^(m*k) :=
    one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by norm_num))
  refine (partial_moment hp hq hd hF hk (Nat.mul_pos hm hk) hy n).trans ?_
  rw [← mul_assoc (((n+1:ℕ):ℝ)^k),← mul_assoc (((n+1:ℕ):ℝ)^k)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (le_self_pow₀ hb hk.ne') (by positivity))
    (by positivity)) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Change
end
