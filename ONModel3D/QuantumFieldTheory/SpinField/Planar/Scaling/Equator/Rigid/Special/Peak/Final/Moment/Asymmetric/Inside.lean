module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Asymmetric.Outside
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Transmit the interior increments, starting the sum with a difference
from the first cutoff. This permits a separate treatment of the concentrated
source at the first cutoff. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Asymmetric

open Real Set Stress.Fixed Critical NonGaussian MeasureTheory
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame PositiveSource CompactSource)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Source.Lattice (Window)
open Source.Cloud (leg)
open Source.Insertion (cov)

variable {ν : Construction.Mesh.Grid.Law} {F : Frame} {G : Primitive.Control}
    {A B M a q p D l m e K C δ R u v σ d H : ℝ} {w : Window} {c : Point 2}
    {z : Site} {f g ω : Point 2 → ℝ}

open Source.Tail
open Equator.Quiet.Profile.Price (Paid)
variable {X Y Z : Observable} {t k s J L P : ℝ}
    {n i j : ℕ}

open Source.Tail.Outer (field hole index region blank_commute)
open Source.Tail.Center (extra signal)
variable {W : ℝ}

namespace Meter

variable (h : Meter F R z f X Y B M J L P H)
    (b : Center.Chain F (field F R z f) X Y z B M J L P p A D R C i j n)
include h b

theorem step (hk : k ∈ Icc 1 (R/C)) (ht : t ∈ Icc k (2*k)) :
    |signal F (field F R z f) X Y z t - signal F (field F R z f) X Y z k| ≤
      A*20000^p*D*M*J*H*P*R^(-p)*k^(-1/8:ℝ) := by
  rw [b.difference]
  have e : Center.Window F k := ⟨b.setting.length,hk.1,b.setting.smooth⟩
  have he := b.extend hk.1 hk.2 (h.product e ht b.price b.room)
  have ht := rpow_le_rpow_of_exponent_le hk.1
    (show p+(-5/4) ≤ (-1/8:ℝ) by linarith only [b.exponent.2])
  have hp := zero_lt_one.trans_le hk.1
  have hr := lt_of_lt_of_le (by norm_num : 0 < (10:ℝ)^6) b.setting.radius
  have hP := (prediction_nonneg ..).trans h.price
  have hM := b.center.nonneg
  have hJ := zero_lt_one.trans_le h.large
  have hD := b.price.pos
  have hA := b.cost
  have hH := h.nonneg
  refine he.trans (le_trans ?_ (mul_le_mul_of_nonneg_left ht (by positivity)))
  rw [rpow_add hp]
  exact le_of_eq (by ring)

theorem inside (hr : C ≤ R) :
    |signal F (field F R z f) X Y z (R/C) - signal F (field F R z f) X Y z 1| ≤
      Center.total*(A*20000^p*D*M*J*H*P*R^(-p)) := by
  have hs := zero_lt_one.trans_le b.setting.pos
  have hR := hs.trans_le hr
  have hP := (prediction_nonneg ..).trans h.price
  have hM := b.center.nonneg
  have hJ := zero_lt_one.trans_le h.large
  have hD := b.price.pos
  have hA := b.cost
  have hH := h.nonneg
  refine Center.accumulate
    (f := fun t => signal F (field F R z f) X Y z t - signal F (field F R z f) X Y z 1)
    ((one_le_div hs).mpr hr) (by positivity) ?_ ?_
  · rw [sub_self,abs_zero]
    positivity
  intro k hk t ht _
  rw [sub_sub_sub_cancel_right]
  exact h.step b hk ht

end Meter

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Asymmetric
end
