module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Kernel.Remote.Pair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The source outside the first core is charged with exponent five quarters. The smaller of this power and the invariant gain bounds the whole reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Kernel.Remote

open Filter MeasureTheory Real Set Critical NonGaussian
open Stress.Fixed Stress.Fixed.Construction
open QFTInfra.Foundation (Point)
open Equator.Quiet.Profile
open Insertion (Frame PositiveSource CompactSource)
open Price (Paid)
open Source.Tail
open Source.Tail.Center (Window screen extra)
open Gap.Infinity (reduced reduced_bounded reduced_support reduced_invariant reduced_price reduced_mean)

variable {F : Frame} {f : Point 2 → ℝ} {X Y : Observable}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {A B C D J K M P R p k w : ℝ}
    {n d : ℕ}
open QFTInfra.LatticeMaximalCorrelation (shift)
open Source.Lattice (siteAt)
variable {c : Point 2} {j : Site} {L : ℝ}
open Separated (Sparse Thin)
open Source.Expansion renaming raw → rawValue
variable {u v δ T U t : ℝ}

def cost (D T U J K : ℝ) := Center.total*U*D*J^(5/4:ℝ)+T^2*K

theorem estimate (h : Observer F R X) (hs : Core F f j A B C D J K R p)
    (hc : Gap.Compact.ProductControl F.ν T) (hu : Price.Rate U)
    (he : ∀ y, ‖y‖ ≤ R → f y = 0) (hδ : 1+δ ≤ 5/4) (hp : 1+δ ≤ p) :
    |rawValue F f X| ≤ cost D T U J K * A^C * R^(-1-δ) *
      prediction X (Count.inner (exp F.t) R) * F.mass f := by
  have hv := hs.sparse
  have hD := zero_lt_one.trans_le hv.cost
  have hA := zero_lt_one.trans_le hv.amp
  have hJ : 0 < J := lt_of_lt_of_le (by norm_num) hs.ratio
  have hR := zero_lt_one.trans_le h.room.scale
  have hK := zero_lt_one.trans_le hs.cost
  have hU := hu.pos
  have hT := Center.total_pos
  have hm := zero_lt_one.trans_le (Frame.mass_one hv.free hv.smooth.1 hv.source.toCompactSource
    hv.source.nonneg)
  let P := prediction X (Count.inner (exp F.t) R)
  have hP : 0 ≤ P := prediction_nonneg ..
  have ht := Separated.tail hv.free hv.smooth.1 hv.source le_rfl h.scalar.bounded
    (hv.amp.trans hs.size) (show 0 ≤ U*P*(D*A) by positivity)
    (fun u hu' v hv' => h.charge hv he hu (hs.size.trans hu') hv')
  have hl : A*(R/J)^(-5/4:ℝ) ≤ A^C*(R^(-1-δ)*J^(5/4:ℝ)) := by
    rw [div_rpow hR.le hJ.le,div_eq_mul_inv,← rpow_neg hJ.le,show -(-5/4:ℝ) = 5/4 by ring]
    exact mul_le_mul ((rpow_one A).symm.le.trans (rpow_le_rpow_of_exponent_le hv.amp hs.order))
      (mul_le_mul_of_nonneg_right (rpow_le_rpow_of_exponent_le h.room.scale
      (by linarith only [hδ])) (by positivity)) (by positivity) (by positivity)
  have hx := mul_le_mul_of_nonneg_left hl
    (show 0 ≤ Center.total*U*P*D*F.mass f by positivity)
  have hy := mul_le_mul_of_nonneg_left
    (rpow_le_rpow_of_exponent_le h.room.scale (show -p ≤ -1-δ by linarith only [hp]))
    (show 0 ≤ T^2*P*K*A^C*F.mass f by positivity)
  refine (le_trans ?_ (add_le_add ht (core h hs hc))).trans (le_trans ?_ ((add_le_add hx hy).trans_eq ?_))
  · exact sub_le_iff_le_add.mp (abs_sub_abs_le_abs_sub ..)
  · unfold P
    exact le_of_eq (by ring)
  unfold cost P
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Kernel.Remote
end
