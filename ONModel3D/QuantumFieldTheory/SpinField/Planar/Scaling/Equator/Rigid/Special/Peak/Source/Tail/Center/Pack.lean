module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Tail.Center.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Shield.Packing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! An extension of the field over one band is a remote spectator
for the charged insertion at the center. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Tail

open Filter MeasureTheory Real Set Critical NonGaussian
open Stress.Fixed Stress.Fixed.Construction
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Equator.Quiet.Profile
open Insertion (Frame PositiveSource CompactSource)
open Price (Paid)

variable {F : Frame} {f : Point 2 → ℝ} {z : Site} {X Y : Observable}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {B M J L P k w R p C : ℝ}

namespace Center

namespace Window

variable (e : Window F k)
include e

theorem tolerance : F.ρ + exp (-F.t) ≤ k/2 := by
  have h : exp (-F.t) ≤ 1/10^6 := by
    rw [exp_neg,inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) e.length
  linarith only [h,e.smooth.2,e.scale]

theorem compact (f : Point 2 → ℝ) :
    F.CoversField (F.removed k 0 f) (box (screen F k-1)) := by
  intro x hx
  have hk := zero_lt_one.trans_le e.scale
  have h : ‖x‖ ≤ 4*k := by
    by_contra! he
    apply hx
    rw [Frame.removed,Frame.position_zero,sub_zero,Insertion.cut_zero hk he.le,mul_zero]
  apply Frame.covers_box
  rw [Nat.cast_sub (by have h' := e.positive; omega),Nat.cast_one]
  linarith only [mul_le_mul_of_nonneg_right h (exp_pos F.t).le,e.screen_range.1,
    mul_le_mul_of_nonneg_right e.tolerance (exp_pos F.t).le,e.large]

end Window

def extra (F : Frame) (f : Point 2 → ℝ) (k w : ℝ) :=
  F.weight (F.band k w 0 f) - (1:Observable)

theorem charge (h : Center F f X B M J L) (e : Window F k) (hw : w ∈ Icc k (2*k)) :
    Paid (F.bandSites k 0) (F.site (F.removed k 0 f)) (extra F f k w) (L*k^(-5/4:ℝ)) := by
  have hp := zero_lt_one.trans_le e.scale
  have hf := (h.source.band F 0 hp hw.1).toCompactSource
  have hd := Frame.band_sites hp hw (by linarith only [e.large]) e.tolerance 0 f
  have hρ := e.smooth.1
  apply Paid.direct ((Frame.covered_weight hρ hf).sub (.of_continuous continuous_const))
  · intro σ τ he
    exact congrArg (fun x => x-1) (hd.weight_support hρ hf.integrable he)
  exact h.band k e.scale w hw

theorem product {N : ℕ} (h : Center F f X B M J L) (e : Window F k) (hw : w ∈ Icc k (2*k))
    (hc : Shield.Packing C N) (hn : N ≤ pin F) :
    Paid (box (screen F k-1)) (F.site (F.removed k 0 f))
      (X * extra F f k w) (C*M*(L*k^(-5/4:ℝ))) := by
  have ha := Frame.site_nonneg e.smooth.1 (h.source.removed F k 0).nonneg
  exact (hc.mul hn ha e.center e.outside (h.paid k e.scale) (h.charge e hw)).extend
    (Finset.union_subset (Cut.box_subset e.margin) e.enclosed)

theorem basic (h : Center F f X B M J L) (e : Window F k) :
    Paid (box (screen F k-1)) (F.site (F.removed k 0 f)) X M := by
  apply (h.paid k e.scale).extend
  apply e.center.trans
  exact Cut.box_subset ((by omega : pin F ≤ 8192 * pin F).trans e.margin)

end Center

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Tail
end
