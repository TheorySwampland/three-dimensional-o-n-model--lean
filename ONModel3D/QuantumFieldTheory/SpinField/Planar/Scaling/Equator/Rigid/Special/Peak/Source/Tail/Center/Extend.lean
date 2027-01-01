module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Tail.Center.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Change
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Transfer one charged reading from its local wall. The observation
scale and the two endpoints of an increment are chosen independently. -/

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

variable {K N U : ℕ} {A D : ℝ}

structure Chain (F : Frame) (f : Point 2 → ℝ) (X Y : Observable) (z : Site)
    (B M J L P p A D R C : ℝ) (K N U : ℕ) : Prop where
  center : Center F f X B M J L
  distant : Distant F R Y P
  state : IsFreeBoundaryState betaChi F.ν
  gain : Remote F.ν p A K N
  price : Shield.Packing D U
  exponent : p ∈ Ioc 1 (9/8)
  cost : 0 < A
  distance : R = ‖F.position z‖
  setting : Scale F R C K N
  room : U ≤ pin F

def signal (F : Frame) (f : Point 2 → ℝ) (X Y : Observable) (z : Site) (k : ℝ) :=
  Expansion.raw F (F.removed k 0 f) (X * shift z Y)

theorem signal_eq (F : Frame) (f : Point 2 → ℝ) (X Y : Observable) (z : Site) (k : ℝ) :
    signal F f X Y z k = Gap.pairing F.ν (X * F.weight (F.removed k 0 f)) (shift z Y) := by
  unfold signal Expansion.raw Gap.pairing
  refine integral_congr_ae (.of_forall fun σ => ?_)
  simp only [Pi.mul_apply]
  ring

namespace Chain

variable (h : Chain F f X Y z B M J L P p A D R C K N U)
include h

theorem extend {Z : Observable} {H : ℝ} (hk : 1 ≤ k) (hr : k ≤ R/C)
    (hx : Paid (box (screen F k-1)) (F.site (F.removed k 0 f)) Z H) :
    |signal F f Z Y z k| ≤ A*20000^p*k^p*R^(-p)*(H*J)*P := by
  have e : Window F k := ⟨h.setting.length,hk,h.setting.smooth⟩
  have hd := e.compact f
  have hf := h.center.source.removed F k 0
  have ht := paid_wall h.state e.smooth.1 hf hd (by have h' := e.positive; omega)
    (Finset.Subset.refl _) hx (h.center.mass_bound h.state e.smooth.1 k)
  have ha := h.cost
  have hp := zero_lt_one.trans h.exponent.1
  have hR : 0 < R := lt_of_lt_of_le (by norm_num) h.setting.radius
  have hk' := zero_lt_one.trans_le hk
  have hP := (prediction_nonneg ..).trans h.distant.price
  let Z' := Z * F.weight (F.removed k 0 f)
  have hz : IsBoundedObservable Z' := hx.bounded.mul
    (Frame.covered_weight e.smooth.1 hf.toCompactSource)
  have hs : DependsOn Z' (box (screen F k) : Set Site) := by
    have hi := Finset.coe_subset.mpr (Cut.box_subset (Nat.sub_le (screen F k) 1))
    exact fun _ _ g => congrArg₂ (· * ·) (hx.support.mono hi g)
      ((hd.weight_support e.smooth.1 hf.integrable).mono hi g)
  have hw := h.gain rfl h.distant (h.setting.separated h.distance)
    (h.setting.start hk) (h.setting.room hk hr) hz hs
  have hy := rpow_le_rpow (by positivity) (h.setting.fraction hk) hp.le
  rw [signal_eq]
  refine hw.trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul (mul_le_mul_of_nonneg_left hy ha.le) ht
      (prediction_nonneg ..) (by positivity)) hP).trans_eq ?_)
  rw [div_rpow (by positivity) hR.le,mul_rpow (by norm_num) hk'.le,rpow_neg hR.le]
  ring

theorem difference (k w : ℝ) :
    signal F f X Y z w - signal F f X Y z k =
      signal F f (X * extra F f k w) Y z k := by
  have hρ := h.setting.smooth.1
  have hf (u : ℝ) := h.center.source.toCompactSource.removed F u 0
  have hy := Gap.Infinity.shift_scalar z (show IsScalarProbe Y from
    ⟨h.distant.reading.bounded,⟨_,h.distant.reading.support⟩,h.distant.invariant⟩)
  have hi (u : ℝ) := ((h.center.bounded.mul hy.bounded).mul
    (Frame.covered_weight hρ (hf u))).integrable F.ν
  have he : F.band k w 0 f = F.removed w 0 f-F.removed k 0 f := by
    unfold Frame.band Frame.blank
    abel
  unfold signal Expansion.raw
  simp only [Pi.mul_apply]
  rw [← integral_sub (hi w) (hi k)]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  have hv : F.weight (F.band k w 0 f) σ * F.weight (F.removed k 0 f) σ =
      F.weight (F.removed w 0 f) σ := by
    rw [he,Frame.weight,Frame.weight,Frame.weight,
      Frame.field_sub hρ (hf w).integrable (hf k).integrable,Pi.sub_apply,← exp_add,sub_add_cancel]
  simp only [extra,Pi.sub_apply,Pi.one_apply]
  rw [← hv]
  ring

end Chain

end Center

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Tail
end
