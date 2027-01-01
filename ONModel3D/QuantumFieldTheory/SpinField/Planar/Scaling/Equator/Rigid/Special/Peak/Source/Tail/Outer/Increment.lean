module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Tail.Outer.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Tail.Center.Sum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Tail.Center.Extend
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Sum the rejected tail of the positive field from the central
cutoff to a cutoff containing its entire support. -/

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

namespace Outer

variable {s t : ℝ}

open Center (signal extra)

variable {A D : ℝ} {N : ℕ}

theorem increment (h : Window F R z f X Y B M J L P) (d : Placement F R z)
    (ha : Price.Rate A) (hc : Shield.Packing D N) (hn : N ≤ Center.pin F)
    (hν : IsFreeBoundaryState betaChi F.ν) (hs : 1 ≤ s) (hw : w ∈ Icc s (2*s)) :
    |signal F (field F R z f) X Y z w - signal F (field F R z f) X Y z s| ≤
      D*M*(A*P*(L*s^(-5/4:ℝ)))*J := by
  let g := field F R z f
  have hx := (h.paid s hs).bounded
  have hy := Gap.Infinity.shift_scalar z (show IsScalarProbe Y from
    ⟨h.distant.reading.bounded,⟨_,h.distant.reading.support⟩,h.distant.invariant⟩)
  have hf := h.positive
  have he := Frame.read_change (f := g) d.smooth.1 (hf.toCompactSource.removed F w 0)
    (hf.toCompactSource.removed F s 0) (hx.mul hy.bounded)
  have hh : F.removed w 0 g - F.removed s 0 g = F.band s w 0 g := by
    unfold Frame.band Frame.blank
    abel
  have hm := zero_lt_one.trans_le (Frame.mass_one hν d.smooth.1 hf.toCompactSource hf.nonneg)
  change F.read g (F.removed w 0 g) _ - F.read g (F.removed s 0 g) _ =
    F.read g (F.removed s 0 g) ((X * shift z Y) * (F.weight (F.removed w 0 g - F.removed s 0 g) - 1)) at he
  rw [hh,mul_assoc X] at he
  unfold Frame.read at he
  rw [← sub_div] at he
  have hi := (div_left_inj₀ hm.ne').mp he
  exact (congrArg abs hi).trans_le (pair_bound h d ha hc hn hν hs hw)

theorem finish (h : CompactSource f) (F : Frame) (hk : 1 ≤ k) :
    ∃ T ≥ (1:ℝ), F.removed (T*k) 0 f = f := by
  obtain ⟨A,ha⟩ := h.compact.isCompact.isBounded.exists_norm_le
  let T := max 1 A
  have ht : 1 ≤ T := le_max_left ..
  have hp := zero_lt_one.trans_le ht
  have h₁ := zero_lt_one.trans_le hk
  refine ⟨T,ht,?_⟩
  funext x
  rw [Frame.removed,Frame.position_zero,sub_zero]
  by_cases hx : f x = 0
  · rw [hx,zero_mul]
  have hu := (ha x (subset_closure hx)).trans (le_max_right 1 A)
  rw [Insertion.cut_one (mul_pos hp h₁) (hu.trans (le_mul_of_one_le_right hp.le hk)),mul_one]

theorem tail_sum {K : ℝ} {G : ℝ → ℝ} (hk : 1 ≤ k) (hT : 1 ≤ t) (hK : 0 ≤ K)
    (he : ∀ s ≥ (1:ℝ), ∀ w ∈ Icc s (2*s), |G w - G s| ≤ K*s^(-5/4:ℝ)) :
    |G (t*k)-G k| ≤ Center.total * (K*k^(-5/4:ℝ)) := by
  have hp := zero_lt_one.trans_le hk
  refine Center.accumulate (f := fun s => G (s*k)-G k) hT (by positivity) ?_ ?_
  · rw [one_mul,sub_self,abs_zero]
    positivity
  intro u hu v hv _
  rw [sub_sub_sub_cancel_right]
  have hu' := zero_lt_one.trans_le hu.1
  have hh := he (u*k) (one_le_mul_of_one_le_of_one_le hu.1 hk) (v*k)
    ⟨mul_le_mul_of_nonneg_right hv.1 hp.le,by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hv.2 hp.le⟩
  rw [mul_rpow hu'.le hp.le,mul_left_comm] at hh
  exact hh.trans ((le_of_eq (by ring)).trans
    (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hu.1
      (by norm_num : (-5/4:ℝ) ≤ -1/8)) (by positivity : 0 ≤ K*k^(-5/4:ℝ))))

end Outer

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Tail
end
