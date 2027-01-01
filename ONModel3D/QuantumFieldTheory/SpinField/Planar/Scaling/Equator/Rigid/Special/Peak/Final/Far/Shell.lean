module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Far.Core
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Pair the remote guard with a shell outside the growing central ball. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Far

open Critical NonGaussian Real Set Filter MeasureTheory Stress.Fixed
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame PositiveSource CompactSource)
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Source Source.Tail
open Price (Paid)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {F : Frame} {z : Site}
    {f g : Point 2 → ℝ} {X Y : Observable}
    {A B C D H J K L M N P R T U a b d k p q s u v w ε : ℝ}

namespace Core

open Source.Tail.Outer (field index blank_commute)
variable (h : Core F R z f X Y B C H M P)
include h

set_option maxHeartbeats 550000 in
theorem shell (ha : Price.Rate A) (hc : 1 ≤ C) (hs : R^(1/2:ℝ) ≤ s)
    (hw : w ∈ Icc s (2*s)) :
    ∃ I : Finset Site, Disjoint I (box (512*Center.pin F)) ∧
      Paid I (F.site (F.removed s 0 (field F R z f)))
        (shift z Y * Center.extra F (field F R z f) s w) (A*P*(C*s^(-(1:ℝ)))) := by
  have ht := (one_le_rpow h.big (by norm_num : (0:ℝ) ≤ 1/2)).trans hs
  have hp := zero_lt_one.trans_le ht
  have d := h.placement
  let q : Price.Hole := ⟨z,index F R,Y,d.large,h.distant.reading.bounded,h.support⟩
  have hi := d.covers (q := q) rfl rfl ht hw f
  have e : Center.Window F s := ⟨d.length,ht,d.smooth⟩
  have hf := h.positive
  have hk := hf.band F 0 hp hw.1
  have hb : IsBoundedObservable (Center.extra F (field F R z f) s w) :=
    (Frame.covered_weight d.smooth.1 hk.toCompactSource).sub (.of_continuous continuous_const)
  have hy : DependsOn (Center.extra F (field F R z f) s w) (↑(Outer.region F q s \ q.guard) : Set Site) :=
    fun _ _ g => congrArg (fun x => x-1) (hi.weight_support d.smooth.1 hk.integrable g)
  have hu : ∀ x ∈ q.guard, F.site (F.removed s 0 (field F R z f)) x = 0 := by
    rw [blank_commute]
    exact (d.fits (q := q) rfl).blank_zero d.smooth.1 (zero_lt_one.trans_le d.positive)
  have hd (x) (hx : s ≤ dist x (F.position 0)) (_ : dist x (F.position 0) ≤ 8*s) :
      field F R z f x ≤ s^(-(4:ℝ)) := by
    rw [Frame.position_zero,dist_zero_right] at hx
    exact offset h.size (h.envelope hs) (h.thin.blank h.source F _ _) ht (by linarith only [hx,hp])
  refine ⟨Outer.region F q s,Finset.disjoint_union_left.mpr ⟨d.far rfl rfl,e.outside⟩,?_⟩
  have hh := ha.paid (I := Outer.region F q s) (M := C*s^(-(1:ℝ))) q Finset.subset_union_left
    (Frame.site_nonneg d.smooth.1 (hf.removed F s 0).nonneg) hu hb hy (by
      intro I hI
      refine (band h.allow h.time h.smooth h.unit hf hp hw (hf.removed F s 0) ht le_rfl hd
        (hi.mono (Finset.sdiff_subset_sdiff hI q.core_subset))).trans_eq ?_
      rw [max_eq_right ht,mul_assoc,← rpow_natCast,← rpow_add hp]
      norm_num)
  exact hh.mono (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h.price ha.pos.le)
    (mul_nonneg (zero_le_one.trans hc) (by positivity)))

end Core

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Far
end
