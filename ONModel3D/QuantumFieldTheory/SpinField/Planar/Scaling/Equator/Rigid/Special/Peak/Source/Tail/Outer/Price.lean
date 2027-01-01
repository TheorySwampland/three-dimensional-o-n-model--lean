module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Tail.Outer.Guard
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Pair.Covariance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Charge the spectator and the distant insertion first. The resulting
representative is supported completely outside the small central box. -/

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

variable {A D : ℝ} {N : ℕ}
    (h : Window F R z f X Y B M J L P) (d : Placement F R z)

include h d

theorem spectator (ha : Price.Rate A) (hs : 1 ≤ s) (hw : w ∈ Icc s (2*s)) :
    ∃ I : Finset Site, Disjoint I (box (512*Center.pin F)) ∧
      Paid I (F.site (F.removed s 0 (field F R z f)))
        (shift z Y * Center.extra F (field F R z f) s w) (A*P*(L*s^(-5/4:ℝ))) := by
  let q : Price.Hole := ⟨z,index F R,Y,d.large,h.distant.reading.bounded,h.support⟩
  have hi := d.covers (q := q) rfl rfl hs hw f
  have e : Center.Window F s := ⟨d.length,hs,d.smooth⟩
  have hf := h.positive
  have hk := hf.band F 0 (zero_lt_one.trans_le hs) hw.1
  have hb : IsBoundedObservable (Center.extra F (field F R z f) s w) :=
    (Frame.covered_weight d.smooth.1 hk.toCompactSource).sub (.of_continuous continuous_const)
  have ht : DependsOn (Center.extra F (field F R z f) s w) (↑(region F q s \ q.guard) : Set Site) :=
    fun _ _ g => congrArg (fun x => x-1) (hi.weight_support d.smooth.1 hk.integrable g)
  have hu : ∀ x ∈ q.guard, F.site (F.removed s 0 (field F R z f)) x = 0 := by
    rw [blank_commute]
    exact (d.fits (q := q) rfl).blank_zero d.smooth.1 (zero_lt_one.trans_le d.positive)
  refine ⟨region F q s,Finset.disjoint_union_left.mpr ⟨d.far rfl rfl,e.outside⟩,?_⟩
  have hh := ha.paid (I := region F q s) (M := L*s^(-5/4:ℝ)) q Finset.subset_union_left
    (Frame.site_nonneg d.smooth.1 (hf.removed F s 0).nonneg) hu hb ht
    (fun S hS => h.band s hs w hw _ (hi.mono (Finset.sdiff_subset_sdiff hS q.core_subset)))
  have hl := h.unit
  have hp := zero_lt_one.trans_le hs
  exact hh.mono (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h.price ha.pos.le)
    (mul_nonneg (zero_le_one.trans hl) (by positivity)))

theorem pair_bound (ha : Price.Rate A) (hc : Shield.Packing D N) (hn : N ≤ Center.pin F)
    (hν : IsFreeBoundaryState betaChi F.ν) (hs : 1 ≤ s) (hw : w ∈ Icc s (2*s)) :
    |Expansion.raw F (F.removed s 0 (field F R z f))
      (X * (shift z Y * Center.extra F (field F R z f) s w))| ≤
      D*M*(A*P*(L*s^(-5/4:ℝ)))*J := by
  have e : Center.Window F s := ⟨d.length,hs,d.smooth⟩
  obtain ⟨I,hI,hi⟩ := spectator h d ha hs hw
  have hf := h.positive.removed F s 0
  have hp := hc.mul hn (Frame.site_nonneg d.smooth.1 hf.nonneg) e.center hI (h.paid s hs) hi
  have hm := Frame.paid_mean hν d.smooth.1 hf.toCompactSource hf.nonneg hp
  have hj := (h.center hν d.length d.smooth).mass_bound hν d.smooth.1 s
  have h₁ := zero_lt_one.trans_le
    (Frame.mass_one hν d.smooth.1 hf.toCompactSource hf.nonneg)
  change |Expansion.raw _ _ _ / F.mass _| ≤ _ at hm
  rw [abs_div,abs_of_pos h₁,div_le_iff₀ h₁] at hm
  exact hm.trans (mul_le_mul_of_nonneg_left hj hp.nonneg)

end Outer

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Tail
end
