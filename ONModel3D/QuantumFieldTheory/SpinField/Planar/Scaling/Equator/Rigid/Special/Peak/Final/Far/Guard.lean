module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Far.Core
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Estimate the price of one change in the distant mask on the same scale as its prediction. -/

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

structure Guarded (F : Frame) (R : ℝ) (z : Site) (f : Point 2 → ℝ) (X Y : Observable)
    (B C H M A N ε : ℝ) : Prop extends Core F R z f X Y B C H M (R^(-3+2*ε)) where
  zero : ∀ y, dist y (F.position z) ≤ 1/100 → f y = 0
  guard : ∀ k ∈ Icc (1/1000:ℝ) (Outer.hole R), Band.Guard F k Y (R^(2*ε))
  pair : F.Pairing f z (Outer.hole R) (Outer.hole R) N
  rate : Price.Rate A
  large : 1 ≤ C
  separation : 0 ≤ N
  mesh : 1 ≤ F.ρ * exp F.t
  step : F.ρ + exp (-F.t) ≤ 1/2000
  positive : 0 < ε

open Source.Tail.Outer (hole)
open Equator.Quiet.Profile.Insertion (dyadic dyadicCost dyadicCost_ge)
open scoped Classical

namespace Guarded
variable (h : Guarded F R z f X Y B C H M A N ε)
include h

theorem sparse (hu : 1/1000 ≤ u) (hv : v ∈ Icc u (2*u)) (ht : v ≤ hole R) :
    Paid (F.region z v) (F.site f)
      (F.mask u z f (shift z Y) - F.mask v z f (shift z Y))
      (A*R^(2*ε)*C * R^(-(4:ℝ))) := by
  have hp : 0 < u := by linarith only [hu]
  have hd : 16*u ≤ R := by unfold hole at ht; linarith only [ht,hv.1,hu]
  have hl := h.toCore.big
  have hr := zero_lt_one.trans_le hl
  have hw := h.guard u ⟨hu,hv.1.trans ht⟩
  let q : Price.Hole := ⟨z,Count.inner (exp F.t) u,Y,hw.1,hw.2.1,hw.2.2.1⟩
  have hq := Band.fits (by linarith only [hu,h.step] : F.ρ + exp (-F.t) ≤ u/2) hp q rfl
  have hn := hq.mono hv.1
  have he := hq.band_covers hp hv.1 f
  have hg := (h.source.band F z hp hv.1).toCompactSource
  have hρ := h.placement.smooth.1
  have hb := (Frame.covered_weight hρ hg).sub
    (show IsBoundedObservable (1 : Observable) from .of_continuous continuous_const)
  have hf (x) (_ : u ≤ dist x (F.position z)) (hx : dist x (F.position z) ≤ 8*u) :
      f x ≤ R^(-(4:ℝ)) := by
    have hi := norm_le_norm_sub_add (F.position z) x
    rw [← dist_eq_norm,dist_comm,← h.placement.norm] at hi
    exact offset h.size (h.small.trans (rpow_le_rpow_of_exponent_le hl (by norm_num)))
      h.thin hl (by linarith only [hi,hx,hd])
  rw [Frame.mask_difference hρ h.source]
  refine Frame.mask_restore hρ h.source (Frame.covers_removed hρ h.mesh
    (by linarith only [hu,h.step,hv.1,exp_pos (-F.t)] : F.ρ ≤ v) _ _) ?_
  have hh := h.rate.paid q (hn.inside hρ) (Frame.site_nonneg hρ (h.source.blank F v z).nonneg)
    (hn.blank_zero hρ (hp.trans_le hv.1)) hb
    (fun _ _ g => congrArg (· - 1) (he.weight_support hρ hg.integrable g))
    (fun I hI => band h.allow h.toCore.time h.toCore.smooth h.unit h.source hp hv
      (h.source.blank F v z) hl (by linarith only [hd,hp]) hf
      (he.mono (Finset.sdiff_subset_sdiff hI q.core_subset)))
  have hk : q.charge*(max 1 u)^3 ≤ R^(2*ε) := hw.2.2.2
  have ha := h.rate.pos
  have hc := h.large
  exact hh.mono ((le_of_eq (by ring :
    A*q.charge*(C*(max 1 u)^3*R^(-(4:ℝ))) =
      A*(q.charge*(max 1 u)^3)*C*R^(-(4:ℝ)))).trans (by gcongr))

end Guarded

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Far
end
