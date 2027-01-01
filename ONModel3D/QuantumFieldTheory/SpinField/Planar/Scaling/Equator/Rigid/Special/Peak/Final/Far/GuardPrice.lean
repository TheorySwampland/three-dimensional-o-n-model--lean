module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Far.Guard
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Telescope the distant mask using the sparse estimate, retaining the price of any central reading. -/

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

open Source.Tail.Outer (hole)
open Equator.Quiet.Profile.Insertion (dyadic dyadicCost dyadicCost_ge)
open scoped Classical

namespace Guarded
variable (h : Guarded F R z f X Y B C H M A N ε)
include h

theorem range : ∃ B' C', Remove.Range F f z Y B' H R A C' N ε := by
  let B' := max B (H * 2^(17/4:ℝ))
  obtain ⟨C',hc,hc'⟩ := Band.allow h.law (show 1 ≤ B' from h.unit.trans (le_max_left ..))
  exact ⟨B',C',⟨h.source.toCompactSource,fun x => ⟨(h.source.range x).1,
    (h.source.range x).2.trans (le_max_left ..)⟩⟩,h.thin,h.size,le_max_right ..,h.zero,
    h.guard,h.pair,h.rate,hc',hc,h.separation,h.toCore.time,h.toCore.smooth,h.mesh,h.step,
    h.placement.norm.symm,h.placement.radius,h.positive⟩

theorem enlarge :
    |F.mean f (X*shift z Y) - F.mean f (X*F.mask (hole R) z f (shift z Y))| ≤
      Remove.cost A C N ε * M * R^(-(4:ℝ)+3*ε) := by
  obtain ⟨_,_,g⟩ := h.range
  have hr := zero_lt_one.trans_le g.big
  have hs := h.separation
  have hc := h.large
  have hx := h.charged.here
  have hk := hx.nonneg
  have ha := h.rate.pos
  let T := (N+1)*M*(A*R^(2*ε)*C*R^(-(4:ℝ)))
  have ht : 0 ≤ T := by unfold T; positivity
  have hp : 0 < (1/1000:ℝ)^ε := by positivity
  let G := fun t => F.mean f (X*F.mask t z f (shift z Y))
  have hd := dyadic (by norm_num : (0:ℝ)<1/1000) (le_trans (by norm_num) g.cover)
    h.positive (div_nonneg ht hp.le) G (by
      intro u v hu huv hv hw
      refine le_trans (b := T) ?_ (le_trans (div_mul_cancel₀ T hp.ne').symm.le
        (mul_le_mul_of_nonneg_left
          (rpow_le_rpow (by norm_num) (hu.trans huv) h.positive.le) (div_nonneg ht hp.le)))
      unfold G
      rw [← Source.Insertion.mean_sub (X := X*F.mask u z f (shift z Y))
        (Y := X*F.mask v z f (shift z Y)) (Frame.covered_weight g.smooth.1 g.source.toCompactSource)
        (hx.bounded.mul (g.bounded u)) (hx.bounded.mul (g.bounded v)),← mul_sub]
      exact h.pair.joint (hx.extend (F.region_mono 0 (le_trans (by norm_num) g.cover)))
        ((h.sparse hu ⟨huv,hw⟩ hv).extend (F.region_mono z hv)))
  unfold G at hd
  rw [g.first] at hd
  have hh : 0 ≤ dyadicCost ε := zero_le_one.trans (dyadicCost_ge h.positive)
  refine hd.trans ((mul_le_mul_of_nonneg_left
    (rpow_le_rpow (zero_le_one.trans g.cover)
      (by unfold hole; linarith only [hr] : hole R ≤ R) h.positive.le)
    (mul_nonneg (div_nonneg ht hp.le) hh)).trans_eq ?_)
  unfold T Remove.cost
  rw [rpow_add hr,show 3*ε = 2*ε + ε by ring,rpow_add hr]
  ring

end Guarded

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Far
end
