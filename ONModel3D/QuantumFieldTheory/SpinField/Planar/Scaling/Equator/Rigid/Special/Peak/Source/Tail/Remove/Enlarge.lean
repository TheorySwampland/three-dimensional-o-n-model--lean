module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Tail.Band.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Tail.Outer.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Tail.Reading.Single
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Expansion.Mask
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Insertion.Bare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Insertion.Mean
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Dyadic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Enlarge the distant hole one annulus at a time. The law is fixed, so the pair bound applies before summing the differences. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Tail

open Filter MeasureTheory Real Set Critical NonGaussian
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame Rate Pricing PositiveSource CompactSource Edge cut cut_one cut_zero cut_mem)
open Equator.Quiet.Profile.Price (Paid Hole)
open QFTInfra.Foundation (Point radius)
open Stress.Fixed (Observable)
open Expansion (Series Schedule Segment Line affine raw adjusted weighted response)
open scoped Topology
open Stress.Fixed
open QFTInfra.LatticeMaximalCorrelation (shift)
open Equator.Quiet.Profile.Insertion (dyadic dyadicCost dyadicCost_ge)
open Outer (hole index)
open Band (Thin Guard Allow)
open scoped Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {F : Frame} {B C D E K L M N R T H A q b d p a l r x u v w ε σ κ t : ℝ}
    {f g ω : Point 2 → ℝ} {z : Site} {P : Pricing F.ν B}
    {S : Schedule F.ν B}


namespace Remove

variable {X Y : Observable} {J W G R₀ : ℝ}

def cost (A C N ε : ℝ) := (N+1)*A*C/(1/1000:ℝ)^ε*dyadicCost ε

structure Range (F : Frame) (f : Point 2 → ℝ) (z : Site) (Y : Observable)
    (B M R A C N ε : ℝ) : Prop where
  source : PositiveSource f B
  thin : Thin M f
  nonneg : 0 ≤ M
  high : M*2^(17/4:ℝ) ≤ B
  zero : ∀ y, dist y (F.position z) ≤ 1/100 → f y = 0
  guard : ∀ k ∈ Icc (1/1000:ℝ) (hole R), Guard F k Y (R^(2*ε))
  law : F.Pairing f z (hole R) (hole R) N
  rate : Price.Rate A
  allow : Allow F.ν B C
  large : 1 ≤ C
  separation : 0 ≤ N
  time : 0 ≤ F.t
  smooth : F.ρ ∈ Ioc (0:ℝ) 1
  mesh : 1 ≤ F.ρ * exp F.t
  step : F.ρ + exp (-F.t) ≤ 1/2000
  distance : ‖F.position z‖ = R
  far : 10^8 ≤ R
  positive : 0 < ε

variable (h : Range F f z Y B M R A C N ε)

namespace Range

include h

theorem big : 1 ≤ R := by linarith only [h.far]

theorem cover : 1 ≤ hole R := by unfold hole; linarith only [h.far]

theorem first : F.mask (1/1000) z f (shift z Y) = shift z Y := by
  have he : F.removed (1/1000) z f = 0 := by
    funext x
    rcases le_total (dist x (F.position z)) (1/100) with hx|hx
    · simp [Frame.removed,h.zero _ hx]
    rw [dist_eq_norm] at hx
    simp only [Frame.removed,Pi.zero_apply,mul_zero,cut_zero (by norm_num : (0:ℝ)<1/1000)
      (by linarith only [hx] : 4*(1/1000) ≤ ‖x-F.position z‖)]
  funext σ
  simp only [Frame.mask,he,neg_zero,Frame.weight,Source.Insertion.field_zero,Pi.zero_apply,Pi.mul_apply,exp_zero,mul_one]

theorem bounded (t : ℝ) : IsBoundedObservable (F.mask t z f (shift z Y)) := by
  have hy := (h.guard (1/1000) ⟨le_rfl,le_trans (by norm_num) h.cover⟩).2.1
  have hk := h.source.toCompactSource.removed F t z
  exact (hy.translate z).mul
    (Frame.covered_weight h.smooth.1 ⟨hk.integrable.neg,hk.compact.neg⟩)

theorem difference (hx : Paid (F.region 0 (1/10^9)) (F.site f) X K)
    (hu : 1/1000 ≤ u) (hv : v ∈ Icc u (2*u)) (ht : v ≤ hole R) :
    |F.mean f (X*F.mask u z f (shift z Y)) - F.mean f (X*F.mask v z f (shift z Y))| ≤
      (N+1)*K*(A*R^(2*ε)*C*R^(-(17/4:ℝ))) := by
  have hd : 16*u ≤ R := by unfold hole at ht; linarith only [ht,hv.1,hu]
  have hg := Band.step h.allow h.time h.smooth h.mesh
    (by linarith only [hu,h.step] : F.ρ + exp (-F.t) ≤ u/2)
    h.source h.thin h.nonneg h.high (by linarith only [hu]) hv h.big h.distance hd
    (h.guard u ⟨hu,hv.1.trans ht⟩) h.rate h.large
  rw [← Source.Insertion.mean_sub (X := X*F.mask u z f (shift z Y)) (Y := X*F.mask v z f (shift z Y)) (Frame.covered_weight h.smooth.1 h.source.toCompactSource)
    (hx.bounded.mul (h.bounded u)) (hx.bounded.mul (h.bounded v)),← mul_sub]
  exact h.law.joint (hx.extend (F.region_mono 0 (le_trans (by norm_num) h.cover)))
    (hg.extend (F.region_mono z ht))

theorem enlarge (hx : Paid (F.region 0 (1/10^9)) (F.site f) X K) :
    |F.mean f (X*shift z Y) - F.mean f (X*F.mask (hole R) z f (shift z Y))| ≤
      cost A C N ε * K * R^(-(17/4:ℝ)+3*ε) := by
  have hr := zero_lt_one.trans_le h.big
  have hs := h.separation
  have hc := h.large
  have hk := hx.nonneg
  have ha := h.rate.pos
  let T := (N+1)*K*(A*R^(2*ε)*C*R^(-(17/4:ℝ)))
  have ht : 0 ≤ T := by unfold T; positivity
  have hp : 0 < (1/1000:ℝ)^ε := by positivity
  let G := fun t => F.mean f (X*F.mask t z f (shift z Y))
  have hd := dyadic (by norm_num : (0:ℝ)<1/1000) (le_trans (by norm_num) h.cover)
    h.positive (div_nonneg ht hp.le) G (by
      intro u v hu huv hv hw
      exact (h.difference hx hu ⟨huv,hw⟩ hv).trans
        (le_trans (div_mul_cancel₀ T hp.ne').symm.le
          (mul_le_mul_of_nonneg_left
            (rpow_le_rpow (by norm_num) (hu.trans huv) h.positive.le) (div_nonneg ht hp.le))))
  unfold G at hd
  rw [h.first] at hd
  have hh : 0 ≤ dyadicCost ε := zero_le_one.trans (dyadicCost_ge h.positive)
  refine hd.trans ((mul_le_mul_of_nonneg_left
    (rpow_le_rpow (zero_le_one.trans h.cover)
      (by unfold hole; linarith only [hr] : hole R ≤ R) h.positive.le)
    (mul_nonneg (div_nonneg ht hp.le) hh)).trans_eq ?_)
  unfold T cost
  rw [rpow_add hr,show 3*ε = 2*ε + ε by ring,rpow_add hr]
  ring

end Range

end Remove

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Tail
end
