module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Tail.Remove.Guard
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Tail.Reading.Result
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Place the small insertion at the center and prepare a second application of the same separation estimate at the macroscopic radius. -/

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


open Remove (Watch Small)

structure Stage (F : Frame) {B : ℝ} (S : Schedule F.ν B) (z : Site) (ω : Point 2 → ℝ)
    (a l q x b u v R ε : ℝ) : Prop where
  slice : Cloud.Slice F S.C a q x l
  ready : F.Ready S.P l
  slow : q ≤ S.σ/2
  smooth : F.ρ = l^2
  left : u ∈ Icc l b
  right : v ∈ Icc l b
  tiny : S.T.margin*b ≤ 1/10^9
  distance : ‖F.position z‖ = R
  far : 10^8 ≤ R
  unit : ∀ j ∈ ({0,z} : Finset Site), |F.correction 1 j ω/a| ≤ S.D
  pair : ∃ n : ℕ, Shield.Separation S.N n ∧
    max 1 (n:ℝ) ≤ S.T.margin*b*exp F.t
  watch : Watch F a R ε
  budget : S.full*b^(-(4:ℝ)) ≤ R^(2*ε)
  fine : F.ρ ≤ 1/10^10
  size : S.P.n ≤ ⌈1*exp F.t⌉₊
  bound : 1 ≤ S.M
  positive : 0 < ε
  prices : ∃ C ≥ (1:ℝ), ∃ D p R₀ : ℝ, Band.Allow F.ν B C ∧
    Outer.Estimate F.ν p D R₀ ∧ R₀ ≤ R ∧ R₀ ≤ exp F.t ∧
    Small S.P.A C S.N ε D S.M p R

namespace Stage

variable (h : Stage F S z ω a l q x b u v R ε)

include h

theorem aperture : b ∈ Ioc (0:ℝ) (1/10^9) := by
  have hp := h.ready.positive.trans_le (h.left.1.trans h.left.2)
  exact ⟨hp,by linarith only [hp,S.T.margin_mul hp.le,h.tiny]⟩

theorem pairing (hf : PositiveSource f B) (hd : S.T.margin*b ≤ d)
    (hj : 10^7*d ≤ R) : F.Pairing f z d d S.N := by
  obtain ⟨n,hs,hn⟩ := h.pair
  have ht := hn.trans (mul_le_mul_of_nonneg_right hd (exp_pos F.t).le)
  exact Frame.pairing S.P.free h.ready.smooth hf.toCompactSource hf.nonneg hs
    ((le_max_right ..).trans ht) ((le_max_left ..).trans ht)
    (by rw [h.distance]; norm_num at hj; exact hj)

theorem line (hs : Segment F f g B S.M)
    (hr : ∀ t, |t| ≤ 1 → ∀ j ∈ ({0,z} : Finset Site),
      Cloud.Regular (affine f g t) (F.position j) S.σ S.H b) :
    Line F S a l q x b u v z f g ω := by
  refine ⟨hs,h.slice,h.ready,h.slow,h.smooth,h.left,h.right,by linarith only [h.tiny],
    ?_,h.unit,fun t ht => h.pairing (hs.positive t ht) le_rfl
      (by linarith only [h.tiny,h.far]),hr⟩
  rw [Frame.position_zero,dist_zero_left,h.distance]
  linarith only [h.aperture.2,h.far]

theorem single (hf : PositiveSource f B) (hm : F.mass f ≤ S.M)
    (hr : ∀ j ∈ ({0,z} : Finset Site), Cloud.Regular f (F.position j) S.σ S.H b) :
    Line F S a l q x b u v z f 0 ω := by
  refine h.line ⟨S.P.free,h.ready.smooth,hf.toCompactSource,
    ⟨integrable_zero _ _ _, by simp [HasCompactSupport]⟩,?_,?_⟩ ?_
  · intro t ht
    simpa only [affine,smul_zero,add_zero] using hf
  · intro t ht
    simpa only [affine,smul_zero,add_zero] using hm
  · intro t ht
    simpa only [affine,smul_zero,add_zero] using hr

theorem removed (hl : Line F S a l q x b u v z f 0 ω)
    (ht : Band.Thin M f) (hM : 0 ≤ M) (hB : M*2^(17/4:ℝ) ≤ B)
    (hz : ∀ y, dist y (F.position z) ≤ 1/100 → f y = 0) :
    |F.pair u v z f ω / a^2| * S.M^2 ≤ R^(-4-12*ε) := by
  obtain ⟨C,hC,D,p,R₀,ha,ho,hr,he,hj⟩ := h.prices
  have hf := hl.segment.positive 0 (by norm_num)
  have hm := hl.segment.mass 0 (by norm_num)
  simp only [affine,zero_smul,add_zero] at hf hm
  have hd : 1 ≤ hole R := by unfold hole; linarith only [h.far]
  have hi : exp (-F.t) ≤ F.ρ := by
    rw [exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
    exact h.ready.large
  refine Remove.pair hl h.tiny (M := M) ⟨⟨hf,ht,hM,hB,hz,h.watch.guard,
    h.pairing hf (by linarith only [hd,h.tiny]) ?_,S.P.wall,ha,hC,S.separate,h.ready.time,
    ⟨h.ready.smooth,by linarith only [h.fine]⟩,h.ready.large,
    by linarith only [hi,h.fine],h.distance,h.far,h.positive⟩,hm,h.bound,h.watch.distant,
    (h.watch.guard _ ⟨le_trans (by norm_num) hd,le_rfl⟩).2.2.1,h.watch.final,h.fine,
    ⟨R₀,he,hr,ho⟩⟩ h.budget hj
  unfold hole
  linarith only [h.far]

end Stage

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Tail
end
