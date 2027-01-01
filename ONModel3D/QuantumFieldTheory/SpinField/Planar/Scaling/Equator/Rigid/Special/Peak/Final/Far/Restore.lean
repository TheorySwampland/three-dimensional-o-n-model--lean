module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Far.Magnetic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Far.Endpoint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Far.Decay
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Recover the complete source from its puncture and a positive local direction. -/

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
    {A B C D H J K L M N R T U a b d k p q s u v w ε : ℝ}

open Source.Insertion (cov)
open Source.Expansion (Series Family measured affine)
open Equator.Quiet.Profile.Insertion (Pricing)
variable {P : Pricing F.ν B} {V W : Family}

open Transport.Gradient (Input fee)
open Expansion (Schedule bill actual corrected)
variable {x l t r : ℝ} {ω : Point 2 → ℝ} {S : Schedule F.ν B}

open QFTInfra.LatticeMaximalCorrelation (shift_zero)
open scoped Classical

namespace Opening

variable (h : Opening F S z ω X a l q x b u R ε U C A)
include h

theorem guard (hf : PositiveSource f B) (hb : 1 ≤ B)
    (hthin : Band.Thin H f) (hh : 0 ≤ H) (ht : H*2^(17/4:ℝ) ≤ R^(1/8:ℝ))
    (hz : ∀ y, dist y (F.position z) ≤ 1/100 → f y = 0)
    (hc : 1 ≤ K) (ha : Band.Allow F.ν B K) (he : 10^6 ≤ exp F.t) :
    Guarded F R z f X (Reference.scalar F a) B K H (nominal R ε) S.P.A S.N ε := by
  have hs := h.stage
  have hg := hs.ready
  have hd : 1 ≤ Outer.hole R := by unfold Outer.hole; linarith only [hs.far]
  have hp := hs.pairing hf (by linarith only [hd,hs.tiny] : S.T.margin*b ≤ Outer.hole R)
    (by unfold Outer.hole; linarith only [hs.far])
  have hi : exp (-F.t) ≤ F.ρ := by
    rw [exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
    exact hg.large
  exact ⟨⟨⟨⟨hg.smooth,hs.fine⟩,he,hs.far,hs.distance.symm⟩,S.P.free,hb,hf,hthin,hh,ht,
    ha,h.charged hf,hs.watch.distant,(hs.watch.guard _
      ⟨le_trans (by norm_num) hd,le_rfl⟩).2.2.1,hs.watch.final⟩,hz,hs.watch.guard,hp,S.P.wall,
    hc,S.separate,hg.large,by linarith only [hi,hs.fine],hs.positive⟩

theorem restore (hw : Window F S.P f g (F.mass f))
    (hs : |cov F f X (shift z (Reference.scalar F a))| ≤ R^(-(16/5:ℝ)))
    (hz : ∀ y, dist y (F.position z) ≤ 1/100 → f y = 0)
    (hf : ∀ t ∈ Icc (0:ℝ) 1, PositiveSource (affine f g t) B)
    (hr : ∀ t ∈ Icc (0:ℝ) 1, Cloud.Regular (affine f g t) (F.position z) S.σ S.H b)
    (hi : Interpolation R (10*ε) A) :
    let y := affine f g (dose R)
    |cov F y X (Cloud.leg F a u z y ω)| ≤ R^(-(25/8:ℝ)) := by
  have hd : 20*b ≤ dist (F.position 0) (F.position z) := by
    rw [Frame.position_zero,dist_zero_left,h.stage.distance]
    linarith only [h.stage.aperture.2,h.stage.far]
  have h₀ := Remove.distant_leg (a := a) (ω := ω) hz
    (h.stage.ready.positive.trans_le h.stage.left.1)
    (by linarith only [h.stage.left.2,h.stage.aperture.2])
  rw [← h₀] at hs
  refine Bridge.restore (connect (V₀ := fun _ => X) (W₀ := actual F a u z ω)
    hw h.budget h.sensor_pole h.scalar_pole le_rfl le_rfl h.pole_nonneg hd hs hf ?_) hi
  intro t ht
  have hp := hf _ ht
  have hb := h.scalar hp (hr _ ht)
  refine ⟨h.stage.pairing hp le_rfl ?_,h.full hp,hb.1,h.magnetic hp,hb.2⟩
  unfold wall
  linarith only [h.stage.tiny,h.stage.far]

end Opening

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Far
end
