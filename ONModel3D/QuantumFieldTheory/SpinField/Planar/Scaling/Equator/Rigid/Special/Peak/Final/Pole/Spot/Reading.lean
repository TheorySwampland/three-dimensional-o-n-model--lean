module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Pole.Spot.Density
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Insertion.Single
import Mathlib.Tactic.Ring

/-! The volume and unit factors cancel exactly in the moving magnetic derivative. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Pole.Spot

open Critical NonGaussian Real Set Filter MeasureTheory Stress.Fixed
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame cut_mem cut_one)
open Source.Motion (D D_pos)
open Source.Lattice (chartDecay chartDecay_pos Window)
open QFTInfra.Foundation (Point radius)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {F : Frame} {w : Window}
    {s t E B C R d h : ℝ} {x y c : Point 2}

variable {i k : Site}


open Equator.Quiet.Profile.Insertion (kernel kernel_smooth cut_smooth cut_compact)
open Equator.Quiet.Profile.Insertion.Frame (covered_weight)
open Source.Insertion (drive driveTest drive_integrable Density)

def integrand (F : Frame) (w : Window) (h t s : ℝ) (c y : Point 2) :=
  let f := Single.field F w t s c;
  -(driveTest F f (Single.length t s c) (sensor h t c) y * F.mean f (F.point y))

theorem Setup.integral (p : Setup F w t R d) (hb : Optics.Constants F.ν B)
    (g : Optics.Range E s) (hc : ‖c‖ ≤ 1) (h : ℝ) :
    Integrable (integrand F w h t s c) ∧
    reading F w h t s c = ∫ y, integrand F w h t s c y := by
  have hω := (p.placed g hc).length_continuous
  have hW : Continuous (Single.window w c) :=
    (cut_smooth _).continuous.comp (continuous_id.add continuous_const)
  have hK : HasCompactSupport (Single.window w c) :=
    (cut_compact p.window).comp_homeomorph (Homeomorph.addRight c)
  have hy : Continuous (sensor h t c) :=
    (kernel_smooth h).continuous.comp ((continuous_id.add continuous_const).const_smul (exp (-t)))
  let f := Single.field F w t s c
  let b := driveTest F f (Single.length t s c) (sensor h t c)
  have hi : Integrable b := drive_integrable hb.free hW hK hω hy
  have hw := covered_weight p.smooth (p.source g hc hb)
  have hd : Source.Insertion.Density F b (F.mean f) := by
    simpa only [mul_one] using (Source.Insertion.Density.average p.smooth hi hw
      (show IsBoundedObservable (1:Observable) from .of_continuous continuous_const))
  refine ⟨hd.integrable.neg,?_⟩
  change - F.mean f (F.field b) = ∫ y, -(b y * F.mean f (F.point y))
  rw [hd.value,integral_neg]

theorem Setup.integrand_eq (p : Setup F w t R d) (hs : 0 < s) (hh : 0 < h) (hd : h ≤ d/2)
    (c y : Point 2) :
    integrand F w h t s c y = density h t c y * contribution F w t s c y := by
  by_cases hu : sensor h t c y = 0
  · simp only [integrand,driveTest,Pi.mul_apply,hu,mul_zero,zero_mul,neg_zero,density]
  have hv := p.clip ((density_near hh hu).trans hd)
  have he : F.t + Single.length t s c y = F.t+t + chordLog s (move t c y) := by
    rw [Single.length,chordLog,move,chord_D,add_assoc]
  unfold integrand contribution
  dsimp only [driveTest,Pi.mul_apply,drive]
  rw [density,leg,pointMean,he]
  generalize F.mean (Single.field F w t s c) (F.point y) = z
  rw [field_factor F w t hs c y,hv]
  simp only [gain,log_exp]
  ring

theorem Setup.reading (p : Setup F w t R d) (hb : Optics.Constants F.ν B)
    (g : Optics.Range E s) (hc : ‖c‖ ≤ 1) (hh : 0 < h) (hd : h ≤ d/2)
    (hu : Grid.Comparison F.ν C) {U : ℝ}
    (hr : |Grid.raw hb.free (F.t+t) p.radius_pos s| ≤ U) :
    |Pole.reading F w h t s c - codim F.ν (F.t+t) * Grid.raw hb.free (F.t+t) p.radius_pos s| ≤
      total B C U E*d := by
  obtain ⟨hi,he⟩ := p.integral hb g hc h
  rw [he]
  refine average (density_integrable hh t c) hi (density_one hh t c) ?_
  intro y
  rw [p.integrand_eq g.pos hh hd,← mul_sub,abs_mul,abs_of_nonneg (density_nonneg hh t c y)]
  by_cases hy : sensor h t c y = 0
  · simp only [density,hy,mul_zero,zero_mul,le_refl]
  exact mul_le_mul_of_nonneg_left
    (p.contribution_bound hb g hc ((density_near hh hy).trans hd) hu hr)
    (density_nonneg hh t c y)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Pole.Spot
end
