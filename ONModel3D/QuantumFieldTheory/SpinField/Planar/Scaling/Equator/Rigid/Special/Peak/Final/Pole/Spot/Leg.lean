module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Pole.Spot.Point
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Price the differentiated source at every point in the shrinking sensor. -/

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


def leg (ν : ProbabilityMeasure (SpinConfiguration 2)) (j s : ℝ) (x : Point 2) :=
  codim ν (j+chordLog s x) * gain ν j (chord s x)

def motion (B E : ℝ) := B*loss B E + B*(2*E)*1

theorem leg_bound (hb : Optics.Constants ν B) (g : Optics.Range E s) (x : Point 2) (t : ℝ) :
    |leg ν t s x| ≤ B*mass B E := by
  have hu := value hb g (x := 0) (y := x) (by rw [norm_zero]; linarith only [norm_nonneg x]) t
  rw [leg,abs_mul,abs_of_pos (gain_pos (chord_pos g.pos.le _))]
  rw [chartDecay,norm_zero,add_zero,one_rpow,mul_one] at hu
  exact mul_le_mul (hb.slope _) hu (gain_pos (chord_pos g.pos.le _)).le
    (zero_le_one.trans hb.price.1)

theorem leg_change (hb : Optics.Constants ν B) (g : Optics.Range E s) (x : Point 2) (t : ℝ) :
    |leg ν t s x - codim ν t| ≤ motion B E*‖x‖ := by
  have hh : chord s 0 = 1 := by simp [chord,radius]
  have hg := change hb g (x := 0) (y := x) (by rw [norm_zero]; linarith only [norm_nonneg x]) t
  rw [hh,gain_one,chartDecay,norm_zero,add_zero,one_rpow,mul_one,sub_zero] at hg
  have hl := chordLog_change g 0 x
  rw [show chordLog s 0 = 0 by rw [chordLog,hh,log_one],sub_zero,sub_zero] at hl
  have hd := hb.change (t+chordLog s x) t
  rw [add_sub_cancel_left] at hd
  have he := hd.trans (mul_le_mul_of_nonneg_left hl (zero_le_one.trans hb.price.1))
  rw [← mul_assoc] at he
  simpa only [leg,motion,mul_one] using Optics.product (a := codim ν (t+chordLog s x))
    (hb.slope _) (show |(1:ℝ)| ≤ 1 by norm_num) hg he

def total (B C U E : ℝ) := B*mass B E * (C*price B E) + motion B E * U

def contribution (F : Frame) (w : Window) (t s : ℝ) (c x : Point 2) :=
  leg F.ν (F.t+t) s (move t c x) * pointMean F t (Single.field F w t s c) x

theorem Setup.contribution_bound (p : Setup F w t R d) (hb : Optics.Constants F.ν B)
    (g : Optics.Range E s) (hc : ‖c‖ ≤ 1) (hx : ‖move t c x‖ ≤ d/2)
    (hu : Grid.Comparison F.ν C) {U : ℝ}
    (hr : |Grid.raw hb.free (F.t+t) p.radius_pos s| ≤ U) :
    |contribution F w t s c x - codim F.ν (F.t+t) * Grid.raw hb.free (F.t+t) p.radius_pos s| ≤
      total B C U E*d := by
  have he := p.point hb g hc hx hu
  rw [← mul_assoc] at he
  have hm : 0 ≤ motion B E := by
    have h₁ := zero_lt_one.trans_le hb.price.1
    have h₂ := zero_lt_one.trans_le g.one
    have h₃ := mass_pos hb.price.1 g.one
    unfold motion loss
    positivity
  exact Optics.product (leg_bound hb g _ _) hr he
    ((leg_change hb g _ _).trans (mul_le_mul_of_nonneg_left
      (hx.trans (half_le_self p.small.1.le)) hm))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Pole.Spot
end
