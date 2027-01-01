module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Pole.Spot.Chord
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Retain cubic spatial decay after introducing a relative error in position. -/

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


def mass (B E : ℝ) := B^2 * Optics.cost (4*E)^3

theorem mass_pos (hb : 1 ≤ B) (he : 1 ≤ E) : 0 < mass B E := by
  have h := zero_lt_one.trans_le (Optics.cost_one (show 1 ≤ 4*E by linarith only [he]))
  have hp := zero_lt_one.trans_le hb
  unfold mass
  positivity

def loss (B E : ℝ) := B * mass B E * (2*E)

theorem value (hb : Optics.Constants ν B) (g : Optics.Range E s)
    (hy : 1+‖x‖ ≤ 2*(1+‖y‖)) (t : ℝ) :
    gain ν t (chord s y) ≤ mass B E * chartDecay x := by
  have he := g.one
  have hl := hb.price.gain_le (Optics.cost_one (show 1 ≤ 4*E by linarith only [he]))
    (segment g hy) t
  rw [chordLog,exp_log (chord_pos g.pos.le _)] at hl
  exact hl

theorem change (hb : Optics.Constants ν B) (g : Optics.Range E s)
    (hy : 1+‖x‖ ≤ 2*(1+‖y‖)) (t : ℝ) :
    |gain ν t (chord s y)-gain ν t (chord s x)| ≤ loss B E * chartDecay x * ‖y-x‖ := by
  let F : Frame := ⟨ν,t,1,0,0⟩
  have he := g.one
  have hl := Optics.gain_change (F := F) hb.free hb.price hb.slope
    (show 1 ≤ 4*E by linarith only [he]) (segment g hy)
    (segment g (show 1+‖x‖ ≤ 2*(1+‖x‖) by linarith only [norm_nonneg x]))
  have hm := chordLog_change g x y
  unfold chordLog at hl hm
  rw [exp_log (chord_pos g.pos.le _),exp_log (chord_pos g.pos.le _)] at hl
  have hp := mass_pos hb.price.1 he
  have h₁ := zero_lt_one.trans_le hb.price.1
  have h₂ := chartDecay_pos x
  refine hl.trans ?_
  exact (mul_le_mul_of_nonneg_left hm (show 0 ≤ B*mass B E*chartDecay x by positivity)).trans_eq
    (by unfold loss; ring)

theorem change_decay (hb : Optics.Constants ν B) (g : Optics.Range E s)
    (hd : d ∈ Icc (0:ℝ) (1/2)) (hy : ‖y-x‖ ≤ d*(1+‖x‖)) (t : ℝ) :
    |gain ν t (chord s y)-gain ν t (chord s x)| ≤ loss B E * d * ((1+‖x‖)^3)⁻¹ := by
  have hh := change hb g (near hd.2 hy).1 t
  have hc := chartDecay_pos x
  have hp : 0 ≤ loss B E := mul_nonneg
    (mul_nonneg (zero_le_one.trans hb.price.1) (mass_pos hb.price.1 g.one).le)
    (mul_nonneg two_pos.le (zero_le_one.trans g.one))
  refine hh.trans ((mul_le_mul_of_nonneg_left hy (mul_nonneg hp hc.le)).trans ?_)
  rw [mul_mul_mul_comm]
  exact mul_le_mul_of_nonneg_left (decay x) (mul_nonneg hp hd.1)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Pole.Spot
end
