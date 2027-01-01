module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Pole.Spot.Probe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Pole.Grid.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Optics.Field
import Mathlib.Tactic.Linarith

/-! Compare the scaled point response with the centered spin uniformly over the sensor. -/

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


open Equator.Quiet.Profile.Insertion (CompactSource)
open Equator.Quiet.Profile.Insertion.Frame (site_nonneg)

theorem Setup.placed (p : Setup F w t R d) (g : Optics.Range E s) (hc : ‖c‖ ≤ 1) :
    Optics.At E s t c := by
  refine ⟨g,p.time.1,?_,hc.trans g.one⟩
  exact (exp_le_exp.mpr p.time.2).trans (le_mul_of_one_le_right (exp_pos _).le
    (one_le_pow₀ g.one))

theorem Setup.source (p : Setup F w t R d) (g : Optics.Range E s) (hc : ‖c‖ ≤ 1)
    (hb : Optics.Constants F.ν B) : CompactSource (Single.field F w t s c) :=
  ((p.placed g hc).positive hb p.window c).toCompactSource

theorem Setup.point (p : Setup F w t R d) (hb : Optics.Constants F.ν B)
    (g : Optics.Range E s) (hc : ‖c‖ ≤ 1) (hx : ‖move t c x‖ ≤ d/2)
    (hu : Grid.Comparison F.ν C) :
    |pointMean F t (Single.field F w t s c) x - Grid.raw hb.free (F.t+t) p.radius_pos s| ≤
      C * (price B E*d) := by
  have hf := (p.placed g hc).positive hb p.window c
  rw [Grid.raw,dite_eq_left g.pos]
  apply pointMean_bound hb.free p.smooth hf.toCompactSource
  intro i hi
  have hw := front_window hb.free g.pos.le p.radius_pos (F.t+t)
  exact hu _ ((site_local p.smooth hf.toCompactSource).shifted i)
    (Grid.compact hw.1 _ _) (fun j => site_nonneg p.smooth hf.nonneg (i+j))
    (Grid.coeff_nonneg hw _ _) (mul_nonneg (price_pos hb.price.1 g.one).le p.small.1.le)
    (p.site hb g hx hi hf.integrable)

theorem Setup.clip (p : Setup F w t R d) (hx : ‖move t c x‖ ≤ d/2) :
    Single.window w c x = 1 := by
  apply cut_one p.window
  rw [move_norm t]
  have he := (exp_le_exp.mpr p.time.2).trans exp_one_lt_three.le
  have hm : 1 ≤ w.f := p.width.trans (mul_le_of_le_one_left p.window.le (p.small.2.trans
    (by norm_num)))
  exact (mul_le_mul he hx (norm_nonneg _) (by norm_num)).trans
    (by linarith only [hm,p.small.2])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Pole.Spot
end
