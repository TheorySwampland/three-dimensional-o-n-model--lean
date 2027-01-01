module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Chart.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Unit.Weight
import Mathlib.Tactic.Linarith

/-! Freeze units at the sensor and enlarge only the second aperture when necessary. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Critical NonGaussian Real Set Filter MeasureTheory Stress.Fixed
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame cut kernel)
open QFTInfra.Foundation (Point radius)
open Source.Lattice (Window)
open scoped Topology

variable {ν : Construction.Mesh.Grid.Law} {F : Frame} {B ρ L m K : ℝ}
    {c x : Point 2} {ω g : Point 2 → ℝ}


theorem Range.normalize (r : Range B ρ L c x m) : Range 1 ρ L c x m :=
  ⟨one_pos,r.unit,r.size,by linarith only [r.unit.2],
    by rw [log_one,abs_zero]; exact (abs_nonneg _).trans r.small,r.narrow,r.wide,
    r.center,r.support⟩

theorem Shape.normalize (s : Shape B ρ L c ω) (r : Range B ρ L c x m) :
    Shape 1 ρ L c (Unit.lengths B ω) := by
  constructor
  · intro y
    simpa only [level,log_one,zero_sub,inv_one,one_smul,contour] using
      s.local_height r.positive y
  intro y z hd
  rw [div_one]
  exact s.oscillation r y z hd

theorem Test.normalize (h : Test B x g) (hb : 0 < B) :
    Test 1 x (Unit.test B g) := by
  refine ⟨by rw [one_smul]; exact h.support hb,fun _ => h.bounded _,?_⟩
  intro y z
  rw [div_one]
  exact h.oscillation hb y z

def adjusted (w : Window) (B v : ℝ) : Window :=
  {Unit.window B w with v := max (w.v/B) v}

theorem adjusted_eq (w : Window) (B v : ℝ) (hv : v ≤ w.v/B) :
    adjusted w B v = Unit.window B w := by
  rw [adjusted,max_eq_left hv]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
