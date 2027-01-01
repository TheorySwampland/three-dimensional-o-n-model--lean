module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Stack.Frame.Input
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Stack.Frame.Vector
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Stack.Frame.Axis
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Fan.Stretch
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Basic parameters of the two supporting disks in the dilated chart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Stack

namespace Portal

open Set Real Filter Biarc Metric
open Latitude (widths belt)
open Bow.Fan (Chart Wide Sweep radialSize Steady)
open scoped RealInnerProductSpace

variable {C D : ℝ}
namespace Input


def zoom (i : Input C D) (r : ℝ) := orbit (i.θ,r)
def radius (i : Input C D) (r : ℝ) := i.zoom r*i.g.radius r
def chordHeight (i : Input C D) := √(1-i.a^2)
def distance (i : Input C D) (r : ℝ) := offset (i.zoom r) (i.g.center r) (i.g.radius r)
def margin (i : Input C D) (r : ℝ) := level (i.zoom r) i.g r i.c
def error (i : Input C D) (r : ℝ) := deviation (i.zoom r) i.g r i.b i.c (i.F r)
def spindle (i : Input C D) (r : ℝ) := hub (i.zoom r) i.g r i.c
def mark (i : Input C D) (r : ℝ) := lift (i.zoom r) (i.F r)
def width (i : Input C D) (r : ℝ) := i.margin r+i.error r
def lengthSq (i : Input C D) (r : ℝ) := ⟪i.spindle r,i.spindle r⟫
def normalSq (i : Input C D) (r : ℝ) := i.lengthSq r-(i.width r)^2
def depth (i : Input C D) (r : ℝ) := (i.margin r+i.error r/2)/i.chordHeight
def shift (i : Input C D) (r : ℝ) := -(i.error r/(2*i.a))
def riseSq (i : Input C D) (r : ℝ) := i.lengthSq r-(i.depth r)^2-(i.shift r)^2
def rise (i : Input C D) (r : ℝ) := √(i.riseSq r)
def target (i : Input C D) (r : ℝ) := triple (i.depth r) (i.shift r) (i.rise r)

def foot (i : Input C D) (r : ℝ) := i.distance r/i.chordHeight
def refSq (i : Input C D) (r : ℝ) := (i.distance r)^2+(i.radius r)^2-(i.foot r)^2

variable (i : Input C D) {r : ℝ}

theorem zoomed (h : r ∈ widths) : i.zoom r ∈ Icc (1:ℝ) 3 :=
  Bow.Fan.zoom i.angle h

theorem normal_one (h : r ∈ widths) : ‖normal i.g r‖ = 1 :=
  normal_unit (lt_of_lt_of_le (by norm_num) (i.wide.size r h).1) (i.sweep.rim r h).start

theorem radius_lb (h : r ∈ widths) : 2/25 ≤ i.radius r := by
  have hh := (i.wide.size r h).1
  exact hh.trans (le_mul_of_one_le_left (le_trans (by norm_num) hh) (i.zoomed h).1)

theorem zoom_bound : Bound (basis C D) zoom := by
  refine ⟨6,by norm_num,Eventually.of_forall fun j => ⟨?_,?_⟩⟩
  · intro r hr
    rw [abs_of_pos (zero_lt_one.trans_le (j.zoomed hr).1)]
    exact (j.zoomed hr).2.trans (by norm_num)
  intro r hr t ht
  wlog hh : r ≤ t generalizing r t
  · rw [dist_comm,abs_sub_comm]
    exact this t ht r hr (le_of_not_ge hh)
  rcases hh.eq_or_lt with e|e
  · rw [e,dist_self,sub_self,abs_zero,mul_zero]
  have h := Bow.Fan.zoom_change j.angle hr ht e
  rw [Real.dist_eq,abs_sub_comm,abs_sub_comm r t,abs_of_nonneg (sub_nonneg.mpr e.le),
    zoom,zoom,abs_of_nonneg (le_trans (by linarith only [e]) h.1)]
  exact h.2

theorem short_event : ∀ᶠ j in (basis C D), j.a ≤ 1/10000 := by
  filter_upwards [vanishes.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/10000))] with j hj
  exact j.short.trans hj

theorem height_sq : Positive (basis C D) (fun j _ => 1-j.a^2) := by
  refine ⟨1/2,by norm_num,?_⟩
  filter_upwards [short_event] with j hj r _
  linarith only [pow_le_pow_left₀ j.chord.1.le hj 2]

theorem height_pos : Positive (basis C D) (fun j _ => j.chordHeight) := height_sq.sqrt

theorem height_bound : Bound (basis C D) (fun j _ => j.chordHeight) :=
  ((Bound.const 1).sub base_bound.square).sqrt height_sq

end Input

end Portal

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Stack
end
