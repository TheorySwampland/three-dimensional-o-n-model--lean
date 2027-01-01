module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Coaxial.Packet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Coaxial.Adjust
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Stack.Buffer.Sharp
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Pencil.Band
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! The slope of the reference cap lies strictly between the two pencil slopes on a short interval. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Coaxial

open Metric Real Set Biarc
open Bow.Fan (Chart Sweep Wide radialSize)
open Latitude (widths belt)
open Stack.Portal (Tight pitch View Exact)
open scoped RealInnerProductSpace


open Stack.Portal (Rigid)
open Refined.Stack (Local stage probe)

variable {a b u U s t θ r w C E β ε : ℝ} {X Y : ℝ → Set ℂ}
    {g : Chart} {Q : ℝ → Rigid} {T V M N : ℝ → ℝ} {x : Space} {z : ℂ}

def steep (a θ : ℝ) (g : Chart) (r : ℝ) := pitch a (radialSize θ g r)

def front (a w : ℝ) := pitch a (w-Pencil.delta)
def back (a w : ℝ) := pitch a (w+Pencil.delta)

namespace Packet

variable (h : Packet E C β θ a b U u s t ε g X Y Q T V M N)
include h

theorem valid : a ∈ Ioc (0:ℝ) 1 :=
  ⟨h.chord.1,h.chord.2.trans (by norm_num)⟩

theorem small_chord : Pencil.Small a :=
  ⟨h.chord.1,h.chord.2.trans (by norm_num)⟩

theorem pitch_valid : a ∈ Ioc (0:ℝ) (1/100) :=
  ⟨h.chord.1,h.chord.2.trans (by norm_num)⟩

theorem radius_range (hr : r ∈ widths) : Pencil.Band (radialSize θ g r) :=
  ⟨by linarith only [hr.1,(abs_le.mp (h.near_width _ hr)).1],
    by linarith only [hr.2,(abs_le.mp (h.near_width _ hr)).2]⟩

theorem falling : Falling (steep a θ g) := by
  refine ⟨fun r hr => h.small_chord.slope_bounds (h.radius_range hr),?_⟩
  intro r hr s hs hlt
  have hl := h.wide.lower _ hr _ hs hlt
  exact hl.trans (Stack.Buffer.sharp h.pitch_valid (h.radius_range hr)
    (h.radius_range hs) (by linarith only [hl,hlt]))

theorem outside (hw : w ∈ widths) (hr : r ∈ Local w) :
    steep a θ g r + 1/1000 ≤ front a w ∧ back a w + 1/1000 ≤ steep a θ g r := by
  have hy := abs_le.mp (h.near_width _ hr.1)
  have hz := abs_le.mp hr.2
  have h₀ : w-Pencil.delta ∈ Icc (48/100:ℝ) (53/100) := by
    unfold Pencil.delta
    constructor <;> linarith only [hw.1,hw.2]
  have h₁ := Pencil.shifted (d := Pencil.delta) hw (by norm_num [Pencil.delta])
  have he : w-Pencil.delta < radialSize θ g r := by
    unfold Pencil.delta
    linarith only [hz.1,hy.1]
  have hf : radialSize θ g r < w+Pencil.delta := by
    unfold Pencil.delta
    linarith only [hz.2,hy.2]
  have ha := Stack.Buffer.sharp h.pitch_valid h₀ (h.radius_range hr.1) he
  have hb := Stack.Buffer.sharp h.pitch_valid (h.radius_range hr.1) h₁ hf
  unfold steep front back
  unfold Pencil.delta at *
  constructor <;> linarith only [ha,hb,hz.1,hz.2,hy.1,hy.2]

theorem bounded (hr : r ∈ widths) : steep a θ g r ∈ slopeRange := h.falling.range r hr

end Packet

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Coaxial
