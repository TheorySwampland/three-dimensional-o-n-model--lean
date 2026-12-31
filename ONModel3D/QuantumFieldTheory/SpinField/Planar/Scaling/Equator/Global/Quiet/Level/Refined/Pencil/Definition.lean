module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Terminal.Shoulder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A pair of circles through the same short chord, with a buffer on its shorter side. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Pencil

open Real Set Metric Biarc
open Latitude (widths belt)
open scoped Pointwise RealInnerProductSpace

variable {a r u θ s b : ℝ} {w : ℂ} {x : Space}

def level (a : ℝ) := √(1-a^2)

def depth (a u : ℝ) := √(sin u ^ 2-a^2)

def slope (a u : ℝ) := cos u / depth a u

def radial (r : ℝ) (x : Space) := cos r*x 0 + sin r*x 2

def inward (r : ℝ) (x : Space) := sin r*x 0 - cos r*x 2

def localCap (a u : ℝ) :=
  {x : Space | slope a u * (level a - x 0) < x 2}

def cap (a r u : ℝ) :=
  {w : ℂ | slope a u * (level a - radial r (stereo w)) < inward r (stereo w)}

def delta : ℝ := 1/125

def left (a r : ℝ) := cap a r (r-delta)

def right (a r : ℝ) := cap a r (r+delta)

def rim (a r : ℝ) := {w : ℂ | -(a^11) < inward r (stereo w)}

def base (a r : ℝ) := left a r ∩ (right a r ∪ rim a r)

def top (a r : ℝ) := right a r ∪ (left a r ∩ rim a r)

def wide (a r : ℝ) := left a r ∪ right a r

def clip (a r : ℝ) := left a r \ closure (base a r)

theorem cap_open (a r u : ℝ) : IsOpen (cap a r u) := by
  have h := stereo_continuous
  apply isOpen_lt
  · unfold radial
    fun_prop
  unfold inward
  fun_prop

theorem rim_open (a r : ℝ) : IsOpen (rim a r) := by
  have h := stereo_continuous
  apply isOpen_lt continuous_const
  unfold inward
  fun_prop

theorem base_open (a r : ℝ) : IsOpen (base a r) :=
  (cap_open a r _).inter ((cap_open a r _).union (rim_open a r))

theorem top_open (a r : ℝ) : IsOpen (top a r) :=
  (cap_open a r _).union ((cap_open a r _).inter (rim_open a r))

theorem common (a r : ℝ) : left a r ∩ top a r = base a r := by
  ext w
  simp only [top,base,mem_inter_iff,mem_union]
  tauto

theorem unites (a r : ℝ) : left a r ∪ top a r = wide a r := by
  ext w
  simp only [top,wide,mem_inter_iff,mem_union]
  tauto

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Pencil
