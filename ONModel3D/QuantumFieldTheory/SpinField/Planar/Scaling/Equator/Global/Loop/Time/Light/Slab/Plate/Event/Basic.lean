module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Plate.Probe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Plate.Move
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-! # A placed time event in ordinary and angled coordinates -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Plate

open UniqueCFT.Entropy

/-- A placed probe on the time edge starting at a specified integer time. -/
structure Event (n : ℕ) where
  probe : Probe n
  pose : Pose
  time : ℤ
  rev : Bool

namespace Event

variable {n : ℕ} (E : Event n)

/-- Read the event on the appropriate consecutive ordinary layers. -/
def value {T m b : ℕ+} (x : ZMod T.val → Flat.Layer n m b) : ℂ :=
  let u := x (E.time : ZMod T.val) ∘ E.pose.reduce m b
  let v := x ((E.time : ZMod T.val)+1) ∘ E.pose.reduce m b
  if E.rev then E.probe.read v u else E.probe.read u v

/-- Translate time and the two transverse placement coordinates. -/
def move (u v w : ℤ) : Event n :=
  { E with time := E.time+u, pose := E.pose.move ![v,w] }

/-- Exchange the two transverse placement axes. -/
def swap : Event n := { E with pose := E.pose.swap }

theorem value_advance {T m b : ℕ+} (x : ZMod T.val → Flat.Layer n m b) (u : ℤ) :
    E.value (Plate.advance u x) = (E.move u 0 0).value x := by
  have hzero : ![(0 : ℤ), 0] = (0 : Sweep.Site) := by
    funext j
    fin_cases j <;> rfl
  have hpose : E.pose.move ![(0 : ℤ), 0] = E.pose := by
    rw [hzero]
    simp [Pose.move]
  simp [value, move, hpose, Plate.advance, add_assoc, add_comm]

/-- One time section read at its site-dependent angled-layer coordinate. -/
def angledColumn {T m b : ℕ+} (x : ZMod m.val → Tilt.Layer n T b)
    (t : ℤ) (z : Sweep.Site) : Angular.Bits n :=
  x (↑(t+E.pose.atSite z 0) : ZMod m.val) (Tilt.rowShift T (-t))
    (Tilt.rowShift b (E.pose.atSite z 1))

/-- Read both time sections of the event in angled coordinates. -/
def angled {T m b : ℕ+} (x : ZMod m.val → Tilt.Layer n T b) : ℂ :=
  let u := E.angledColumn x E.time
  let v := E.angledColumn x (E.time+1)
  if E.rev then E.probe.read v u else E.probe.read u v

theorem angledColumn_diagonal {T m b : ℕ+} (x : ZMod m.val → Tilt.Layer n T b) (u t : ℤ) :
    E.angledColumn (Plate.diagonal u x) t = (E.move u u 0).angledColumn x (t+u) := by
  funext z
  have hfirst : (E.move u u 0).pose.atSite z 0 = E.pose.atSite z 0+u := by
    simp [move, Pose.atSite_move]
  have hsecond : (E.move u u 0).pose.atSite z 1 = E.pose.atSite z 1 := by
    simp [move, Pose.atSite_move]
  have hrow : Tilt.rowShift T (-t)-Tilt.rowShift T u = Tilt.rowShift T (-(t+u)) := by
    apply (ZMod.finEquiv T.val).injective
    simp only [map_sub, Tilt.rowShift, RingEquiv.apply_symm_apply, Int.cast_neg, Int.cast_add]
    abel
  have hindex :
      (↑(2*u : ℤ) : ZMod m.val) + (↑(t+E.pose.atSite z 0) : ZMod m.val) =
        (↑((t+u)+(E.pose.atSite z 0+u)) : ZMod m.val) := by
    push_cast
    ring
  unfold angledColumn
  rw [Plate.diagonal, Tilt.rot_apply, hfirst, hsecond, hrow, hindex]

theorem angled_diagonal {T m b : ℕ+} (x : ZMod m.val → Tilt.Layer n T b) (u : ℤ) :
    E.angled (Plate.diagonal u x) = (E.move u u 0).angled x := by
  simp only [angled, angledColumn_diagonal, move]
  rw [add_right_comm E.time 1 u]
  rfl

end Event

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Plate
end
