module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Plate.Probe.Cell

/-! # A probe perpendicular to the direction of an open transfer path -/

@[expose] public section
noncomputable section

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Plate

open UniqueCFT.Entropy

/-- A probe on a cut between two consecutive columns of the path. -/
structure Transverse (n : ℕ) (B : ℕ+) where
  probe : Probe n
  pose : Pose
  cut : ZMod B.val
  rev : Bool

namespace Transverse

/-- The length of the closed path formed from a path and its reflection. -/
def height (h : ℕ) (hh : 0 < h) : ℕ+ := ⟨2*h, Nat.mul_pos (by decide) hh⟩

variable {n : ℕ} {B d : ℕ+}

/-- Sample the path on one side of the transverse cut. -/
def column (M : Transverse n B) (h : ℕ) (x : Fin (h+1) → Flat.Layer n B d)
    (c : ZMod B.val) (z : Sweep.Site) : Angular.Bits n :=
  x (Angular.cellIndex h (M.pose.atSite z 0)) (c, (M.pose.atSite z 1 : ZMod d.val))

/-- Read the two columns, in the order specified by the probe. -/
def value (M : Transverse n B) (h : ℕ) (x : Fin (h+1) → Flat.Layer n B d) : ℂ :=
  if M.rev then M.probe.read (M.column h x (M.cut+1)) (M.column h x M.cut)
  else M.probe.read (M.column h x M.cut) (M.column h x (M.cut+1))

end Transverse
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Plate
end
