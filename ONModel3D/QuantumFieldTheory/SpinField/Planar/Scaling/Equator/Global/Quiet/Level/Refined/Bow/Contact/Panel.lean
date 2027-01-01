module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Fan.Scene
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Fan.Joint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Rate
import Mathlib.Tactic.Linarith

/-! Quantitative separation of angular scales used at a
single contact. Either the half interval is at most a quadrant or
it is a full half turn. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Contact

open Real Set
open Bow.Fan (Scene Data)

abbrev constant : ℝ := 1000000000000

structure Panel (θ d u β w l : ℝ) : Prop where
  scene : Scene θ d u β
  scale : β/100 ≤ d*u
  fits : Bow.Fits β w l
  sector : u ≤ π/2 ∨ u = π
  visible : 10000000000*l ≤ u

variable {θ d u β w l : ℝ}

namespace Panel

theorem pos (p : Panel θ d u β w l) : 0 < w :=
  p.scene.positive.trans_le p.fits.lower

theorem length (p : Panel θ d u β w l) : 0 < l := by
  linarith only [p.fits.upper,p.pos]

theorem tiny (p : Panel θ d u β w l) : w ≤ 1/1000000000000000 := by
  linarith only [p.fits.upper,p.visible,p.scene.angle.2,pi_lt_four]

theorem width (p : Panel θ d u β w l) : w^3 ≤ β/100000000 := by
  have hh := mul_le_of_le_one_left p.scene.positive.le
    (show β ≤ 1 by linarith only [p.fits.lower,p.tiny])
  linarith only [hh,p.fits.spacing]

theorem size (p : Panel θ d u β w l) : β/400 ≤ d := by
  linarith only [p.scale,mul_le_mul_of_nonneg_left (p.scene.angle.2.trans pi_lt_four.le)
    p.scene.turn.1.le]

theorem opening (p : Panel θ d u β w l) : β ≤ u := by
  linarith only [p.scale,p.scene.angle.1,
    mul_le_mul_of_nonneg_right p.scene.turn.2 p.scene.angle.1.le]

end Panel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Contact
end
