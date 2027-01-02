module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Layout.Radius
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Wall.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Round
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! Transport the integer arm wall exactly to the original logarithmic mesh at a negative visit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Epoch

open Critical NonGaussian Filter MeasureTheory Network Real
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Meet.Weight (actual)
open scoped Topology

variable {m L s j n i B : ℕ} {R r : Spacing}
    {l : Filter ℕ} {w J : ℕ → ℝ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {Q : FieldLaw 2} {U : Set (FieldLaw 2)}

def depth (m L s n j : ℕ) := Chain.radius m L (Depth.move (-(j:ℤ)) (n+s))

def shift (m L s : ℕ) := log (width L) + s*log (width m)

theorem exponential (m L s n : ℕ) :
    exp (time (shift m L s) (log (width m)) n) =
      (width L:ℝ)*(width m:ℝ)^(n+s) := by
  have hm : 0 < (width m:ℝ) := Nat.cast_pos.mpr (width_pos _)
  have hl : 0 < (width L:ℝ) := Nat.cast_pos.mpr (width_pos _)
  rw [show time (shift m L s) (log (width m)) n =
      log (width L) + (↑(n+s):ℝ)*log (width m) by unfold time shift; push_cast; ring,
    Real.exp_add,Real.exp_log hl,Real.exp_natCast_mul,Real.exp_log hm]

theorem scale (m L s : ℕ) (hj : j ≤ n+s) :
    (width (depth m L s n j):ℝ)*(width m:ℝ)^j =
      exp (time (shift m L s) (log (width m)) n) := by
  rw [exponential,depth,Chain.Scale.width_radius,Nat.cast_mul,Nat.cast_pow,mul_assoc,← pow_add]
  rw [show Depth.move (-(j:ℤ)) (n+s) + j = n+s by unfold Depth.move; omega]

theorem wall (m L s : ℕ) (R r : Spacing) (B i : ℕ) (hj : j ≤ n+s) :
    Layout.wall (depth m L s n j) B R r i =
      B^i * Magnetic.Word.Wall.radius R (time (shift m L s) (log (width m)) n)
        (r.val / (width m:ℝ)^j) := by
  have hm : 0 < (width m:ℝ)^j := pow_pos (Nat.cast_pos.mpr (width_pos m)) _
  rw [Layout.wall,Magnetic.Word.Wall.radius,← scale m L s hj,
    mul_comm (width (depth m L s n j):ℝ),mul_assoc R.val,
    mul_comm (width (depth m L s n j):ℝ) ((width m:ℝ)^j),
    ← mul_assoc (r.val / _),div_mul_cancel₀ _ hm.ne']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Epoch
end
