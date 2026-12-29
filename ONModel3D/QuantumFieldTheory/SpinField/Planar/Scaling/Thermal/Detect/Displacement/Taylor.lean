module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Transfer.Cut
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Taylor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Displacement.Path

/-! The second order remainder of a translation in a row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Displacement

open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Displacement
open Critical NonGaussian MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (IsLocalL2 shift incr shift_zero shift_sub shift_shift)
open Shell (mirror mirror_nonneg)

variable {β : ℝ}

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {X Y : Observable} {r s : ℕ}

theorem InBox.linearPart (hX : InBox ν r X) (hν : Row β ν)
    (u : Site) : InBox ν (r+1) (linearPart u X) :=
  InBox.sum fun i _ => ((Detect.Displacement.InBox.difference hX) hν i).smul _

theorem InBox.remainder (hX : InBox ν r X) (hν : Row β ν)
    (hr : 0 < r) {u : Site} (hu : u ∈ box r) : InBox ν (r+r) (remainder u X) :=
  (((Detect.Displacement.InBox.move hX) hν hu).sub (hX.enlarge (by omega))).sub
      (((Detect.Displacement.InBox.linearPart hX) hν u).enlarge (by omega))

/-- No interpolation of the cell membership is used. Both differences
on the right act on the same local reading. -/
theorem remainder_le (hν : Row β ν) (hX : InBox ν r X)
    (hr : 0 < r) (hs : r+r+1 ≤ s) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ u ∈ box r, ∀ i j,
      mirror ν (shift u (incr (step j) (incr (step i) X))) s ≤ B)
    {u : Site} (hu : u ∈ box r) : mirror ν (remainder u X) s ≤ 9 * (r : ℝ)^2 * B := by
  have hstep (v : Site) (hv : v ∈ box r) (i : Fin 3) :
      mirror ν (remainder (v + step i) X - remainder v X) s ≤ 3 * r * B := by
    rw [remainder_diff]
    let Y := incr (step i) X
    have hy := (Detect.Displacement.InBox.difference hX) hν i
    have hF (w : Site) (hw : w ∈ box r) : InBox ν s (shift w Y) :=
      ((Detect.Displacement.InBox.move hy) hν hw).enlarge (by omega)
    have he (w : Site) (hw : w ∈ box r) (j : Fin 3) (_ : w + step j ∈ box r) :
        mirror ν (shift (w + step j) Y - shift w Y) s ≤ B := by
      rw [← shift_shift, ← shift_sub]
      exact h w hw i j
    simpa only [shift_zero] using path_le hν hF hB he hv
  have hF (w : Site) (hw : w ∈ box r) : InBox ν s (remainder w X) :=
    ((Detect.Displacement.InBox.remainder hX) hν hr hw).enlarge (by omega)
  have hu' := path_le hν hF (B := 3 * r * B) (by positivity)
    (fun w hw i _ => hstep w hw i) hu
  rw [remainder_zero, sub_zero] at hu'
  exact hu'.trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Displacement
end
