module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Rise
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Split

/-! Inner and outer corrections on the great circle through three neighboring Bow.cap centers. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Hinge

open Filter Real Set MeasureTheory
open Bow

variable {F : Readout} {h : ℝ} {j k : ℕ} {z : ℝ × ℝ}

def innerLink (F : Readout) (h : ℝ) (j : ℕ) (z : ℝ × ℝ) :=
  F z (Bow.cap z 0 0 ∩ Bow.join z (Bow.span z.1 h (j+1)) π 0) - F z (Bow.cap z 0 0)

def lens (z : ℝ × ℝ) (p φ : ℝ) := Bow.cap z p φ ∩ Bow.cap z 0 0

def innerHinge (F : Readout) (h : ℝ) (j : ℕ) (z : ℝ × ℝ) :=
  defect (F z) (lens z (Bow.span z.1 h (j+1)) π) (lens z (Bow.span z.1 h (j+1)) 0)

def gap (F : Readout) (h : ℝ) (j : ℕ) (z : ℝ × ℝ) :=
  let p := Bow.span z.1 h (j+1)
  defect (F z) (Bow.cap z p π) (Bow.cap z p 0)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Hinge
end
