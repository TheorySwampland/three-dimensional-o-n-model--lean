module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Mesh.Unit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Scale.Radius
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Match the occupation threshold to the charge ratio of the
same two prescribed radii used by the public plan. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Mesh

open MeasureTheory
open NonGaussian (betaChi)
open NonGaussian.Qualification (amplitude_pos)
open Ramp.Budget.Plan.Scale (D radius_one)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {r R : ℕ} {N : ℝ}

def threshold (ν : ProbabilityMeasure (SpinConfiguration 2)) (r : ℕ) (N η : ℝ) :=
  (1/2:ℝ) * N^(3-D ν r N 1-2*η)

theorem threshold_eq (hν : IsFreeBoundaryState betaChi ν) (hr : 1 ≤ r)
    (hN : 1 < N) (he : N = (R:ℝ)/r) (η : ℝ) :
    threshold ν r N η = unit ν R / (2*N^(2*η)*unit ν r) := by
  have hn := zero_lt_one.trans hN
  have hb := amplitude_pos hν r
  have hB := amplitude_pos hν R
  have hu : (Ramp.Budget.Plan.Scale.radius r N 1) = R := by rw [he,radius_one hr]
  rw [threshold,D,hu,Real.rpow_sub hn,Real.rpow_sub hn,Real.rpow_ofNat,
    Real.rpow_logb hn hN.ne' (div_pos hb hB)]
  unfold unit
  rw [show N^3 = ((R:ℝ)/r)^3 by rw [he]]
  field_simp

theorem threshold_mul (hν : IsFreeBoundaryState betaChi ν) (hr : 1 ≤ r)
    (hN : 1 < N) (he : N = (R:ℝ)/r) (η : ℝ) :
    threshold ν r N η * (2*(N^η * unit ν r)) = unit ν R / N^η := by
  have hn := zero_lt_one.trans hN
  have hu := unit_pos hν hr
  rw [threshold_eq hν hr hN he,show 2*η = η+η by ring,Real.rpow_add hn]
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Mesh
end
