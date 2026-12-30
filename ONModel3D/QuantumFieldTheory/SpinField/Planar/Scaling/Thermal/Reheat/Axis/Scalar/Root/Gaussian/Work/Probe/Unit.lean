module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Chain.Marked.Unit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Row
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Chain.Marked.Unit

/-! Magnetic normalization and sensor height throughout the thermal band. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Chain.Marked

open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh Stress.Fixed.Construction.Mesh.Chain
open QFTInfra.Foundation Matrix MeasureTheory
open Critical hiding amplitude
open NonGaussian Scaling Filter
open Response (mesh mesh_val)
open scoped ContDiff Topology
open Stress.Fixed.Construction.Mesh.Chain.Marked (span span_pos radial amplitude magneticMass height small_box)

variable {β : ℝ}
variable {ν : Grid.Law} {z : Spacing → Spacing} {n : ℕ} {h : ℝ}

theorem mass_pos (hν : Row β ν) (hn : 0 < n) (hh : 0 < h) :
    0 < magneticMass ν n h :=
  mul_pos (pow_pos (span_pos hn hh) _) (hν.boxSum_pos _)

theorem height_identity (hν : Row β ν) (hn : 0 < n) (hh : 0 < h) :
    Real.sqrt (height ν z n h) * Real.sqrt (4 ^ 3) * Grid.normalization ν (span n h) =
      amplitude z n h := by
  have hb : 0 < amplitude z n h :=
    mul_pos (mul_pos hh (pow_pos (mesh n).property _)) (z (mesh n)).property

  have hm := Real.sqrt_pos.mpr (mass_pos hν hn hh)
  change _ * _ * (Real.sqrt (magneticMass ν n h))⁻¹ = _
  rw [height, Real.sqrt_sq (by positivity), div_mul_cancel₀ _ (by positivity), mul_assoc,
    mul_inv_cancel₀ hm.ne', mul_one]

theorem height_bound (hν : Row β ν) (hn : 0 < n) (hh : 0 < h)
    (hu : 128 * h ≤ 1) {A : ℝ} (ha : h ^ 2 * A ≤ 1)
    (hb : (z (mesh n)).val ^ 2 * boxSum ν n ≤ A * (n : ℝ) ^ 3) :
    height ν z n h ≤ 2 := by
  have hp : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hs : span n h ≤ (n : ℝ) := by
    unfold span
    linarith only [mul_le_mul_of_nonneg_left hu hp.le, hp]

  have hm := hν.boxSum_mono (small_box hn hh hu)
  have hb' := (mul_le_mul_of_nonneg_left hm (sq_nonneg (z (mesh n)).val)).trans hb
  have hu' := mul_le_mul (pow_le_pow_left₀ (span_pos hn hh).le hs 3) hb'
    (mul_nonneg (sq_nonneg _) (hν.boxSum_pos _).le) (pow_nonneg hp.le 3)
  rw [height, div_pow, mul_pow, Real.sq_sqrt (mass_pos hν hn hh).le,
    Real.sq_sqrt (by positivity), div_le_iff₀ (by norm_num : (0 : ℝ) < 4 ^ 3)]
  calc
    _ = h ^ 2 * (span n h ^ 3 * ((z (mesh n)).val ^ 2 * boxSum ν (2 * ⌊span n h⌋₊))) /
        (n : ℝ)^6 := by
      rw [amplitude, magneticMass, mesh_val hn]
      field_simp
    _ ≤ h ^ 2 * ((n : ℝ)^3 * (A * (n : ℝ)^3)) / (n : ℝ)^6 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hu' (sq_nonneg _)) (by positivity)
    _ = h ^ 2 * A := by field_simp
    _ ≤ 2 * 4 ^ 3 := by linarith only [ha]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Chain.Marked
end
