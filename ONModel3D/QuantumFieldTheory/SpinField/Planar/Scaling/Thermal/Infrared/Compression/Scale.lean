module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Ratio.Window.Basic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Compression.Encode

/-! The same coefficient compares the physical and enlarged panels
throughout the active interval. Reflection gives the required moving
scale comparison at every row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Compression

open Length.Return (Active)
open Planar.Recovery.Block.Compression (radius radius_pos width width_pos intensity intensity_pos)
open Critical NonGaussian MeasureTheory Filter
open Scaling.Equator.Window Stress.Fixed Stress.Fixed.Construction.Displacement
open Report
open White.Predict (Coord vector)
open Gap.Report (Test)
local notation "Ω" => SpinConfiguration 2
open White (Index signal)
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin
open Recovery.Compression (Grid)

variable {K : ℕ} {ν : ProbabilityMeasure Ω} {H M T : ℝ}

theorem compare_mass (hν : Active ν) (hK : 0 < K) (a : Spacing) :
    boxSum ν (2 * (3 * radius K a)) ≤
      ((K : ℝ) ^ 2 * slidingConstant) * Recovery.Panel.mass ν a := by
  let r := 2 * (3 * Recovery.Panel.radius a)
  have hr : 0 < r := by
    have := Recovery.Compression.radius_pos a
    unfold r
    omega
  have he : 2 * (3 * radius K a) = K * r := by
    unfold radius width r Recovery.Panel.radius Recovery.Layer.radius
    ring
  rw [he]
  rw [mul_comm ((K:ℝ)^2)]
  exact Length.Ratio.Window.box_multiple hν hr hK

theorem amplitude_pos (hν : Active ν)
    (hK : 0 < K) (hM : 0 < M) (a : Spacing) :
    0 < White.amplitude ν (intensity K M) (radius K a) :=
  div_pos (intensity_pos hK hM) (Real.sqrt_pos.mpr (Critical.susceptibility_pos hν.regular.nonneg _))

theorem ratio (hν : Active ν)
    (hK : 0 < K) (hM : 0 < M) (a : Spacing) {w : ℝ} (hw : w ∈ Set.Icc 0 M) :
    (Real.sqrt (w / Recovery.Panel.mass ν a) /
      White.amplitude ν (intensity K M) (radius K a)) ^ 2 ≤ 1 := by
  have hi : 0 < Recovery.Panel.mass ν a := Critical.susceptibility_pos hν.regular.nonneg _
  have ho : 0 < boxSum ν (2 * (3 * radius K a)) :=
    Critical.susceptibility_pos hν.regular.nonneg _
  rw [div_pow, Real.sq_sqrt (div_nonneg hw.1 hi.le),
    div_le_iff₀ (sq_pos_of_pos (amplitude_pos hν hK hM a)), one_mul,
    White.amplitude, div_pow, intensity, Real.sq_sqrt (mul_nonneg hM.le
      (mul_nonneg (sq_nonneg _) slidingConstant_pos.le)),
    Real.sq_sqrt ho.le, div_le_div_iff₀ hi ho]
  exact (mul_le_mul hw.2 (compare_mass hν hK a) ho.le hM.le).trans_eq (mul_assoc ..).symm

/-- Enlarging the annulus can only reduce the coefficient bound
required of the lattice normalization. -/
theorem scale (hν : Active ν) (hK : 0 < K) (a : Spacing) :
    1 / Fold.scale ν (3 * radius K a) ≤ Critical.amplitude ν (meshRadius a) := by
  have hn : 0 < width K a := width_pos hK a
  have hf : ⌊a.val⁻¹⌋₊ ≤ width K a :=
    (Nat.floor_le_ceil _).trans (Nat.le_mul_of_pos_left _ hK)
  have hr : meshRadius a ≤ 3 * radius K a := by
    unfold meshRadius radius
    omega
  have hp := Critical.susceptibility_pos hν.regular.nonneg (meshRadius a)
  have hq := Critical.susceptibility_mono hν.regular.nonneg (hr.trans (Nat.le_mul_of_pos_left _
    (by decide : 0 < 2)))
  rw [one_div, Critical.amplitude]
  exact inv_anti₀ (Real.sqrt_pos.mpr
    (mul_pos (pow_pos (Nat.cast_pos.mpr (meshRadius_pos a)) _) hp))
    (Real.sqrt_le_sqrt (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _)
      (Nat.cast_le.mpr hr) 3) hq hp.le (by positivity)))

variable {r : ℕ}

theorem scale_bound (hν : Active ν)
    (hr : 0 < r) (hT : 0 < T) (hH : 0 < H) {u : ℝ} (hu : u^2 * (r:ℝ)^3 ≤ H) :
    |u * White.amplitude ν T r| ≤ T * Real.sqrt (27*H) / Fold.scale ν (3*r) := by
  have hx : 0 < boxSum ν (2*(3*r)) := Critical.susceptibility_pos hν.regular.nonneg _
  apply le_of_sq_le_sq _ (by unfold Fold.scale; positivity)
  rw [sq_abs,mul_pow,White.amplitude,div_pow,Real.sq_sqrt hx.le,div_pow,mul_pow,
    Real.sq_sqrt (by positivity),Fold.scale,Real.sq_sqrt (by positivity)]
  push_cast
  field_simp
  nlinarith only [hu]


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Compression
end
