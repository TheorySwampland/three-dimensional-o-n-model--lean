module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Compression.Placement
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Compression.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Mesh
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Growth
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Compare the larger annular precision to the physical panel
and to the normalization on the original magnetic mesh. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Compression

open Critical NonGaussian MeasureTheory Filter QFTInfra.Foundation
open Scaling.Equator.Window Stress.Fixed Stress.Fixed.Construction.Displacement
open Report
open White.Predict (Coord vector)
open Gap.Report (Test)
local notation "Ω" => SpinConfiguration 2
open White (Index signal)
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin
open Recovery.Compression (Grid)

variable {K m : ℕ} {a t : Spacing} {U : Set (Point 2)} {Y : Ramp.Panel}
    {ν : ProbabilityMeasure Ω} {H M B T d : ℝ}

/-- A single amplitude works for every mesh and every panel with a
common weight bound in the original unit of susceptibility. -/
def intensity (K : ℕ) (M : ℝ) := Real.sqrt (M * ((K : ℝ) ^ 2 * slidingConstant))

theorem intensity_pos (hK : 0 < K) (hM : 0 < M) : 0 < intensity K M :=
  Real.sqrt_pos.mpr (mul_pos hM (mul_pos (pow_pos (Nat.cast_pos.mpr hK) _)
    slidingConstant_pos))

theorem compare_mass (hν : IsFreeBoundaryState betaChi ν) (hK : 0 < K) (a : Spacing) :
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
  have h := Threshold.boxSum_scale hν hr (Nat.le_mul_of_pos_left r hK)
  refine ((div_le_iff₀ (by positivity : 0 < (↑(K * r) : ℝ) ^ 2)).mp h).trans_eq ?_
  change _ = _ * boxSum ν r
  push_cast
  field_simp

theorem amplitude_pos (hν : IsFreeBoundaryState betaChi ν)
    (hK : 0 < K) (hM : 0 < M) (a : Spacing) :
    0 < White.amplitude ν (intensity K M) (radius K a) :=
  div_pos (intensity_pos hK hM) (Real.sqrt_pos.mpr (Threshold.boxSum_pos hν _))

theorem ratio (hν : IsFreeBoundaryState betaChi ν)
    (hK : 0 < K) (hM : 0 < M) (a : Spacing) {w : ℝ} (hw : w ∈ Set.Icc 0 M) :
    (Real.sqrt (w / Recovery.Panel.mass ν a) /
      White.amplitude ν (intensity K M) (radius K a)) ^ 2 ≤ 1 := by
  have hi : 0 < Recovery.Panel.mass ν a := Threshold.boxSum_pos hν _
  have ho := Threshold.boxSum_pos hν (2 * (3 * radius K a))
  rw [div_pow, Real.sq_sqrt (div_nonneg hw.1 hi.le),
    div_le_iff₀ (sq_pos_of_pos (amplitude_pos hν hK hM a)), one_mul,
    White.amplitude, div_pow, intensity, Real.sq_sqrt (mul_nonneg hM.le
      (mul_nonneg (sq_nonneg _) slidingConstant_pos.le)),
    Real.sq_sqrt ho.le, div_le_div_iff₀ hi ho]
  exact (mul_le_mul hw.2 (compare_mass hν hK a) ho.le hM.le).trans_eq (mul_assoc ..).symm

/-- Enlarging the annulus can only reduce the coefficient bound
required of the lattice normalization. -/
theorem scale (hν : IsFreeBoundaryState betaChi ν) (hK : 0 < K) (a : Spacing) :
    1 / Fold.scale ν (3 * radius K a) ≤ Critical.amplitude ν (meshRadius a) := by
  have hn : 0 < width K a := width_pos hK a
  have hf : ⌊a.val⁻¹⌋₊ ≤ width K a :=
    (Nat.floor_le_ceil _).trans (Nat.le_mul_of_pos_left _ hK)
  have hr : meshRadius a ≤ 3 * radius K a := by
    unfold meshRadius radius
    omega
  have hp := Threshold.boxSum_pos hν (meshRadius a)
  have hq := Threshold.boxSum_mono hν (hr.trans (Nat.le_mul_of_pos_left _
    (by decide : 0 < 2)))
  rw [one_div, Critical.amplitude]
  exact inv_anti₀ (Real.sqrt_pos.mpr
    (mul_pos (pow_pos (Nat.cast_pos.mpr (meshRadius_pos a)) _) hp))
    (Real.sqrt_le_sqrt (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _)
      (Nat.cast_le.mpr hr) 3) hq hp.le (by positivity)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Compression
end
