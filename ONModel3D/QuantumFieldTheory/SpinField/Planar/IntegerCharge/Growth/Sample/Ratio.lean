module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Sample.Definition
import Mathlib.Tactic.FieldSimp

/-! The reciprocal mesh is an integer at every dyadic index.
The cell volume thus cancels exactly in the box normalization,
giving compact positive bounds on the change of unit. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Sample

open Critical NonGaussian Threshold
open Scaling.Collision (UnitFn)
open Harmonic.Magnetic (mesh)

variable {ν : History.State} {z : UnitFn} {E : Set ℕ}

theorem base_eq (hν : IsFreeBoundaryState betaChi ν) (j : ℕ) :
    (base hν (mesh j)).val ^ 2 * boxDensity ν (2^j) = 1 := by
  have hu : (mesh j).val = ((↑(2^j : ℕ) : ℝ))⁻¹ := by
    rw [Nat.cast_pow, Nat.cast_two]
    rfl
  have hg := (Mesh.input_of_free hν).positive.twoPoint_nonneg
  have he := cell_volume_mul_unit hg (mesh j)
  rw [Harmonic.Magnetic.radius, hu] at he
  rw [base, boxDensity, Threshold.boxSum_eq, ← amplitude_sq_mul hg (n := 2^j) (by positivity), ← he]
  field_simp

theorem Calibrated.ratio (hz : Calibrated ν z E) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ j : ℕ,
      (z (mesh j)).val / (base hz.free (mesh j)).val ∈ Set.Icc c C := by
  obtain ⟨C,hC,hb⟩ := hz.bound
  have hp : 0 < C := zero_lt_one.trans_le hC
  refine ⟨√(C⁻¹), √C, Real.sqrt_pos.mpr (inv_pos.mpr hp), Real.sqrt_pos.mpr hp, fun j => ?_⟩
  have he := hb (mesh j)
  rw [Harmonic.Magnetic.radius] at he
  have hq : 0 < (z (mesh j)).val / (base hz.free (mesh j)).val :=
    div_pos (z (mesh j)).property (base hz.free (mesh j)).property
  have hs : ((z (mesh j)).val / (base hz.free (mesh j)).val)^2 =
      (z (mesh j)).val^2 * boxDensity ν (2^j) := by
    rw [div_pow, div_eq_iff (pow_ne_zero _ (base hz.free (mesh j)).property.ne'),
      mul_assoc, mul_comm (boxDensity ..), base_eq, mul_one]
  rw [← hs] at he
  simpa only [Set.mem_Icc, Real.sqrt_sq hq.le] using
    And.intro (Real.sqrt_le_sqrt he.1) (Real.sqrt_le_sqrt he.2)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Sample
