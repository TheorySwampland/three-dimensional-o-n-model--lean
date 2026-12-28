module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Realization
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Position
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Multiplier
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Mesh

/-! The real-component unit can be chosen directly at each lattice
spacing. The axial spin pair is measured at the mesh radius, without
a choice of probe, subsequence or scaling exponent. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid

open Critical Critical.Interaction Collision Filter NonGaussian Threshold QFTInfra.Foundation
open NonGaussian.Harmonic.Pair (axisPoint axis_ne)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2} {a : ℕ → Spacing}

def axialUnit (hν : IsFreeBoundaryState betaChi ν) : UnitFn := fun b =>
  ⟨(Real.sqrt (axial ν (meshRadius b) / 2))⁻¹,
    inv_pos.mpr (Real.sqrt_pos.mpr (half_pos (axial_pos hν _)))⟩

theorem axialUnit_exact (hν : IsFreeBoundaryState betaChi ν) (b : Spacing) :
    (axialUnit hν b).val ^ 2 * (axial ν (meshRadius b) / 2) = 1 := by
  have h := half_pos (axial_pos hν (meshRadius b))
  rw [axialUnit, inv_pow, Real.sq_sqrt h.le, inv_mul_cancel₀ h.ne']

variable (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (ha : Vanishing a)
    (hl : Tendsto (fun j => law ν S (probeUnit ν S p) (a j)) atTop (𝓝 Q))

include hν hS hp ha hl

theorem probe_axis :
    Tendsto (fun j => (probeUnit ν S p (a j)).val ^ 2 *
      (axial ν (meshRadius (a j)) / 2)) atTop (𝓝 (line Q 1)) := by
  have hr : Tendsto (fun j => (a j).val * meshRadius (a j)) atTop (𝓝 1) := by
    refine (Thermal.Reheat.distance_limit ha zero_lt_one).congr' ?_
    filter_upwards [ha.eventually_le_const zero_lt_one] with j hj
    rw [Thermal.Reheat.distance, one_mul, meshRadius_eq_floor hj]
  have hz : Tendsto (fun j => Stress.position (a j) 0) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr fun j => ?_
    funext i
    simp [Stress.position]
  have h := (Magnetic.twoPoint_limit hν hS hp ha hl (axis_ne zero_lt_one)
    (Thermal.Reheat.position_axis hr) hz).div_const 2
  rw [mul_div_cancel_left₀ _ two_ne_zero] at h
  simpa only [line, axisPoint, axial, sub_zero, mul_div_assoc] using! h

variable (hu : 0 < line Q 1)
include hu

theorem axialUnit_ratio :
    Tendsto (fun j => (axialUnit hν (a j)).val / (probeUnit ν S p (a j)).val) atTop
      (𝓝 (Real.sqrt (line Q 1))⁻¹) := by
  refine ((probe_axis hν hS hp ha hl).sqrt.inv₀ (Real.sqrt_pos.mpr hu).ne').congr fun j => ?_
  have hz := (probeUnit ν S p (a j)).property
  rw [axialUnit, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hz.le, mul_inv,
    mul_comm, ← div_eq_mul_inv]

/-- Along the original realizing sequence, the deterministic lattice
unit recovers every mixed moment of the jointly calibrated field. -/
theorem axialUnit_limit :
    HasFieldLimit atTop (fun j => law ν S (axialUnit hν) (a j)) (normalizedLaw Q) := by
  have h := fieldLimit_map_smul (Selection.probe_limit_of_tendsto hν hS hp ha hl)
    (axialUnit_ratio hν hS hp ha hl hu)
  simp only [normalizedLaw, law_change ν hS (probeUnit ν S p) (axialUnit hν)]
  exact h

theorem axialUnit_kernel {n : ℕ} (l : Fin n → Fin 2) {y : Config 2 n}
    (hi : Function.Injective y) {x : ℕ → Fin n → Site}
    (hx : Tendsto (fun j => Stress.position (a j) ∘ x j) atTop (𝓝 y)) :
    Tendsto (fun j => (axialUnit hν (a j)).val ^ n * spinMoment ν l (x j)) atTop
      (𝓝 (normalizedKernel Q n l y)) := by
  have h := ((axialUnit_ratio hν hS hp ha hl hu).pow n).mul
    (Magnetic.tendsto hν hS hp ha hl l hi hx)
  refine h.congr fun j => ?_
  rw [div_pow, ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ (probeUnit ν S p (a j)).property.ne')]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid
end
