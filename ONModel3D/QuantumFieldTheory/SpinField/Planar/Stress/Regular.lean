module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Regular.Unit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Regular.Resolution

/-!
# Magnetic and cubic units at a fixed physical separation

Take the large integer width limit with the physical ratio fixed. In the
split reading the two magnetic powers cancel and the cubic correction
has limit one, without convergence of the measured factors themselves.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Critical Critical.Interaction Scaling Filter
open scoped Topology

open MeasureTheory NonGaussian QFTInfra.Field.CorrelationFunction

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {Δ B : ℝ} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {D : Calibration}

theorem tendsto_inverseWidth : Tendsto inverseWidth atTop atBot := by
  have ht : Tendsto (fun R : ℕ+ => (inverseWidth R).val) atTop (𝓝 0) := by
    simpa only [inverseWidth, ratioMesh, one_mul] using
      ratioMesh_vanishing (⟨1, one_pos⟩ : Spacing)
  exact tendsto_atBot.mpr fun b => (ht.eventually_lt_const b.property).mono fun _ h => h.le

theorem tendsto_splitMagnetic (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (t : Spacing) :
    Tendsto (fun R : ℕ+ =>
      t.val ^ (-2 * Δ) * ((z (inverseWidth R)).val / (z (ratioMesh t R)).val) ^ 2)
      atTop (𝓝 1) := by
  have hz : Tendsto (fun R => (z (inverseWidth R)).val / (z (ratioMesh t R)).val)
      atTop (𝓝 (t.val ^ Δ)) :=
    (tendsto_inverse_magnetic_ratio hν hS h t).comp tendsto_inverseWidth
  have ht := (hz.pow 2).const_mul (t.val ^ (-2 * Δ))
  rw [sq (t.val ^ Δ), ← Real.rpow_add t.property Δ Δ, ← Real.rpow_add t.property,
    show -2 * Δ + (Δ + Δ) = 0 by ring, Real.rpow_zero] at ht
  exact ht

theorem tendsto_splitRatio (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (hD : Calibrated ν Δ B z D)
    (c : Part) (t : Spacing) : Tendsto (splitRatio z D Δ c t) atTop (𝓝 1) := by
  obtain ⟨_, _, hd⟩ := hD
  have ht := (tendsto_splitMagnetic hν hS h t).mul (tendsto_factor_ratio (hd c).2.2.1 t)
  rw [mul_one] at ht
  exact ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
