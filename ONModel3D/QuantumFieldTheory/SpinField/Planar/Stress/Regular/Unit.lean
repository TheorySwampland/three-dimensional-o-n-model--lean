module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Regular.Mesh
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Definition.ConformalFieldTheory
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Dilation
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Radial
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Compact
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Probe
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Ratio.Limit

/-!
# The magnetic unit on a dilated mesh

The given normalization can vary arbitrarily away from fine meshes.
The same law supplies a nonzero probe and the scaling of its variance.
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

private theorem density_deviation (hs : Scales μ Δ) (t : Spacing) (p : RealTest) :
    t.val ^ 3 * Real.sqrt (∫ ω, (ω (componentTest 0 (Dilation.probe t p))) ^ 2 ∂μ.toMeasure) =
      t.val ^ Δ * Real.sqrt (∫ ω, (ω (componentTest 0 p)) ^ 2 ∂μ.toMeasure) := by
  have he := Collision.Radial.pair_density hs t p p
  rw [Collision.pair, windowPair, Collision.pair, windowPair, two_mul Δ, Real.rpow_add t.property,
    ← sq] at he
  simp only [Collision.Radial.density, componentTest, map_smul, smul_eq_mul, ← sq,
    mul_pow, integral_const_mul] at he
  rw [← Real.sqrt_sq (pow_nonneg t.property.le 3),
    ← Real.sqrt_sq (Real.rpow_nonneg t.property.le Δ),
    ← Real.sqrt_mul (sq_nonneg _), ← Real.sqrt_mul (sq_nonneg _)]
  apply congrArg Real.sqrt
  rw [mul_left_comm ((t.val ^ Δ) ^ 2)] at he
  exact mul_left_cancel₀ two_ne_zero he

/-- Relative magnetic normalization for a fixed change of mesh. -/
theorem tendsto_inverse_magnetic_ratio (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (t : Spacing) :
    Tendsto (fun a => (z a).val / (z (Dilation.mesh t a)).val) atBot (𝓝 (t.val ^ Δ)) := by
  refine tendsto_iff_seq_tendsto.mpr fun a ha => ?_
  have lim {b : ℕ → Spacing} (hb : Tendsto b atTop atBot) :
      HasFieldLimit atTop (fun j => law ν S z (b j)) μ :=
    ⟨h.convergence.1.comp hb, fun n f => ⟨(h.convergence.2 n f).1,
      fun j => (h.convergence.2 n f).2.1 (b j), (h.convergence.2 n f).2.2.comp hb⟩⟩
  have hb := (Dilation.tendsto_mesh t).comp ha
  have hr := (tendsto_probe_factor hS (lim ha) (Dilation.probe t plateau)).const_mul (t.val ^ 3)
  rw [density_deviation h.dilation] at hr
  have hn := (Real.sqrt_pos.mpr (h.nondegenerate.2 0 plateau plateau_ne_zero)).ne'
  have hratio := hr.div (tendsto_probe_factor hS (lim hb) plateau) hn
  rw [mul_div_cancel_right₀ _ hn] at hratio
  refine hratio.congr' ?_
  filter_upwards [hb.eventually (probe_pos hν hS plateau_ne_zero)] with j hj
  simp only [Pi.div_apply, Function.comp_apply] at hj ⊢
  rw [mul_left_comm, ← Dilation.norm ν hS, mul_div_mul_right _ _ hj.ne']

/-- Regular variation belongs to the specified magnetic unit itself. -/
theorem tendsto_magnetic_ratio (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (t : Spacing) :
    Tendsto (fun a => (z (Dilation.mesh t a)).val / (z a).val) atBot (𝓝 (t.val ^ (-Δ))) := by
  rw [Real.rpow_neg t.property.le]
  simpa only [inv_div] using
    (tendsto_inverse_magnetic_ratio hν hS h t).inv₀ (Real.rpow_pos_of_pos t.property Δ).ne'

theorem tendsto_magnetic_ratio_on_mesh (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (t : Spacing)
    {a : ℕ → Spacing} (ha : Vanishing a) :
    Tendsto (fun k => (z (Dilation.mesh t (a k))).val / (z (a k)).val)
      atTop (𝓝 (t.val ^ (-Δ))) :=
  (tendsto_magnetic_ratio hν hS h t).comp (Ratio.tendsto_atBot_of_vanishing ha)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
