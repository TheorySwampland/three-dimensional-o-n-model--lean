module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Seed.Derivative.Probe
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Covariance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Compact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Uniform second moments for the moving probe coordinates.
The starting scale is independent of the test, so translated
tests may grow with the number of restart stages. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Rough

open Critical NonGaussian Filter MeasureTheory
open Speed (spacing)
open Observation (generator)
open scoped Topology

local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {S : LatticeFamily} {p : RealTest}
    {d : Spacing} {x : ℝ}

theorem input_bound (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hp : p ≠ 0) (d : Spacing) :
    ∃ C ≥ (0:ℝ), ∀ᶠ x in atTop, ∀ (j : Fin 2) (f : RealTest),
      (∫ σ, (Seed.input ν S p d j f x σ)^2 ∂ν.toMeasure) ≤ C * testSize f ^ 2 := by
  obtain ⟨L,_,hL,_,hc⟩ := probe_comparable hν hS hp
  let z := varianceUnit ν (Mesh.input_of_free hν).positive.twoPoint_nonneg
  refine ⟨(d.val/L)^2 * envelopeConstant^2,by positivity,?_⟩
  filter_upwards [Observation.tendsto_spacing.eventually hc,
    Observation.eventually_pos hν hS hp] with x hx hpos j f
  let a := spacing x
  let b := (z a).val * probeNorm ν S p a
  have hb : L ≤ b := hx.1
  have hb' := hL.trans_le hb
  have hz : 0 < (z a).val := (z a).property
  have hd := d.property
  have hi := integral_component_sq_le (Mesh.input_of_free hν).reflected.stationary
    (lattice_scaled hS z) a j f
  have he (σ : Ω) : Seed.input ν S p d j f x σ =
      d.val / b * (((z a).val • S a σ) (componentTest j f)) := by
    simp only [Seed.input,Observation.sample,probeUnit,dite_eq_left hpos,smul_apply,smul_eq_mul]
    change d.val * ((probeNorm ν S p a)⁻¹ * _) =
      d.val / ((z a).val * probeNorm ν S p a) * _
    change 0 < probeNorm ν S p a at hpos
    field_simp
    rfl
  simp_rw [he,mul_pow]
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left hi (sq_nonneg _)).trans ?_
  rw [mul_pow,← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (div_nonneg hd.le hb'.le)
      (div_le_div_of_nonneg_left hd.le hL hb) 2) (sq_nonneg _)) (sq_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Rough
