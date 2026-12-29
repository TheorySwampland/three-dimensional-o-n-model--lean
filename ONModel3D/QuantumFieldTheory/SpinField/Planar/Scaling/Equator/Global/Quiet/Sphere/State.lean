module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Reflection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Whole.Basic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Pressure
import Mathlib.Tactic.Ring

/-! Normalize the projected hemispherical source by the free energy
of the complete sphere, in the original magnetic space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere

open Critical Filter MeasureTheory Real
open NonGaussian (betaChi)
open Selection.Letter.Packet.Field.Plane (zeroMirror)
open Recovery.Plane (space mirror_preserving)
open scoped Topology ComplexInnerProductSpace

variable {μ : FieldLaw 2} {c Δ : ℝ}

def free (hu : Stress.UnitCovariance (μ.map fun ω => c • ω) Δ) : ℝ → ℝ :=
  pressure μ.toMeasure (whole hu)

def state (hu : Stress.UnitCovariance (μ.map fun ω => c • ω) Δ)
    (hm : FirstZero.RegularLaw (μ.map fun ω => c • ω)) (hΔ : Δ ∈ Set.Ioo (0:ℝ) (3/2))
    (T : ℝ) : space μ := (exp (-(free hu T)/2) : ℂ) • prepared hu hm hΔ T

variable (hu : Stress.UnitCovariance (μ.map fun ω => c • ω) Δ)
    (hm : FirstZero.RegularLaw (μ.map fun ω => c • ω)) (hΔ : Δ ∈ Set.Ioo (0:ℝ) (3/2))

theorem free_zero : free hu 0 = 0 := by simp [free,pressure]

theorem state_zero : state hu hm hΔ 0 = Recovery.Plane.vacuum μ := by
  rw [state,prepared_zero,free_zero,neg_zero,zero_div,Real.exp_zero,Complex.ofReal_one,one_smul]

include hm hΔ

theorem whole_laplace (hz : MeasurePreserving zeroMirror μ.toMeasure μ.toMeasure)
    (T : ℝ) : Integrable (fun ω => exp (T * whole hu ω)) μ.toMeasure := by
  simp only [whole,mul_add]
  exact mixed_integrable hu hm hΔ hz T T

theorem exp_free (hz : MeasurePreserving zeroMirror μ.toMeasure μ.toMeasure)
    (T : ℝ) : exp (free hu T) = ∫ ω, exp (T * whole hu ω) ∂μ.toMeasure :=
  exp_log (partition_pos (whole_laplace hu hm hΔ hz) T)

theorem free_deriv (hz : MeasurePreserving zeroMirror μ.toMeasure μ.toMeasure) (T : ℝ) :
    HasDerivAt (free hu)
      ((∫ ω, whole hu ω * exp (T * whole hu ω) ∂μ.toMeasure) / exp (free hu T)) T := by
  rw [exp_free hu hm hΔ hz]
  exact pressure_deriv (whole_laplace hu hm hΔ hz) T

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {a : ℕ → Spacing}

theorem norm_prepared (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 μ))
    (hn : μ.toMeasure ≠ Measure.dirac (0 : Field 2)) (T : ℝ) :
    ‖prepared hu hm hΔ T‖ = exp (free hu T/2) := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), prepared_inner hu hm hΔ hν hS ha hl hn]
  change Real.sqrt (∫ ω, exp (mixed hu T T ω) ∂μ.toMeasure) = _
  rw [← Real.sqrt_sq (exp_pos (free hu T/2)).le, sq,← exp_add,add_halves,
    exp_free hu hm hΔ (mirror_preserving hν hS hl)]
  simp only [mixed,whole,mul_add]

theorem norm_state (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 μ))
    (hn : μ.toMeasure ≠ Measure.dirac (0 : Field 2)) (T : ℝ) :
    ‖state hu hm hΔ T‖ = 1 := by
  rw [state,norm_smul,norm_prepared hu hm hΔ hν hS ha hl hn,
    Complex.norm_real,Real.norm_eq_abs,abs_exp,← exp_add,neg_div,neg_add_cancel,exp_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere
end
