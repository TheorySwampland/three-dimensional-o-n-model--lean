module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Probe.Pressure.Line
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Differentiating a normalized longitudinal reading gives the
covariance under the same finite compact tilt. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Probe

open Critical Filter MeasureTheory

variable {Q : FieldLaw 2} {q f g : RealTest}

def covariance (Q : FieldLaw 2) (q f g : RealTest) : ℝ :=
  (∫ ω, field f ω * field g ω * Real.exp (field q ω) ∂Q.toMeasure) / partition Q q -
    mean Q q f * mean Q q g

theorem covariance_comm (Q : FieldLaw 2) (q f g : RealTest) :
    covariance Q q f g = covariance Q q g f := by
  simp only [covariance,mul_comm (field f _) (field g _),mul_comm (mean Q q f) (mean Q q g)]

private theorem square_integrable (hr : FirstZero.RegularLaw Q) (g : RealTest) (k : ℕ) :
    Integrable (fun ω => (field g ω)^k) Q.toMeasure :=
  Stress.Shear.Net.Law.integrable_power hr.products (componentTest 0 g) k

private theorem mixed_square_integrable (hr : FirstZero.RegularLaw Q) (f g : RealTest) :
    Integrable (fun ω => (field f ω * field g ω)^2) Q.toMeasure := by
  have h := (square_integrable hr f 4).add (square_integrable hr g 4)
  refine h.mono_nonneg (((continuous_field f).mul (continuous_field g)).pow 2).aestronglyMeasurable
    (.of_forall fun _ => sq_nonneg _) (.of_forall fun ω => ?_)
  change (field f ω * field g ω)^2 ≤ (field f ω)^4 + (field g ω)^4
  rw [mul_pow]
  nlinarith only [sq_nonneg ((field f ω)^2-(field g ω)^2),sq_nonneg ((field f ω)^2),
    sq_nonneg ((field g ω)^2)]

theorem mean_deriv_compact (hr : FirstZero.RegularLaw Q)
    (hq : HasCompactSupport ⇑q) (hf : HasCompactSupport ⇑f) (t : ℝ) :
    HasDerivAt (fun s : ℝ => mean Q (q+s • f) g) (covariance Q (q+t • f) f g) t := by
  have hp : HasCompactSupport ⇑(q+t • f) := hq.add hf.smul_left
  have hZ := (partition_pos_compact hr hp).ne'
  have hnum := affine_integral_deriv hr hq hf (continuous_field g)
    (square_integrable hr g 2) (mixed_square_integrable hr g f) t
  have hder := hnum.div (partition_deriv_compact hr hq hf t) hZ
  refine hder.congr_deriv ?_
  simp only [covariance,mean,mul_comm (field f _) (field g _)]
  field_simp [hZ]

theorem mean_deriv (hr : FirstZero.RegularLaw Q) (hq : Collision.Window q)
    (hf : Collision.Window f) (_hg : Collision.Window g) (t : ℝ) :
    HasDerivAt (fun s : ℝ => mean Q (q+s • f) g) (covariance Q (q+t • f) f g) t :=
  mean_deriv_compact hr hq.1 hf.1 t

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Probe
end
