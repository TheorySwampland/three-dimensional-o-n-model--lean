module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Reflect.Positive
import MaximalCorrelation.Covariance

/-! Reflected Cauchy–Schwarz for local complex observables of two
independent replicas in either closed half-space. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Reflect

open NonGaussian
open QFTInfra.LatticeMaximalCorrelation (sq_le_of_quadratic)

variable {ν : State} {i : Fin 3} {k : ℤ} {F G : Pair → ℂ}

/-- The two observables can use different finite sets in the upper
half-space, including sites on a fixed plane. -/
theorem cauchy (hν : IsFreeBoundaryState betaChi ν)
    (hF : Local {x | k ≤ 2 * x i} F) (hG : Local {x | k ≤ 2 * x i} G) :
    form ν i k F G ^ 2 ≤ form ν i k F F * form ν i k G G := by
  apply sq_le_of_quadratic
  intro t
  have hf := hF.smul t
  have hg := hf.add hG
  have h := form_nonneg hν hg
  rw [form_add_left ν i k hf.continuous hG.continuous hg.continuous,
    form_add_right ν i k hf.continuous hf.continuous hG.continuous,
    form_add_right ν i k hG.continuous hf.continuous hG.continuous,
    form_smul_left, form_smul_left, form_smul_right, form_smul_right,
    form_symm hν i k G F] at h
  exact h.trans_eq (by ring)

/-- The same estimate with the two supports in the lower half-space. -/
theorem cauchy_below (hν : IsFreeBoundaryState betaChi ν)
    (hF : Local {x | 2 * x i ≤ k} F) (hG : Local {x | 2 * x i ≤ k} G) :
    form ν i k F G ^ 2 ≤ form ν i k F F * form ν i k G G := by
  have h := cauchy hν hG.mirror_above hF.mirror_above
  rwa [form_mirror, form_mirror, form_mirror, mul_comm] at h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Reflect
