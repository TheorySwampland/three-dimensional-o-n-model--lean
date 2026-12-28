module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Chain.Posterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Derivative

/-!
# The first three cumulants as forms on continuous scores

All coordinates and derivatives of a fixed finite table are bounded
on the compact configuration space. The resulting linear forms are
used only at a fixed report.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain

open QFTInfra.Foundation Matrix

open MeasureTheory
namespace Variation

variable {I Ω : Type*} [Fintype I] [TopologicalSpace Ω]

def covariance (E : C(Ω, ℝ) →ₗ[ℝ] ℝ) :
    C(Ω, ℝ) →ₗ[ℝ] C(Ω, ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun X Y => E (X * Y) - E X * E Y)
    (by intros; simp only [add_mul, map_add]; ring)
    (by intros; simp only [smul_mul_assoc, map_smul, smul_eq_mul]; ring)
    (by intros; simp only [mul_add, map_add]; ring)
    (by intros; simp only [mul_smul_comm, map_smul, smul_eq_mul]; ring)

theorem covariance_comm (E : C(Ω, ℝ) →ₗ[ℝ] ℝ) (X Y : C(Ω, ℝ)) :
    covariance E X Y = covariance E Y X := by
  change E (X * Y) - E X * E Y = E (Y * X) - E Y * E X
  rw [mul_comm X Y, mul_comm (E X)]

def third (E : C(Ω, ℝ) →ₗ[ℝ] ℝ) (X Y : C(Ω, ℝ)) : C(Ω, ℝ) →ₗ[ℝ] ℝ where
  toFun Z := E (X * Y * Z) - E (X * Y) * E Z - E (X * Z) * E Y -
    E (Y * Z) * E X + 2 * E X * E Y * E Z
  map_add' := by intros; simp only [mul_add, map_add]; ring
  map_smul' := by intros; simp only [mul_smul_comm, map_smul, smul_eq_mul, RingHom.id_apply]; ring

theorem third_apply (E : C(Ω, ℝ) →ₗ[ℝ] ℝ) (X Y Z : C(Ω, ℝ)) :
    third E X Y Z = E (X * Y * Z) - E (X * Y) * E Z -
      E (X * Z) * E Y - E (Y * Z) * E X + 2 * E X * E Y * E Z := rfl

def cumulant (E : C(Ω, ℝ) →ₗ[ℝ] ℝ) :
    C(Ω, ℝ) →ₗ[ℝ] C(Ω, ℝ) →ₗ[ℝ] C(Ω, ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (third E)
    (by intros; ext Z; simp only [third_apply, LinearMap.add_apply, add_mul, map_add]; ring)
    (by intros; ext Z; simp only [third_apply, LinearMap.smul_apply, smul_mul_assoc, map_smul,
      smul_eq_mul]; ring)
    (by intros; ext Z; simp only [third_apply, LinearMap.add_apply, mul_add, add_mul, map_add]; ring)
    (by intros; ext Z; simp only [third_apply, LinearMap.smul_apply, mul_smul_comm, smul_mul_assoc,
      map_smul, smul_eq_mul]; ring)

variable [CompactSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]

private theorem integrable_weight (ν : ProbabilityMeasure Ω) {S : I → Ω → ℝ}
    (hS : ∀ k, Continuous (S k)) (y : I → ℝ) (X : C(Ω, ℝ)) :
    Integrable (fun ω => X ω * Posterior.likelihood S y ω) ν.toMeasure := by
  have hc : Continuous (Posterior.likelihood S y) := by
    unfold Posterior.likelihood
    fun_prop
  exact (X.continuous.mul hc).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

def mean (ν : ProbabilityMeasure Ω) {S : I → Ω → ℝ}
    (hS : ∀ k, Continuous (S k)) (y : I → ℝ) : C(Ω, ℝ) →ₗ[ℝ] ℝ where
  toFun X := Posterior.posterior ν S y X
  map_add' X Y := by
    simp only [Posterior.posterior, ContinuousMap.add_apply, add_mul,
      integral_add (integrable_weight ν hS y X) (integrable_weight ν hS y Y), add_div]
  map_smul' c X := by
    simp only [Posterior.posterior, ContinuousMap.smul_apply, smul_eq_mul, mul_assoc,
      integral_const_mul, RingHom.id_apply, mul_div_assoc]

end Variation

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain
end
