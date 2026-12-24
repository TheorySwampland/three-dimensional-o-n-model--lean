module

public import ONModel3D.StatisticalMechanics.Stiffness.Generator.Linear
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Orthogonal

/-! A global rotation of the state conjugates the generators and rotates the
axis of the spin spectrum. The stiffness and the spin amplitude are unchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness

open Filter MeasureTheory PhaseDiagram
open scoped InnerProductSpace Topology

variable {N : ℕ+} {β r A : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {T S : SpinSpace N →L[ℝ] SpinSpace N} (U : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N)

/-- The generator `U T U⁻¹`. -/
def conjugate (U : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N) (T : SpinSpace N →L[ℝ] SpinSpace N) :
    SpinSpace N →L[ℝ] SpinSpace N :=
  (U.toContinuousLinearEquiv : SpinSpace N →L[ℝ] SpinSpace N).comp
    (T.comp (U.symm.toContinuousLinearEquiv : SpinSpace N →L[ℝ] SpinSpace N))

namespace Generator

@[simp] theorem conjugate_apply (v : SpinSpace N) : conjugate U T v = U (T (U.symm v)) := rfl

theorem conjugate_symm (T : SpinSpace N →L[ℝ] SpinSpace N) :
    conjugate U (conjugate U.symm T) = T := by
  ext1 v
  simp

theorem conjugate_skew (h : T.adjoint = -T) : (conjugate U T).adjoint = -conjugate U T := by
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro u v
  have ht (a b : SpinSpace N) : ⟪T a, b⟫_ℝ = -⟪a, T b⟫_ℝ := by
    rw [← ContinuousLinearMap.adjoint_inner_right, h, neg_apply, inner_neg_right]
  rw [neg_apply, inner_neg_left, conjugate_apply, conjugate_apply, ← U.symm.inner_map_map,
    U.symm_apply_apply, ht, neg_neg, ← U.inner_map_map, U.apply_symm_apply]

theorem conjugate_planeRotation (e f : Spin N) :
    conjugate U (planeRotation e f) = planeRotation (rotateSpin U e) (rotateSpin U f) := by
  ext1 v
  have h (a : Spin N) : ⟪(rotateSpin U a).val, v⟫_ℝ = ⟪a.val, U.symm v⟫_ℝ := by
    rw [← U.symm.inner_map_map]
    exact congrArg (⟪·, U.symm v⟫_ℝ) (U.symm_apply_apply a.val)
  simp only [conjugate_apply, planeRotation, sub_apply, ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply, map_sub, map_smul, h]
  rfl

theorem integral_rotate {F : SpinConfiguration N → ℝ} (hF : Continuous F) :
    (∫ σ, F σ ∂(rotateLaw U ν).toMeasure) = ∫ σ, F (rotateConfig U σ) ∂ν.toMeasure := by
  rw [rotateLaw, ProbabilityMeasure.toMeasure_map,
    integral_map (rotateConfig U).measurable.aemeasurable hF.aestronglyMeasurable]

theorem rotate_site (σ : SpinConfiguration N) (x : Site) :
    (rotateConfig U σ x).val = U (σ x).val := rfl

theorem density_rotate (i j : Fin 3) (x : Site) (σ : SpinConfiguration N) :
    density β (conjugate U T) (conjugate U S) i j x (rotateConfig U σ) =
      density β T S i j x σ := by
  simp only [density, current, rotate_site, conjugate_apply, U.symm_apply_apply, U.inner_map_map]

theorem twist_rotate (i j : Fin 3) (x : Site) :
    twist β (rotateLaw U ν) (conjugate U T) (conjugate U S) i j x = twist β ν T S i j x := by
  rw [twist_eq_integral, twist_eq_integral, integral_rotate U continuous_density]
  simp only [density_rotate]

theorem spinKernel_rotate (u v : SpinSpace N) (x : Site) :
    spinKernel (rotateLaw U ν) (U u) (U v) x = spinKernel ν u v x := by
  unfold spinKernel
  have h : Continuous fun σ : SpinConfiguration N =>
      ⟪U u, (σ 0).val - magnetization (rotateLaw U ν)⟫_ℝ *
        ⟪U v, (σ x).val - magnetization (rotateLaw U ν)⟫_ℝ :=
    (continuous_const.inner ((continuous_site 0).sub continuous_const)).mul
      (continuous_const.inner ((continuous_site x).sub continuous_const))
  rw [integral_rotate U h]
  simp only [magnetization_rotate, rotate_site, ← map_sub, U.inner_map_map]

end Generator

open Generator

/-- The response coefficient is covariant under a global rotation of the state. -/
theorem response_rotate :
    HasResponse β ν T S r ↔
      HasResponse β (rotateLaw U ν) (conjugate U T) (conjugate U S) r :=
  response_congr fun i j x => (twist_rotate U i j x).symm

/-- The spin amplitude is covariant, with the axis rotated along with the state. -/
theorem amplitude_rotate {e : Spin N} :
    HasSpinAmplitude ν e A ↔ HasSpinAmplitude (rotateLaw U ν) (rotateSpin U e) A := by
  have hk (u v) : (fun x => ∫ σ, ⟪U u, (σ 0).val - magnetization (rotateLaw U ν)⟫_ℝ *
      ⟪U v, (σ x).val - magnetization (rotateLaw U ν)⟫_ℝ ∂(rotateLaw U ν).toMeasure) =
      fun x => ∫ σ, ⟪u, (σ 0).val - magnetization ν⟫_ℝ *
        ⟪v, (σ x).val - magnetization ν⟫_ℝ ∂ν.toMeasure :=
    funext (spinKernel_rotate U u v)
  have hl (u) : ⟪U u, (rotateSpin U e).val⟫_ℝ = ⟪u, e.val⟫_ℝ := U.inner_map_map u e.val
  have hr (v) : ⟪(rotateSpin U e).val, U v⟫_ℝ = ⟪e.val, v⟫_ℝ := U.inner_map_map e.val v
  unfold HasSpinAmplitude
  refine Iff.trans ?_ U.surjective.forall₂.symm
  simp only [hk, hl, hr, U.inner_map_map]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness
end
