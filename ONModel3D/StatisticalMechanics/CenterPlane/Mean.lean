module

public import ONModel3D.StatisticalMechanics.CenterPlane.Probe
import ONModel3D.StatisticalMechanics.PhaseDiagram.Orthogonal
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The two spherical averages in center-plane/short.md, lines 34–42.
Reflection in the axis of the integration kernel cancels the perpendicular
part of the inserted linear coordinate. The identities hold in every degree. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.CenterPlane

open MeasureTheory PhaseDiagram
open scoped InnerProductSpace

variable {N : ℕ+} {x : Spin N} {L : C(Spin N, ℝ) →L[ℝ] ℝ}

private theorem integral_inner_pow (x y : Spin N) (k : ℕ) :
    (∫ u : Spin N, ⟪u.val, y.val⟫_ℝ ^ k ∂sphereLaw N) =
      ∫ u : Spin N, ⟪u.val, x.val⟫_ℝ ^ k ∂sphereLaw N := by
  let U := (ℝ ∙ (x.val - y.val))ᗮ.reflection
  have hu : U x.val = y.val :=
    Submodule.reflection_sub ((norm_eq_of_mem_sphere x).trans (norm_eq_of_mem_sphere y).symm)
  rw [← (rotateSpin_measurePreserving U).integral_comp (rotateSpin U).measurableEmbedding
    (fun u : Spin N => ⟪u.val, y.val⟫_ℝ ^ k)]
  apply integral_congr_ae
  filter_upwards with u
  change ⟪U u.val, y.val⟫_ℝ ^ k = _
  rw [← hu, U.inner_map_map]

private theorem integral_inner_mul_pow (x y : Spin N) (k : ℕ) :
    (∫ u : Spin N, ⟪x.val, u.val⟫_ℝ * ⟪u.val, y.val⟫_ℝ ^ k ∂sphereLaw N) =
      ⟪x.val, y.val⟫_ℝ * ∫ u : Spin N, ⟪u.val, y.val⟫_ℝ ^ (k+1) ∂sphereLaw N := by
  let U := (ℝ ∙ y.val).reflection
  let F (u : Spin N) := ⟪x.val, u.val⟫_ℝ * ⟪u.val, y.val⟫_ℝ ^ k
  have hc : Continuous F := (probe x.val).continuous.mul
    ((continuous_subtypeVal.inner (𝕜 := ℝ) continuous_const).pow k)
  have hu : U y.val = y.val :=
    Submodule.reflection_mem_subspace_eq_self (Submodule.mem_span_singleton_self y.val)
  have he (u : Spin N) : F (rotateSpin U u) + F u =
      (2 * ⟪x.val, y.val⟫_ℝ) * ⟪u.val, y.val⟫_ℝ ^ (k+1) := by
    have hy : ⟪U u.val, y.val⟫_ℝ = ⟪u.val, y.val⟫_ℝ :=
      (congrArg (fun w => ⟪U u.val, w⟫_ℝ) hu).symm.trans (U.inner_map_map _ _)
    change ⟪x.val, U u.val⟫_ℝ * ⟪U u.val, y.val⟫_ℝ ^ k + F u = _
    rw [hy, Submodule.reflection_singleton_apply, norm_eq_of_mem_sphere,
      RCLike.ofReal_one, one_pow, div_one, two_nsmul, inner_sub_right, inner_add_right,
      real_inner_smul_right, real_inner_comm u.val y.val, pow_succ]
    unfold F
    ring
  have hav : (∫ u, F (rotateSpin U u) + F u ∂sphereLaw N) =
      (2 * ⟪x.val, y.val⟫_ℝ) * ∫ u : Spin N, ⟪u.val, y.val⟫_ℝ ^ (k+1) ∂sphereLaw N := by
    simp_rw [he]
    exact integral_const_mul _ _
  rw [integral_add (f := fun u => F (rotateSpin U u))
      ((hc.comp (rotateSpin U).continuous).integrable_of_hasCompactSupport
      (.of_compactSpace _)) (hc.integrable_of_hasCompactSupport (.of_compactSpace _)),
    (rotateSpin_measurePreserving U).integral_comp (rotateSpin U).measurableEmbedding F] at hav
  unfold F at hav
  linarith only [hav]

theorem integral_moment_zero (h : L 1 = 0) (k : ℕ) :
    (∫ u : Spin N, moment L k u.val ∂sphereLaw N) = 0 := by
  obtain ⟨a⟩ := nonempty_of_isProbabilityMeasure (sphereLaw N)
  have hi : Integrable (fun u : Spin N => probe u.val ^ k) (sphereLaw N) :=
    (((continuous_probe N).comp continuous_subtypeVal).pow k).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have he : (∫ u : Spin N, probe u.val ^ k ∂sphereLaw N) =
      (∫ u : Spin N, ⟪u.val, a.val⟫_ℝ ^ k ∂sphereLaw N) • (1 : C(Spin N, ℝ)) := by
    ext y
    rw [ContinuousMap.integral_apply hi]
    simp only [ContinuousMap.pow_apply, probe_apply, ContinuousMap.smul_apply, smul_eq_mul,
      ContinuousMap.one_apply, mul_one]
    exact integral_inner_pow a y k
  exact (L.integral_comp_comm hi).trans (by rw [he, map_smul, h, smul_zero])

theorem integral_inner_moment_zero (h : L (probe x.val) = 0) (k : ℕ) :
    (∫ u : Spin N, ⟪x.val, u.val⟫_ℝ * moment L k u.val ∂sphereLaw N) = 0 := by
  have hi : Integrable (fun u : Spin N => ⟪x.val, u.val⟫_ℝ • (probe u.val ^ k))
      (sphereLaw N) :=
    ((probe x.val).continuous.smul
      (((continuous_probe N).comp continuous_subtypeVal).pow k)).integrable_of_hasCompactSupport
        (.of_compactSpace _)
  have he : (∫ u : Spin N, ⟪x.val, u.val⟫_ℝ • (probe u.val ^ k) ∂sphereLaw N) =
      (∫ u : Spin N, ⟪u.val, x.val⟫_ℝ ^ (k+1) ∂sphereLaw N) • probe x.val := by
    ext y
    rw [ContinuousMap.integral_apply hi]
    simp only [ContinuousMap.smul_apply, smul_eq_mul, ContinuousMap.pow_apply, probe_apply]
    rw [integral_inner_mul_pow, integral_inner_pow x y, mul_comm]
  have hl := L.integral_comp_comm hi
  rw [he, map_smul, h, smul_zero] at hl
  simpa only [map_smul, smul_eq_mul, moment] using hl

end QFTModel.ONModel3D.StatisticalMechanics.CenterPlane
end
