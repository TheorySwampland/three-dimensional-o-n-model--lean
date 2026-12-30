module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.Conserve.Parts
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-! Difference quotients of matrix elements converge for two differentiable
vectors and a norm convergent family of operators. The same operator occurs
in both terms of each quotient. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.Conserve

open Filter MeasureTheory UniqueCFT.Geometry.Wedge
open Equator.Rigid.Special.Radial (Shift Clock arrow)
open scoped Topology InnerProductSpace ContDiff

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {R : ℝ × ℂ → Motion H} {x y : H}

private theorem eval_limit {B : ℝ → H →L[ℂ] H} {L : H →L[ℂ] H}
    (hB : Tendsto B (𝓝[>] 0) (𝓝 L)) {u : ℝ → H} (hu : Tendsto u (𝓝[>] 0) (𝓝 x)) :
    Tendsto (fun e => B e (u e)) (𝓝[>] 0) (𝓝 (L x)) := by
  have hc : Continuous (fun p : (H →L[ℂ] H) × H => p.1 p.2) := continuous_fst.clm_apply continuous_snd
  exact (hc.tendsto _).comp (hB.prodMk_nhds hu)

theorem slope_pair {c : ℝ} (hc : 0 < c)
    {B : ℝ → H →L[ℂ] H} {L : H →L[ℂ] H} (hB : Tendsto B (𝓝[>] 0) (𝓝 L))
    {u v : ℝ → H} (hu : DifferentiableAt ℝ u 0) (hv : DifferentiableAt ℝ v 0)
    {z : ℂ} (hz : HasDerivAt (fun t => ⟪u t,L (v t)⟫_ℂ) z 0) :
    Tendsto (fun e => (c*e)⁻¹ • (⟪u (c*e),B e (v (c*e))⟫_ℂ - ⟪u 0,B e (v 0)⟫_ℂ))
      (𝓝[>] (0:ℝ)) (𝓝 z) := by
  have hw : Tendsto (fun e => c*e) (𝓝[>] (0:ℝ)) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have h : Tendsto (fun e => e) (𝓝[>] (0:ℝ)) (𝓝 0) := nhdsWithin_le_nhds
      simpa only [mul_zero] using h.const_mul c
    filter_upwards [self_mem_nhdsWithin] with e he using (mul_pos hc he).ne'
  have hd := hu.hasDerivAt.inner ℂ
    ((L.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 hv.hasDerivAt)
  rw [hz.unique hd]
  have h₁ := (hasDerivAt_iff_tendsto_slope.mp hu.hasDerivAt).comp hw
  have h₂ := (hasDerivAt_iff_tendsto_slope.mp hv.hasDerivAt).comp hw
  have h₃ := hu.continuousAt.tendsto.comp (hw.mono_right nhdsWithin_le_nhds)
  refine ((h₃.inner (𝕜 := ℂ) (eval_limit hB h₂)).add
    (h₁.inner (𝕜 := ℂ) (eval_limit hB (tendsto_const_nhds (x := v 0))))).congr fun e => ?_
  simp only [Function.comp_apply,slope_def_module,sub_zero,ContinuousLinearMap.map_smul_of_tower,
    map_sub,inner_smul_right_eq_smul,inner_smul_left_eq_smul,inner_sub_right,inner_sub_left,
    ← smul_add,sub_add_sub_cancel]

theorem along (hx : Regular R x) (hy : Regular R y) (B : H →L[ℂ] H) (k : Fin 3) :
    HasDerivAt (fun s : ℝ => coefficient R B x y (s • arrow k))
      (fderiv ℝ (coefficient R B x y) 0 (arrow k)) 0 := by
  have hd : HasDerivAt (fun s : ℝ => s • arrow k) (arrow k) 0 := by
    simpa only [one_smul] using (hasDerivAt_id' (0:ℝ)).smul_const (arrow k)
  have h := ((coefficient_smooth hx hy B).differentiable (by simp)
    ((0:ℝ) • arrow k)).hasFDerivAt.comp_hasDerivAt 0 hd
  rw [zero_smul] at h
  exact h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.Conserve
end
