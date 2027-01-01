module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Topology.ContinuousMap.Compact

/-! Pointwise differentiation into continuous functions on a compact set.
Uniform control of the partial derivative follows from compactness. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Filter
open scoped Topology ContDiff

namespace Response

variable {E F Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {K : Type} [TopologicalSpace K] [CompactSpace K]

def turn : C(K,E →L[ℝ] F) →L[ℝ] E →L[ℝ] C(K,F) :=
  let h : C(K,E →L[ℝ] F) →ₗ[ℝ] E →ₗ[ℝ] C(K,F) :=
    LinearMap.mk₂ ℝ (fun f v => ⟨fun k => f k v,
      f.continuous.clm_apply continuous_const⟩)
      (fun _ _ _ => rfl) (fun _ _ _ => rfl)
      (fun f x y => ContinuousMap.ext fun k => map_add (f k) x y)
      (fun r f x => ContinuousMap.ext fun k => map_smul (f k) r x)
  by
    have hh (f : C(K,E →L[ℝ] F)) (v : E) : ‖h f v‖ ≤ 1 * ‖f‖ * ‖v‖ := by
      rw [one_mul]
      refine (ContinuousMap.norm_le (h f v) (mul_nonneg (norm_nonneg f) (norm_nonneg v))).mpr ?_
      intro k
      exact ((f k).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right (f.norm_coe_le_norm _) (norm_nonneg _))
    exact LinearMap.mkContinuous₂ (E := C(K,E →L[ℝ] F)) (F := E) (G := C(K,F))
      (σ₁₃ := RingHom.id ℝ) (σ₂₃ := RingHom.id ℝ) h 1 hh

theorem uniform {f : E → C(K,F)} {d : E → C(K,E →L[ℝ] F)}
    (hf : ∀ x k, HasFDerivAt (fun y => f y k) (d x k) x)
    (hd : Continuous d) (x : E) : HasFDerivAt f (turn (d x)) x := by
  rw [hasFDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨r,hr,hh⟩ := Metric.continuousAt_iff (f := d) (a := x) |>.mp hd.continuousAt ε hε
  filter_upwards [Metric.ball_mem_nhds x hr] with y hy
  refine (ContinuousMap.norm_le _ (mul_nonneg hε.le (norm_nonneg _))).mpr fun k => ?_
  refine (convex_ball x r).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (C := ε) (f := fun y => f y k) (f' := fun y => d y k) (φ := d x k)
    (fun z _ => (hf z k).hasFDerivWithinAt) ?_ (Metric.mem_ball_self hr) hy
  intro z hz
  have he := hh hz
  have he' := (dist_eq_norm (d z) (d x)).symm.le.trans he.le
  exact ((d z - d x).norm_coe_le_norm k).trans he'

end Response

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
end
