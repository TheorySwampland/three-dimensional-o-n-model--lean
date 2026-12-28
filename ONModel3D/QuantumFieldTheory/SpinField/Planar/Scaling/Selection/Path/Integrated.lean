module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Variation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Row
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Tactic.Ring

/-! A comparison row for a control of integrable speed. The stationary
solution starts at the actual base value and satisfies its integral
equation at every point of the parameter interval. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Row

open Filter Set MeasureTheory

variable {E T : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup T] [NormedSpace ℝ T]
    {a : Row E T} {v v' : ℝ → E}

structure Integrated (a : Row E T) (v' : ℝ → E) : Prop where
  smooth : ContDiff ℝ 1 a.actual
  integrable : IntervalIntegrable (fun u => a.fixed u (v' u)) volume 0 1
  solution : ∀ t ∈ Icc (0 : ℝ) 1,
    a.reference t = a.actual 0 + ∫ u in (0 : ℝ)..t, a.fixed u (v' u)

namespace Integrated

theorem ac (h : a.Integrated v') (hv : Travel v v') :
    AbsolutelyContinuousOnInterval (a.actual ∘ v) 0 1 := by
  obtain ⟨K, hK⟩ := h.smooth.locallyLipschitz.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_uIcc.image_of_continuousOn hv.ac.continuousOn)
  exact hK.comp_absolutelyContinuousOnInterval (mapsTo_image _ _) hv.ac

theorem continuous_reference (h : a.Integrated v') :
    ContinuousOn a.reference (Icc 0 1) := by
  have hc := intervalIntegral.continuousOn_primitive_interval' h.integrable left_mem_uIcc
  rw [uIcc_of_le zero_le_one] at hc
  exact (continuousOn_const.add hc).congr h.solution

theorem continuous (h : a.Integrated v') (hv : Travel v v') :
    ContinuousOn (a.gap v) (Icc 0 1) :=
  ((h.smooth.continuous.comp_continuousOn hv.continuous).sub h.continuous_reference).norm

/-- An integral error independent of the table weight, followed by the
feedback of the preceding weight. -/
theorem compare [CompleteSpace T] (h : a.Integrated v') (hv : Travel v v')
    {D H : ℝ → ℝ} {K : ℝ} (hD : ContinuousOn D (Icc 0 1)) (hH : ContinuousOn H (Icc 0 1))
    (ha : ∀ t ∈ Icc (0 : ℝ) 1, a.defect v t ≤ D t)
    (hk : ∀ t ∈ Icc (0 : ℝ) 1, ‖a.field t - a.fixed t‖ ≤ K * H t)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    a.gap v t ≤ (∫ u in (0 : ℝ)..1, ‖v' u‖ * D u) +
      K * (∫ u in (0 : ℝ)..t, ‖v' u‖ * H u) := by
  have hu : uIcc (0 : ℝ) 1 = Icc (0 : ℝ) 1 := uIcc_of_le zero_le_one
  have hi := hv.integrable.norm.mul_continuousOn (hu.symm ▸ hD)
  have hi' := (hv.integrable.norm.mul_continuousOn (hu.symm ▸ hH)).const_mul K
  have he := norm_sub_integral_le (f' := fun u => fderiv ℝ a.actual (v u) (v' u))
    (h.ac hv) h.integrable (hi.add hi') (by
      filter_upwards [hv.velocity] with u hu' hu''
      refine ⟨((h.smooth.differentiable one_ne_zero (v u)).hasFDerivAt.comp_hasDerivAt u
        (hu' hu'')), ?_⟩
      have hb := (norm_sub_le_norm_sub_add_norm_sub (fderiv ℝ a.actual (v u))
        (a.field u) (a.fixed u)).trans (add_le_add (ha u hu'') (hk u hu''))
      rw [← sub_apply]
      exact ((fderiv ℝ a.actual (v u) - a.fixed u).le_of_opNorm_le_of_le
        hb le_rfl).trans_eq (by ring)) ht
  have hs : uIcc 0 t ⊆ uIcc (0 : ℝ) 1 := by
    rw [uIcc_of_le ht.1, hu]
    exact Icc_subset_Icc le_rfl ht.2
  rw [Function.comp_apply, Function.comp_apply, hv.start,
    intervalIntegral.integral_add (hi.mono_set hs) (hi'.mono_set hs),
    intervalIntegral.integral_const_mul] at he
  rw [gap, h.solution t ht, ← sub_sub]
  refine he.trans (add_le_add_left (intervalIntegral.integral_mono_interval
    le_rfl ht.1 ht.2 ?_ hi) _)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hm
  exact mul_nonneg (norm_nonneg _) ((norm_nonneg _).trans (ha u (Ioc_subset_Icc_self hm)))

end Integrated
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Row
