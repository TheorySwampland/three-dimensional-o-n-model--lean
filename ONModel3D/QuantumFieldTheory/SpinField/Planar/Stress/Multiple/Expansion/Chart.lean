module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Derivative

/-! Recovering the physical center derivatives from a fixed chart and
a continuous linear functional. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion

open Critical QFTInfra.Foundation QFTInfra.CFT
open Filter Insertion.Radial
open scoped Topology ContDiff RealInnerProductSpace NNReal

variable {H E : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {x : Point 2} {q : ℝ}
    {u : Point 2 → H} {v : Point 2 → E}

private theorem chart_step (T : H →L[ℝ] E) (hu : ContDiffAt ℝ ∞ u 0)
    (h : v =ᶠ[𝓝 x] fun z => T (u (q • (z - x)))) (i : Fin 3) :
    (fun z => fderiv ℝ v z (axis i)) =ᶠ[𝓝 x]
      (fun z => (q • T) (fderiv ℝ u (q • (z - x)) (axis i))) := by
  have hs : ContDiff ℝ ∞ (fun z : Point 2 => q • (z - x)) := by fun_prop
  have ht := hs.continuous.tendsto x
  rw [sub_self, smul_zero] at ht
  filter_upwards [h.eventuallyEq_nhds, ht.eventually
    ((hu.of_le (m := 1) (by simp)).eventually (by simp))] with z h₁ h₂
  have hd := h₂.differentiableAt one_ne_zero
  have hv : DifferentiableAt ℝ v z := by
    refine DifferentiableAt.congr_of_eventuallyEq ?_ h₁
    exact T.differentiableAt.comp z (hd.comp z (hs.differentiable (by simp) z))
  have hr := T.hasFDerivAt.comp_hasDerivAt 0 (through hd (q • axis i))
  have he := (through hv (axis i)).unique (hr.congr_of_eventuallyEq (by
    have hp : Tendsto (fun s : ℝ => z + s • axis i) (𝓝 0) (𝓝 z) := by
      simpa only [zero_smul, add_zero] using (ray_deriv z (axis i)).continuousAt.tendsto
    filter_upwards [hp.eventually h₁] with s h₃
    simpa only [add_sub_right_comm z (s • axis i) x, smul_add, smul_comm q s,
      Function.comp_apply] using h₃))
  rw [map_smul, map_smul] at he
  exact he

theorem chart_jet_eventually (T : H →L[ℝ] E) (hu : ContDiffAt ℝ ∞ u 0)
    (h : v =ᶠ[𝓝 x] fun z => T (u (q • (z - x)))) (I : List (Fin 3)) :
    jet I v =ᶠ[𝓝 x] fun z => ((q ^ I.length) • T) (jet I u (q • (z - x))) := by
  induction I with
  | nil => simpa only [jet_nil, List.length_nil, pow_zero, one_smul] using h
  | cons i I ih =>
    simpa only [jet_cons, List.length_cons, pow_succ', mul_smul] using
      chart_step _ (jet_smooth I hu) ih i

theorem chart_jet (T : H →L[ℝ] E) (hu : ContDiffAt ℝ ∞ u 0)
    (h : v =ᶠ[𝓝 x] fun z => T (u (q • (z - x)))) (I : List (Fin 3)) :
    jet I v x = q ^ I.length • T (jet I u 0) := by
  simpa only [sub_self, smul_zero, smul_apply] using
    (chart_jet_eventually T hu h I).eq_of_nhds

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion
end
