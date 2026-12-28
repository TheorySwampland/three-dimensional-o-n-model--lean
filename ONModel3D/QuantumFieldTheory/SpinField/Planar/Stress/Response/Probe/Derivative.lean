module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Probe.Read

/-! Physical differentiation of a moving magnetic probe. Only the smooth
window depends on its position, while the spin configuration is fixed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Probe

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation
open OrderedPhase.Wick (axisDerivative exists_test_lipschitz_bound)
open StatisticalMechanics.Stiffness.Joint (compact_axisDerivative)
open scoped Topology ContDiff
open Metric


variable {g : RealTest}

theorem sample_derivative (z : Spacing → Spacing) (b : Spacing)
    (hg : HasCompactSupport ⇑g) (σ : SpinConfiguration 2) (y : Point 2) (i : Fin 3) :
    fderiv ℝ (fun x => sample z b g x σ) y (Pi.single i 1) =
      -sample z b (axisDerivative i g) y σ := by
  classical
  obtain ⟨s, hs⟩ := exists_sites b hg (isCompact_closedBall y 1)
  obtain ⟨t, ht⟩ := exists_sites b (compact_axisDerivative i hg) (isCompact_singleton (x := y))
  let X (a : Site) := (z b).val * (σ a).val 0
  let F (a : Site) (x : Point 2) := b.val ^ 3 * (g (position b a - x) * X a)
  let G (a : Site) (x : Point 2) := g (position b a - x)
  have hd (a : Site) : DifferentiableAt ℝ (G a) y :=
    g.differentiableAt.comp y (differentiableAt_const _ |>.sub differentiableAt_id)
  have he : (fun x => sample z b g x σ) =ᶠ[𝓝 y] fun x => ∑ a ∈ s ∪ t, F a x := by
    filter_upwards [closedBall_mem_nhds y one_pos] with x hx
    exact sample_eq z b (s ∪ t) x (fun a ha =>
      hs a (fun h => ha (Finset.mem_union_left _ h)) x hx) σ
  have hu := HasFDerivAt.fun_sum (u := s ∪ t) (A := F)
    fun a _ => ((hd a).hasFDerivAt.mul_const (X a)).const_mul (b.val ^ 3)
  rw [he.fderiv_eq, hu.fderiv,
    sample_eq z b (s ∪ t) y (fun a ha =>
      ht a (fun h => ha (Finset.mem_union_right _ h)) y rfl) σ,
    ← Finset.sum_neg_distrib, sum_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [smul_apply, smul_eq_mul, G, center_derivative, X]
  ring

theorem signal_derivative (z : Spacing → Spacing) (b : Spacing) (h : ℝ)
    (σ : SpinConfiguration 2) (y : Point 2) (i : Fin 3) :
    fderiv ℝ (fun x => signal z b h x σ) y (Pi.single i 1) =
      speed z b h i y σ :=
  sample_derivative z b (compact_profile _ _) σ y i

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Probe
end
