module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Probe.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Parts

/-! Integrating the position of an external probe reproduces the
cell-averaged smoothed magnetic window. Translating that position
differentiates the test with a minus sign. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Probe

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation
open OrderedPhase.Wick (axisDerivative exists_test_lipschitz_bound)
open StatisticalMechanics.Stiffness.Joint (compact_axisDerivative)
open scoped Topology ContDiff


variable {h : ℝ} {f : RealTest}

theorem integrate_profile (b : Spacing) (hh : 0 < h) (hf : HasCompactSupport ⇑f)
    (x : Point 2) :
    (∫ y, profile b h (x-y) * f y) = Smoothing.sampled b f hf h x := by
  let F (y t : Point 2) := window h (x - y + b.val • t) * f y
  have hc : Continuous F.uncurry :=
    ((window h).continuous.comp (show Continuous (fun p : Point 2 × Point 2 =>
      x - p.1 + b.val • p.2) by fun_prop)).mul (f.continuous.comp continuous_fst)
  have hi : Integrable F.uncurry
      ((volume.restrict (tsupport ⇑f)).prod (volume.restrict Cell.cube)) := by
    rw [Measure.prod_restrict]
    exact hc.continuousOn.integrableOn_compact (hf.isCompact.prod Cell.compact_cube)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := tsupport ⇑f)
    (fun _ hy => mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport hy))]
  calc
    _ = ∫ y in tsupport ⇑f, ∫ t in Cell.cube, F y t := by
      simp only [F, integral_mul_const]
      rfl
    _ = ∫ t in Cell.cube, ∫ y in tsupport ⇑f, F y t := integral_integral_swap hi
    _ = ∫ t in Cell.cube, Smoothing.convolve f h (x + b.val • t) := by
      apply integral_congr_ae
      filter_upwards with t
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun _ hy => mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport hy)),
        ← integrate_window hh]
      apply integral_congr_ae
      filter_upwards with y
      unfold F
      rw [sub_add_eq_add_sub]
    _ = _ := rfl

theorem center_derivative (f : RealTest) (x y : Point 2) (i : Fin 3) :
    fderiv ℝ (fun t => f (x-t)) y (Pi.single i 1) = -axisDerivative i f (x-y) := by
  have ht := f.differentiableAt.hasFDerivAt.comp y
    ((hasFDerivAt_id (𝕜 := ℝ) y).const_sub x)
  rw [show fderiv ℝ (fun t => f (x-t)) y = _ from ht.fderiv]
  simp only [ContinuousLinearMap.comp_apply, neg_apply,
    ContinuousLinearMap.id_apply, map_neg]
  rfl

theorem integrate_axis (b : Spacing) (hh : 0 < h) (hf : HasCompactSupport ⇑f)
    (x : Point 2) (i : Fin 3) :
    (∫ y, axisDerivative i (profile b h) (x-y) * f y) =
      Smoothing.sampled b (axisDerivative i f) (compact_axisDerivative i hf) h x := by
  have hg : ContDiff ℝ ∞ (fun y => profile b h (x-y)) :=
    ((profile b h).smooth _).comp (by fun_prop)
  have ht := transpose_derivative (Pi.single i 1) (f.smooth _) hf (fun _ _ => hg.contDiffAt)
  simp only [center_derivative, neg_mul, integral_neg, neg_neg] at ht
  exact ht.symm.trans (integrate_profile b hh (compact_axisDerivative i hf) x)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Probe
end
