module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Total.Future.Test.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sides
import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIPositiveTimeHilbertRealEdge
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Positivity

/-! A finite set of excluded times does not affect the independent-cutoff distributional limit. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet

open Critical Filter MeasureTheory QFTInfra.Foundation QFTInfra.WightmanAxiom
open Critical.Rotation (Plane)
open Recovery.Plane (future)
open SCV (translateSchwartz)
open scoped Topology

private theorem ae_time_avoids (S : Finset ℝ) : ∀ᵐ x : Point 2 ∂volume, x 0 ∉ S := by
  have h (a : ↥S) : ∀ᵐ x : Point 2 ∂volume, x 0 ≠ a.val := by
    rw [volume_pi]
    exact Measure.ae_eval_ne (fun _ : Fin 3 => (volume : Measure ℝ)) 0 a.val
  filter_upwards [ae_all_iff.mpr h] with x hx
  exact fun ha => hx ⟨x 0,ha⟩ rfl

theorem future_test_zero_complex {f : SchwartzMap (Point 2) ℂ}
    (hfc : HasCompactSupport ⇑f) (hf : tsupport ⇑f ⊆ future)
    (L : SchwartzMap (Point 2) ℂ →L[ℂ] ℂ) (S : Finset ℝ)
    (h : ∀ (k : ℕ) (a : ℝ), 0 < a → a ∉ S → ∀ y : Plane,
      Tendsto (fun n => L (JointField.complexify (independentSlab n k a y))) atTop (𝓝 0))
    (hb : ∀ k : ℕ, ∃ B : ℝ, ∀ (n : ℕ) (a : ℝ), 0 < a → a ∉ S → ∀ y : Plane,
      ‖L (JointField.complexify (independentSlab n k a y))‖ ≤ B) :
    L f = 0 := by
  let F (k n : ℕ) (x : Point 2) :=
    L (translateSchwartz (-x) (JointField.complexify (mixedKernel n k))) * f x
  have hlim (k : ℕ) : Tendsto (fun n => ∫ x, F k n x) atTop (𝓝 0) := by
    obtain ⟨B,hB⟩ := hb k
    have hf₀ : Integrable (⇑f) volume := f.continuous.integrable_of_hasCompactSupport hfc
    have hi : Tendsto (fun n => ∫ x, F k n x) atTop (𝓝 (∫ _ : Point 2, (0 : ℂ))) := by
      refine tendsto_integral_of_dominated_convergence (fun x => B * ‖f x‖) ?_
        (hf₀.norm.const_mul B) ?_ ?_
      · intro n
        have he := (OSReconstruction.continuous_translateSchwartz_unrestricted
          (JointField.complexify (mixedKernel n k))).comp continuous_neg
        exact ((L.continuous.comp he).mul f.continuous).aestronglyMeasurable
      · intro n
        filter_upwards [ae_time_avoids S] with x hx
        by_cases hz : f x = 0
        · simp [F,hz]
        have hp : 0 < x 0 := hf (subset_tsupport _ hz)
        dsimp only [F]
        rw [norm_mul,mixedKernel_translate]
        exact mul_le_mul_of_nonneg_right (hB n (x 0) hp hx _) (norm_nonneg _)
      · filter_upwards [ae_time_avoids S] with x hx
        by_cases hz : f x = 0
        · simp [F,hz]
        have hp : 0 < x 0 := hf (subset_tsupport _ hz)
        simpa only [F,mixedKernel_translate,zero_mul] using
          (h k (x 0) hp hx (Transfer.swap (Reading.event x).2)).mul_const (f x)
    simpa only [integral_zero] using hi
  have hsmall (k : ℕ) : ∃ n : ℕ, k ≤ n ∧ ‖∫ x, F k n x‖ < 1 / ((k : ℝ) + 1) := by
    have hr : 0 < (1 / ((k : ℝ) + 1)) := by positivity
    have ht := (hlim k).norm
    rw [norm_zero] at ht
    obtain ⟨n,hn⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds hr))
    exact ⟨max n k, le_max_right _ _, hn _ (le_max_left _ _)⟩
  choose N hN hsmallN using hsmall
  have hzero : Tendsto (fun k => ∫ x, F k (N k) x) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    exact squeeze_zero (fun _ => norm_nonneg _) (fun k => (hsmallN k).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have htest := (mixedIdentity N hN).tendsto_integral_apply_translate_test_mul f hfc L
  exact tendsto_nhds_unique htest hzero

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet
end
