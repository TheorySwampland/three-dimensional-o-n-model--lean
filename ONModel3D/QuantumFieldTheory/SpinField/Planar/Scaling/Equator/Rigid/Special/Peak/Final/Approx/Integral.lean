module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Approx.Bound
import Mathlib.Tactic.Linarith

/-! Compact support of the integrated readings and the
renormalized change of variables at a fixed point. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final

open Filter MeasureTheory Real Set Metric
open Source.Motion
open Equator.Quiet.Profile.Insertion (kernel)
open QFTInfra.Foundation (Point)
open scoped Topology

namespace Approx

variable {A C h : ℝ} {F : Point 2 → Point 2 → ℝ} {b : Point 2 → ℝ}
    {q : Point 2 → Point 2} {y z p : Point 2}

namespace Data

variable (d : Data A h F b q)
include d

theorem continuous_sample : Continuous (Function.uncurry (sample F b q h)) := by
  have hr : Continuous (fun v : Point 2 × Point 2 => (h*b v.1)⁻¹) :=
    (continuous_const.mul (d.width.comp continuous_fst)).inv₀
      fun v => (mul_pos d.positive (d.regular v.1)).ne'
  have hg := (d.motion.comp continuous_fst).prodMk
    (hr.smul (continuous_snd.sub continuous_fst))
  refine ((hr.pow 3).mul ?_).mul d.continuous
  rw [continuous_iff_continuousAt]
  intro v
  exact ContinuousAt.comp (f := fun v : Point 2 × Point 2 => (q v.1,(h*b v.1)⁻¹ • (v.2-v.1)))
    (g := Function.uncurry localKernel) (x := v)
    (localKernel_smooth ((d.skew v.1).trans d.tiny) _).continuousAt hg.continuousAt

theorem supported : HasCompactSupport (Function.uncurry (sample F b q h)) := by
  refine HasCompactSupport.of_support_subset_isCompact
    ((isCompact_closedBall (0:Point 2) A).prod (isCompact_closedBall 0 (2*A))) ?_
  rintro ⟨y,z⟩ hy
  obtain ⟨hh,_,hz⟩ := d.support (y := y) (z := z) hy
  exact ⟨mem_closedBall.mpr (by rwa [dist_zero_right]),mem_closedBall.mpr (by rwa [dist_zero_right])⟩

theorem integrable_sample :
    Integrable (Function.uncurry (sample F b q h)) (volume.prod volume) :=
  d.continuous_sample.integrable_of_hasCompactSupport d.supported

theorem continuous_fiber (z : Point 2) : Continuous (fiber F b q h z) := by
  rw [show fiber F b q h z =
    (fun p => (h*b z)^3 * sample F b q h (z-(h*b z) • p) z) from
    funext fun p => (d.rescale z p).symm]
  have hh : Continuous (fun p : Point 2 => (z-(h*b z) • p,z)) :=
    (continuous_const.sub (continuous_id.const_smul (h*b z))).prodMk continuous_const
  exact continuous_const.mul (d.continuous_sample.comp hh)

theorem normalized (z : Point 2) :
    (∫ p, fiber F b q h z p) = ∫ y, sample F b q h y z := by
  let f (p : Point 2) := sample F b q h (z-p) z
  have hh := Measure.integral_comp_smul_of_nonneg (volume : Measure (Point 2)) f
    (h*b z) (hR := (mul_pos d.positive (d.regular z)).le)
  rw [show Module.finrank ℝ (Point 2) = 3 by simp [Point],smul_eq_mul] at hh
  have hi : (∫ p, f p) = ∫ y, sample F b q h y z :=
    integral_sub_left_eq_self (fun y => sample F b q h y z) volume z
  simp_rw [← d.rescale z]
  rw [integral_const_mul,hh,mul_inv_cancel_left₀ (pow_ne_zero 3
    (mul_pos d.positive (d.regular z)).ne'),hi]

end Data

end Approx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end
