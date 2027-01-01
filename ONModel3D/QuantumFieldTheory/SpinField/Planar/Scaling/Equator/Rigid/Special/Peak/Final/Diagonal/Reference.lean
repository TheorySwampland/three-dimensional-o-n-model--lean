module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Diagonal.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Phase.Total
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Spatial.Endpoint
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Keep the full unshifted test outside the spherical
window. This form uses the entire physical pressure integral
and restricts only the difference of the two legs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final

open Critical NonGaussian Filter MeasureTheory Real Set Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame cut cut_smooth cut_compact)
open Source.Motion Source.Insertion
open Source.Lattice (Window)
open QFTInfra.Foundation (Point)
open scoped Topology

namespace Diagonal

variable {F : Frame} {w : Window} {u t s : ℝ} {W ω b : Point 2 → ℝ}

open Metric
variable {x y c : Point 2} {τ δ m n r v ε H A E J K h : ℝ}

open Equator.Quiet.Profile (codim)
open Source.Lattice (chartDecay chartDecay_pos)
open Optics (Constants)
variable {d : Point 2} {B G : ℝ}

variable (hν : IsFreeBoundaryState betaChi F.ν) (hρ : 0 < F.ρ)
    (hA : IsBoundedObservable F.A) (hw : 0 < w.f)

theorem reference_eq (F : Frame) (w : Window) (n t s : ℝ) (x : Point 2) :
    exp (6*t)*reference F w n t s (-(exp t) • x) =
      Seam.k F w t s x + Elapsed.mask n s x*(Spatial.left F w t s x - Seam.k F w t s x) := by
  have he : mask n t s (-(exp t) • x) = Elapsed.mask n s x := by
    rw [mask,smul_smul,neg_mul_neg,exp_neg,inv_mul_cancel₀ (exp_pos _).ne',one_smul]
  rw [reference,he]
  simp only [neg_smul,neg_neg,Seam.k,Spatial.left,leg]
  ring

theorem scale (F : Frame) (w : Window) (n t s : ℝ) :
    exp (3*t)*(∫ y, reference F w n t s y) =
      ∫ x, Seam.k F w t s x + Elapsed.mask n s x*
        (Spatial.left F w t s x - Seam.k F w t s x) := by
  simp_rw [← reference_eq]
  rw [integral_const_mul,Measure.integral_comp_smul,show Module.finrank ℝ (Point 2) = 3
    by simp [Point],abs_inv,abs_pow,abs_neg,abs_of_pos (exp_pos _),smul_eq_mul,
    ← mul_assoc,← exp_natCast_mul,← exp_neg,← exp_add]
  push_cast
  rw [show 6*t + -(3*t) = 3*t by ring]

include hν hρ hA hw

theorem continuous_leg {A : Type*} [TopologicalSpace A] [CompactSpace A]
    [FirstCountableTopology A] {x c : A → Point 2}
    (t : ℝ) (hs : 0 ≤ s) (hc : Continuous c) (hx : Continuous x) :
    Continuous (fun a => leg F w t s (c a) (x a)) :=
  Band.reading hν hρ hA (Band.supported hc hw) (Phase.length_joint continuous_const hc hs) hx w.u

theorem left_continuous (t : ℝ) (hs : 0 ≤ s) :
    Continuous (Spatial.left F w t s) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  let S := closedBall x 1
  let _ : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_closedBall ..)
  have hc : ContinuousOn (Spatial.left F w t s) S :=
    continuousOn_iff_continuous_domRestrict.mpr (continuous_const.mul
      (continuous_leg hν hρ hA hw t hs (continuous_subtypeVal.const_smul (exp t))
        (continuous_subtypeVal.const_smul (-(exp t)))))
  exact hc.continuousAt (closedBall_mem_nhds x one_pos)

theorem k_integrable (t : ℝ) (hs : 0 ≤ s) : Integrable (Seam.k F w t s) := by
  refine (Scalar.continuous_point hν hρ hA hw t hs).integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:Point 2) (4*w.f / exp t))
      (fun x hx => ?_))
  rw [mem_closedBall,dist_zero_right,le_div_iff₀ (exp_pos _),mul_comm]
  by_contra! h
  have he : 4*w.f ≤ ‖-(exp t) • x + 0‖ := by
    rw [add_zero,norm_smul,norm_neg,Real.norm_of_nonneg (exp_pos _).le]
    exact h.le
  exact hx (by simp only [Seam.k,Single.kernel,drive,Frame.source,Single.window,
    Equator.Quiet.Profile.Insertion.cut_zero hw he,zero_mul,mul_zero])

end Diagonal

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end
