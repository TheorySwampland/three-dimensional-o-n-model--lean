module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Diagonal.Contact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A third derivative of the compact smoothing test
controls the change of the contact coefficient globally. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final

open Critical NonGaussian Filter MeasureTheory Real Set Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame cut cut_smooth cut_compact)
open Source.Motion Source.Insertion
open Source.Lattice (Window)
open QFTInfra.Foundation (Point)
open scoped Topology

namespace Contact

variable {F : Frame} {w : Window} {u t s : ℝ} {W ω b : Point 2 → ℝ}

open Equator.Quiet.Profile (bump bump_smooth bump_compact bump_deriv_support smooth_zero smooth_deriv)
variable {c d : Point 2} {B C D A H J K R E M U V h : ℝ}

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

structure Smooth (ν : ProbabilityMeasure (SpinConfiguration 2)) (J : ℝ) : Prop where
  one : 1 ≤ J
  bound : ∀ t, |Source.Insertion.drift ν t| ≤ J
  variation : ∀ t r, |Source.Insertion.drift ν t - Source.Insertion.drift ν r| ≤ J*|t-r|

theorem smooth (hν : IsFreeBoundaryState betaChi ν) : ∃ J, Smooth ν J := by
  obtain ⟨C,_,hc⟩ := smooth_zero hν
  have hd := (contDiff_infty_iff_deriv.mp bump_smooth).2
  have hd' := (contDiff_infty_iff_deriv.mp hd).2
  have hd'' := (contDiff_infty_iff_deriv.mp hd').2
  let f := deriv (deriv bump)
  have hz : ∫ v, deriv f v = 0 :=
    integral_eq_zero_of_hasDerivAt_of_integrable
      (fun v => (hd'.differentiable (by simp) v).hasDerivAt)
      (hd''.continuous.integrable_of_hasCompactSupport bump_compact.deriv.deriv.deriv)
      (hd'.continuous.integrable_of_hasCompactSupport bump_compact.deriv.deriv)
  have hs (v : ℝ) (hv : 1 < |v|) : deriv f v = 0 := by
    have h₁ : deriv bump =ᶠ[𝓝 v] fun _ => 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hv]
        with w hw using bump_deriv_support hw
    have h₂ : f =ᶠ[𝓝 v] fun _ => 0 := h₁.deriv.trans (by simp)
    rw [h₂.deriv_eq,deriv_const]
  obtain ⟨B,hb⟩ := Optics.drift_bound hν
  let K := (C*∫ v, |deriv f v|)/2
  refine ⟨max (max 1 B) K,(le_max_left ..).trans (le_max_left ..),
    fun r => (hb _).trans ((le_max_right ..).trans (le_max_left ..)),fun t r => ?_⟩
  have h₀ (y : ℝ) : HasDerivAt (Source.Insertion.drift ν)
      (Equator.Quiet.Profile.smooth ν (deriv f) y/2) y :=
    (smooth_deriv hν hd' bump_compact.deriv.deriv y).div_const 2
  have he (y : ℝ) : ‖Equator.Quiet.Profile.smooth ν (deriv f) y/2‖ ≤ max (max 1 B) K := by
    rw [Real.norm_eq_abs,abs_div,abs_of_pos (two_pos : (0:ℝ) < 2)]
    exact (div_le_div_of_nonneg_right
      (hc hd''.continuous bump_compact.deriv.deriv.deriv hs hz y) two_pos.le).trans
        (le_max_right ..)
  have h := (convex_uIcc t r).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun v _ => (h₀ v).hasDerivWithinAt) (fun v _ => he v) right_mem_uIcc left_mem_uIcc
  rwa [Real.norm_eq_abs,Real.norm_eq_abs] at h

end Contact

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end
