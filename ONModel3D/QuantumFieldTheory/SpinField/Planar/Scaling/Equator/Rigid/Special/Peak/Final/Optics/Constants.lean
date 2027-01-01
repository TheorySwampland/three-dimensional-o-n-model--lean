module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Optics.Decay
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The physical constants are fixed before the chart rate
is chosen. They apply to all translates of the source. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final

open Critical NonGaussian Filter MeasureTheory Real Set Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame cut cut_mem cut_smooth cut_compact PositiveSource)
open Equator.Quiet.Profile (gain gain_pos codim)
open Source.Lattice (Window Units chartDecay chartDecay_pos scalePrice)
open Source.Motion (D D_pos Q Q_nonneg)
open QFTInfra.Foundation (Point)
open scoped Topology

namespace Optics

variable {F : Frame} {w : Window} {m t t' s E B C R : ℝ} {c d x y : Point 2}

open Equator.Quiet.Profile (bump bump_smooth bump_compact bump_deriv_support smooth_zero)
open Equator.Quiet.Profile.Insertion (edge Edge)
open Source.Insertion (drift codim_hasDerivAt)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

theorem product {a b p q U V L M r : ℝ} (ha : |a| ≤ U) (hq : |q| ≤ V)
    (hp : |p-q| ≤ M*r) (hd : |a-b| ≤ L*r) :
    |a*p-b*q| ≤ (U*M+L*V)*r := by
  rw [show a*p-b*q = a*(p-q)+(a-b)*q by ring]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_mul]
  exact (add_le_add (mul_le_mul ha hp (abs_nonneg _) ((abs_nonneg _).trans ha))
    (mul_le_mul hd hq (abs_nonneg _) ((abs_nonneg _).trans hd))).trans_eq (by ring)

theorem drift_bound (hν : IsFreeBoundaryState betaChi ν) :
    ∃ C : ℝ, ∀ t, |Source.Insertion.drift ν t| ≤ C := by
  obtain ⟨C,_,hc⟩ := smooth_zero hν
  have hd := (contDiff_infty_iff_deriv.mp bump_smooth).2
  have hd' := (contDiff_infty_iff_deriv.mp hd).2
  have hz : ∫ v, deriv (deriv bump) v = 0 :=
    integral_eq_zero_of_hasDerivAt_of_integrable
      (fun v => (hd.differentiable (by simp) v).hasDerivAt)
      (hd'.continuous.integrable_of_hasCompactSupport bump_compact.deriv.deriv)
      (hd.continuous.integrable_of_hasCompactSupport bump_compact.deriv)
  have hs (v : ℝ) (hv : 1 < |v|) : deriv (deriv bump) v = 0 := by
    have h : deriv bump =ᶠ[𝓝 v] fun _ => 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hv]
        with w hw using bump_deriv_support hw
    rw [h.deriv_eq,deriv_const]
  refine ⟨(C*∫ v, |deriv (deriv bump) v|)/2,fun t => ?_⟩
  rw [Source.Insertion.drift,abs_div,abs_of_pos (two_pos : (0:ℝ) < 2)]
  exact div_le_div_of_nonneg_right (hc hd'.continuous bump_compact.deriv.deriv hs hz t) two_pos.le

structure Constants (ν : ProbabilityMeasure (SpinConfiguration 2)) (B : ℝ) : Prop where
  free : IsFreeBoundaryState betaChi ν
  price : scalePrice ν B
  edges : Edge B
  slope : ∀ t, |codim ν t| ≤ B
  change : ∀ t r, |codim ν t - codim ν r| ≤ B*|t-r|

theorem constants (hν : IsFreeBoundaryState betaChi ν) : ∃ B, Constants ν B := by
  obtain ⟨K,hk⟩ := Source.Lattice.scale_price hν
  obtain ⟨A,_,ha⟩ := Source.Lattice.codim_bound hν
  obtain ⟨D,hd⟩ := drift_bound hν
  obtain ⟨H,_,hh⟩ := edge
  let B := max (max K H) (max A D)
  have h₁ : K ≤ B := (le_max_left ..).trans (le_max_left ..)
  have h₂ : H ≤ B := (le_max_right ..).trans (le_max_left ..)
  have h₃ : A ≤ B := (le_max_left ..).trans (le_max_right ..)
  have h₄ : D ≤ B := (le_max_right ..).trans (le_max_right ..)
  refine ⟨B,hν,⟨hk.1.trans h₁,fun t l hl => ?_⟩,?_,fun r => (ha r).trans h₃,?_⟩
  · obtain ⟨h,h'⟩ := hk.2 t l hl
    have hi := one_div_le_one_div_of_le (zero_lt_one.trans_le hk.1) h₁
    rw [one_div,one_div] at hi
    exact ⟨hi.trans h,
      h'.trans (mul_le_mul_of_nonneg_right h₁ (exp_pos _).le)⟩
  · exact fun u hu x y => (hh u hu x y).trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right h₂ hu.le) (norm_nonneg _))
  intro t r
  have h := (convex_uIcc t r).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun v _ => (codim_hasDerivAt hν v).hasDerivWithinAt)
    (fun v _ => (Real.norm_eq_abs _).le.trans ((hd v).trans h₄)) right_mem_uIcc left_mem_uIcc
  rwa [Real.norm_eq_abs,Real.norm_eq_abs] at h

end Optics

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end
