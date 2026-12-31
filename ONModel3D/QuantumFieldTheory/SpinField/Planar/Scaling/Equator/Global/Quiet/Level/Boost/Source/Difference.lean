module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Boost.Source.Support
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! All angular divided differences fit inside a single smooth
positive window. This permits use of the positive moment bound
on both terms of a signed window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost.Source

open Critical Filter MeasureTheory Set Real NonGaussian
open Critical.Interaction (radius)
open Critical.Rotation (Plane)
open QFTInfra.Foundation (Point)
open Recovery.Plane (future)
open scoped Topology ContDiff

variable {F : Point 2 → ℝ} {θ φ d : ℝ}

def quotient (F : Point 2 → ℝ) (θ φ : ℝ) : Plane → ℝ :=
  (θ-φ)⁻¹ • (leaf 1 F θ - leaf 1 F φ)

namespace Interior

variable (h : Interior F)
include h

theorem quotient_inside (θ φ : ℝ) : ∀ p ∈ tsupport (quotient F θ φ), 0 < p 1 := by
  have hc : tsupport (quotient F θ φ) ⊆ {p : Plane | 1 ≤ p 1} := by
    refine closure_minimal (fun p hp => ?_) (isClosed_le continuous_const (by fun_prop))
    by_cases ha : leaf 1 F θ p = 0
    · apply h.point (θ := φ)
      exact fun hb => hp (by simp [quotient,ha,hb])
    exact h.point ha
  exact fun _ hp => one_pos.trans_le (hc hp)

theorem quotient_bound (d : ℝ) :
    ∃ A > (0:ℝ), ∃ f : Plane → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
      (∀ p, 0 ≤ f p) ∧ (∀ p, f p ≤ A * base d p) ∧
      ∀ θ φ p, |quotient F θ φ p| ≤ f p := by
  obtain ⟨R,hR,hf⟩ := extent h.compact
  obtain ⟨L,hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport h.compact h.smooth (by simp)
  let g := fun x : Point 2 => (L:ℝ) * R * smoothTransition (R^2+1-radius x^2)
  have hs : ContDiff ℝ ∞ g :=
    contDiff_const.mul (smoothTransition.contDiff.comp (contDiff_const.sub Sphere.smooth_radius))
  have he (x : Point 2) (hx : g x ≠ 0) : radius x ≤ R+1 := by
    by_contra! h'
    apply hx
    dsimp only [g]
    rw [smoothTransition.zero_of_nonpos (by nlinarith),mul_zero]
  have hc : HasCompactSupport g :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Point 2) (R+1))
      fun x hx => Metric.mem_closedBall.mpr (by
        rw [dist_zero_right]; exact (Collision.norm_le_radius _).trans (he x hx))
  have hn (x) : 0 ≤ g x := mul_nonneg (by positivity) (smoothTransition.nonneg _)
  obtain ⟨A,hA,ha⟩ := upper (d := d) hs hc hn
  refine ⟨A,hA,leaf 1 g 0,leaf_smooth hs _ _,leaf_compact he _ _,
    leaf_nonneg hn _ _,leaf_le hn ha.le _ _,fun θ φ p => ?_⟩
  by_cases hu : ‖p‖ ≤ R
  · have hl : |F (leafPoint θ p) - F (leafPoint φ p)| ≤ |θ-φ| * ((L:ℝ)*R) := by
      rw [← Real.dist_eq]
      have hh := (hL.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left
        ((turn_bound θ φ p).trans (mul_le_mul_of_nonneg_left hu (abs_nonneg _))) L.coe_nonneg)
      exact hh.trans_eq (by ring)
    let a := p 1 * smoothTransition (((1:ℕ):ℝ) * p 1)
    have hp : 0 ≤ a := by
      rcases le_or_gt (p 1) 0 with hh|hh
      · simp [a,smoothTransition.zero_of_nonpos hh]
      exact mul_nonneg hh.le (smoothTransition.nonneg _)
    have hg : g (leafPoint 0 p) = (L:ℝ)*R := by
      dsimp [g]
      rw [leafPoint_radius,smoothTransition.one_of_one_le (by nlinarith [norm_nonneg p]),mul_one]
    change |(θ-φ)⁻¹ * (a * F (leafPoint θ p) - a * F (leafPoint φ p))| ≤ a * g (leafPoint 0 p)
    rw [hg,← mul_sub,abs_mul,abs_inv,abs_mul,abs_of_nonneg hp,mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ hp
    rcases eq_or_ne θ φ with hθ|hθ
    · subst θ
      simp only [sub_self,abs_zero,mul_zero]
      positivity
    exact (inv_mul_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hθ))).mpr hl
  have hz (t) : F (leafPoint t p) = 0 :=
    by_contra fun hv => hu ((leafPoint_radius t p).symm.trans_le (hf _ hv))
  simp only [quotient,Pi.smul_apply,Pi.sub_apply,leaf,hz,mul_zero,sub_zero,smul_zero,abs_zero]
  exact leaf_nonneg hn 1 0 p

end Interior

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost.Source
end
