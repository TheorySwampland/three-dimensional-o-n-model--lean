module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Unique.Cut

/-!
# The gradient of a frozen test function

Freezing happens on cubes of size r and changes the function by at most a
multiple of r. The gradient is therefore bounded by a constant which does
not depend on the size, the number or the position of the cubes. It
vanishes where the function is frozen.
-/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Unique

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Scaling.Collision (HasProducts)
open Stress Stress.Shear.Net
open Stress.Shear.Net.Window (Atom Interior raw placed reflected radial contraction total)
open Stress.Shear.Positive (Magnetic)
open Stress.Multiple.Expansion.Window (Block)
open scoped Topology RealInnerProductSpace

variable {m : ℕ} {c : Fin m → Point 2} {r t : ℝ}


/-- The gradient of a test function is bounded. -/
theorem exists_gradient (ζ : RealTest) : ∃ L : ℝ, 0 < L ∧ ∀ x, ‖fderiv ℝ ⇑ζ x‖ ≤ L := by
  obtain ⟨L, hL, h⟩ := ζ.decay 0 1
  refine ⟨L, hL, fun x => ?_⟩
  have := h x
  rwa [pow_zero, one_mul, norm_iteratedFDeriv_one] at this

theorem difference_le {ζ : RealTest} {L : ℝ} (hL : ∀ x, ‖fderiv ℝ ⇑ζ x‖ ≤ L) (x y : Point 2) :
    |ζ x - ζ y| ≤ L * ‖x - y‖ :=
  Convex.norm_image_sub_le_of_norm_fderiv_le (fun w _ => (ζ.smooth 1).differentiable one_ne_zero w)
    (fun w _ => hL w) convex_univ (Set.mem_univ y) (Set.mem_univ x)

theorem bump_deriv (ψ : RealTest) (r : ℝ) (p x : Point 2) :
    HasFDerivAt (bump ψ r p) (r⁻¹ • fderiv ℝ ⇑ψ (r⁻¹ • (x - p))) x := by
  have h₁ : HasFDerivAt (fun y : Point 2 => r⁻¹ • (y - p)) (r⁻¹ • ContinuousLinearMap.id ℝ (Point 2)) x :=
    ((hasFDerivAt_id x).sub_const p).const_smul r⁻¹
  have h₂ := ((ψ.smooth 1).differentiable one_ne_zero (r⁻¹ • (x - p))).hasFDerivAt.comp x h₁
  refine h₂.congr_fderiv ?_
  ext e
  simp

/-- The gradient bound is uniform in the arrangement. -/
theorem frozen_gradient {ψ : RealTest} (hone : ∀ x, |ψ x| ≤ 1)
    (hout : ∀ x, 24 / 5 ≤ ‖x‖ → ψ x = 0) (ζ : RealTest) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℕ) (c : Fin m → Point 2) (r t : ℝ), Arranged r t c →
      ∀ x, ‖fderiv ℝ (frozen ψ ζ r c) x‖ ≤ C := by
  obtain ⟨L, hL, hζ⟩ := exists_gradient ζ
  obtain ⟨H, hH, hψ⟩ := exists_gradient ψ
  refine ⟨2 * L + 5 * L * H, by positivity, fun m c r t hc x => ?_⟩
  have hr := hc.positive
  have hd : HasFDerivAt ⇑ζ (fderiv ℝ ⇑ζ x) x :=
    ((ζ.smooth 1).differentiable one_ne_zero x).hasFDerivAt
  by_cases hx : ∃ i, ‖x - c i‖ < 5 * r
  · obtain ⟨i, hi⟩ := hx
    have he : frozen ψ ζ r c =ᶠ[𝓝 x] fun y => ζ y + (ζ (c i) - ζ y) * bump ψ r (c i) y := by
      have hop : IsOpen {y : Point 2 | ‖y - c i‖ < 5 * r} :=
        isOpen_lt (continuous_id.sub continuous_const).norm continuous_const
      filter_upwards [hop.mem_nhds hi] with y hy using frozen_near hout hc hy
    have h' := hd.add ((hd.const_sub (ζ (c i))).mul (bump_deriv ψ r (c i) x))
    rw [he.fderiv_eq]
    change ‖fderiv ℝ (⇑ζ + (fun y => ζ (c i) - ζ y) * bump ψ r (c i)) x‖ ≤ _
    rw [h'.fderiv]
    have h₁ : |ζ (c i) - ζ x| ≤ L * (5 * r) := (difference_le hζ _ _).trans
      (mul_le_mul_of_nonneg_left ((norm_sub_rev _ _).trans_le hi.le) hL.le)
    refine (norm_add_le _ _).trans ((add_le_add (hζ x) (norm_add_le _ _)).trans ?_)
    rw [norm_smul, norm_smul, norm_smul, norm_neg, norm_inv, Real.norm_of_nonneg hr.le,
      Real.norm_eq_abs, Real.norm_eq_abs]
    have h₂ : |ζ (c i) - ζ x| * (r⁻¹ * ‖fderiv ℝ ⇑ψ (r⁻¹ • (x - c i))‖) ≤ 5 * L * H := by
      calc
        _ ≤ L * (5 * r) * (r⁻¹ * H) := mul_le_mul h₁
          (mul_le_mul_of_nonneg_left (hψ _) (inv_nonneg.mpr hr.le)) (by positivity) (by positivity)
        _ = 5 * L * H := by field_simp
    have h₃ : |bump ψ r (c i) x| * ‖fderiv ℝ ⇑ζ x‖ ≤ 1 * L :=
      mul_le_mul (hone _) (hζ x) (norm_nonneg _) one_pos.le
    linarith only [h₂, h₃]
  · push Not at hx
    have he : frozen ψ ζ r c =ᶠ[𝓝 x] ⇑ζ := by
      filter_upwards [Metric.ball_mem_nhds x (by positivity : 0 < r / 5)] with y hy
      refine frozen_far hout hc fun i => ?_
      have h₁ := norm_sub_norm_le (x - c i) (x - y)
      rw [show x - c i - (x - y) = y - c i by abel, ← dist_eq_norm x y, dist_comm] at h₁
      linarith only [h₁, hx i, Metric.mem_ball.mp hy]
    rw [he.fderiv_eq]
    exact (hζ x).trans (by nlinarith only [mul_pos hL hH, hL])

/-- The gradient vanishes near the cubes. -/
theorem frozen_flat {ψ ζ : RealTest} (hin : ∀ x, ‖x‖ < 22 / 5 → ψ x = 1)
    (hout : ∀ x, 24 / 5 ≤ ‖x‖ → ψ x = 0) (hc : Arranged r t c) {i : Fin m} {x : Point 2}
    (hx : ‖x - c i‖ < 22 / 5 * r) : fderiv ℝ (frozen ψ ζ r c) x = 0 := by
  have he : frozen ψ ζ r c =ᶠ[𝓝 x] fun _ => ζ (c i) := by
    have hop : IsOpen {y : Point 2 | ‖y - c i‖ < 22 / 5 * r} :=
      isOpen_lt (continuous_id.sub continuous_const).norm continuous_const
    filter_upwards [hop.mem_nhds hx] with y hy using frozen_center hin hout hc hy
  rw [he.fderiv_eq, fderiv_fun_const]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Unique
end
