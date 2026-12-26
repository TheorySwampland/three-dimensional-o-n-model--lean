module

public import ONModel3D.StatisticalMechanics.Cylinder.Regularize.Convolution
public import ONModel3D.StatisticalMechanics.Cylinder.Character.Bound
import Mathlib.Tactic

/-! Uniform error bounds for a matrix element of a unitary
representation. No factor depending on the internal dimension is used. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Regularize

open MeasureTheory Filter Restriction Model
open Character (haar)
open scoped InnerProductSpace

variable {N d : ℕ+} {R : Action N d}
  {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
  {U : Representation ℂ (H N) W}

omit [CompleteSpace W] in
theorem displacement (hn : ∀ h w, ‖U h w‖ = ‖w‖) {w : W} (hw : ‖w‖ = 1) (h : H N) :
    ‖w - U h w‖ ^ 2 = 2 - 2 * (⟪w,U h w⟫_ℂ).re := by
  rw [norm_sub_sq (𝕜 := ℂ), hn, hw, RCLike.re_to_complex]
  ring

omit [CompleteSpace W] in
theorem displacement_inv (hn : ∀ h w, ‖U h w‖ = ‖w‖) (w : W) (h : H N) :
    ‖w - U h⁻¹ w‖ = ‖w - U h w‖ := by
  rw [← hn h, map_sub, ← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one,
    one_apply_eq_self, norm_sub_rev]

theorem estimate (hR : IsType R) (hU : ∀ w, Continuous (fun h => U h w))
    (hn : ∀ h w, ‖U h w‖ = ‖w‖) (g : GroupO N) (n : ℕ) {v : W} (hv : ‖v‖ ≤ 1) (w : W) :
    ‖K R g 1 (fun h => ⟪v,U h w⟫_ℂ) -
      K R g (Smoothing.average (Smoothing.kernel N n) R) (fun h => ⟪v,U h w⟫_ℂ)‖ ≤
        ∫ h, Smoothing.kernel N n h * ‖w - U h w‖ ∂haar (H N) := by
  rw [difference hR g n (continuous_const.inner (hU w))]
  have hc : Continuous (fun h => Smoothing.kernel N n h * ‖w - U h w‖) :=
    (Smoothing.continuous_kernel _ _).mul (continuous_const.sub (hU w)).norm
  refine norm_integral_le_of_norm_le
    (hc.integrable_of_hasCompactSupport (.of_compactSpace _)) (ae_of_all _ fun h => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Smoothing.kernel_nonneg n h)]
  refine mul_le_mul_of_nonneg_left ?_ (Smoothing.kernel_nonneg _ _)
  have he : (fun u => ⟪v,U u w⟫_ℂ - ⟪v,U (u*h⁻¹) w⟫_ℂ) =
      fun u => ⟪v,U u (w - U h⁻¹ w)⟫_ℂ := by
    funext u
    rw [map_sub, inner_sub_right, map_mul U, mul_apply_eq_comp]
  rw [he, K_one]
  refine (Character.bound_shift hR hU hn g v (w - U h⁻¹ w)).trans ?_
  rw [displacement_inv hn]
  exact mul_le_of_le_one_left (norm_nonneg _) hv

theorem cost_le (n : ℕ) {B : Set (H N)} (hB : MeasurableSet B) {δ : ℝ} (hδ : 0 ≤ δ)
    {f : H N → ℝ} (hf : Continuous f) (h : ∀ u ∈ B, f u ≤ δ) (hb : ∀ u, f u ≤ 2) :
    (∫ u, Smoothing.kernel N n u * f u ∂haar (H N)) ≤
      δ + 2 * ∫ u in Bᶜ, Smoothing.kernel N n u ∂haar (H N) := by
  let κ := Smoothing.kernel N n
  have hk := Smoothing.continuous_kernel N n
  have hi : Integrable κ (haar (H N)) := hk.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hj := (hi.indicator hB.compl).const_mul (2:ℝ)
  have hc : Integrable (fun u => κ u * f u) (haar (H N)) :=
    (hk.mul hf).integrable_of_hasCompactSupport (.of_compactSpace _)
  refine (integral_mono hc ((hi.const_mul δ).add hj) (fun u => ?_)).trans_eq ?_
  · change κ u * f u ≤ δ * κ u + 2 * Bᶜ.indicator κ u
    rw [mul_comm (κ u)]
    have hu : 0 ≤ κ u := Smoothing.kernel_nonneg _ _
    by_cases hm : u ∈ B
    · rw [Set.indicator_of_notMem (show u ∉ Bᶜ from fun h' => h' hm), mul_zero, add_zero]
      exact mul_le_mul_of_nonneg_right (h u hm) hu
    rw [Set.indicator_of_mem (show u ∈ Bᶜ from hm)]
    exact (mul_le_mul_of_nonneg_right (hb u) hu).trans (le_add_of_nonneg_left (mul_nonneg hδ hu))
  simp only [Pi.add_apply]
  rw [integral_add (hi.const_mul δ) hj, integral_const_mul, integral_const_mul,
    integral_indicator hB.compl, Smoothing.kernel_mass, mul_one]

theorem local_bound (hR : IsType R) (hU : ∀ w, Continuous (fun h => U h w))
    (hn : ∀ h w, ‖U h w‖ = ‖w‖) (g : GroupO N) (n : ℕ)
    {v w : W} (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1) {B : Set (H N)} (hB : MeasurableSet B)
    {δ : ℝ} (hδ : 0 ≤ δ) (h : ∀ u ∈ B, ‖w - U u w‖ ≤ δ) :
    ‖K R g 1 (fun u => ⟪v,U u w⟫_ℂ) -
      K R g (Smoothing.average (Smoothing.kernel N n) R) (fun u => ⟪v,U u w⟫_ℂ)‖ ≤
        δ + 2 * ∫ u in Bᶜ, Smoothing.kernel N n u ∂haar (H N) := by
  refine (estimate hR hU hn g n hv w).trans
    (cost_le n hB hδ (continuous_const.sub (hU w)).norm h fun u => ?_)
  exact (norm_sub_le _ _).trans (by rw [hn]; linarith only [hw])

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Regularize
end
