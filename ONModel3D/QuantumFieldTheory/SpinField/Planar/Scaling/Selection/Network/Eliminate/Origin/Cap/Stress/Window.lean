module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Blur
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Limit.Motion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Probe.Average
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The smoothed windows converge to the original window together with their
first derivatives when the smoothing scale is large compared to the mesh. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction

open Critical NonGaussian MeasureTheory Filter QFTInfra.Foundation
open Stress (position)
open Stress.Fixed.Construction
open Stress.Fixed.Construction.Response
open Response.Probe (profile compact_profile window compact_bump bump)
open OrderedPhase.Wick (axisDerivative)
open StatisticalMechanics.Stiffness.Joint (compact_axisDerivative)
open Stress.Shear.Net.Law.Limit (Motion)
open scoped Topology ContDiff

variable {f g : RealTest} {b : Spacing} {h L : ℝ}

theorem exists_lipschitz (f : RealTest) : ∃ L : ℝ, 0 ≤ L ∧ ∀ x y, |f x - f y| ≤ L * ‖x - y‖ := by
  obtain ⟨C,hC⟩ := f.decay 0 1
  refine ⟨C,hC.1.le,fun x y => ?_⟩
  refine Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (s := Set.univ)
    (fun z _ => f.differentiableAt) (fun z _ => ?_) convex_univ (Set.mem_univ y) (Set.mem_univ x)
  have := hC.2 z
  rwa [pow_zero,one_mul,norm_iteratedFDeriv_one] at this

theorem scale_mass {G : Point 2 → ℝ} (hh : 0 < h) (c : ℝ) :
    (∫ y, |c * G (h⁻¹ • y)|) = |c| * h^3 * ∫ y, |G y| := by
  have hd : Module.finrank ℝ (Point 2) = 3 := by simp [Point]
  simp only [abs_mul]
  rw [integral_const_mul,Measure.integral_comp_inv_smul_of_nonneg volume (fun y => |G y|) hh.le,hd,
    smul_eq_mul,mul_assoc]

theorem window_mass (hh : 0 < h) : (∫ y, |window h y|) = ∫ y, |Smoothing.kernel y| := by
  refine (scale_mass (G := Smoothing.kernel) hh (h^3)⁻¹).trans ?_
  rw [abs_of_pos (inv_pos.mpr (pow_pos hh 3)),inv_mul_cancel₀ (pow_pos hh 3).ne',one_mul]

theorem window_axis (d : Fin 3) (y : Point 2) : axisDerivative d (window h) y =
    ((h^3)⁻¹ * h⁻¹) * fderiv ℝ Smoothing.kernel (h⁻¹ • y) (Pi.single d 1) := by
  have h₁ : HasFDerivAt (fun y : Point 2 => Smoothing.kernel (h⁻¹ • y))
      ((fderiv ℝ Smoothing.kernel (h⁻¹ • y)).comp (h⁻¹ • ContinuousLinearMap.id ℝ (Point 2))) y :=
    ((Smoothing.smooth_kernel.differentiable (by simp)) _).hasFDerivAt.comp y
      ((hasFDerivAt_id y).const_smul h⁻¹)
  have h₂ := h₁.const_mul (h^3)⁻¹
  change fderiv ℝ (fun y => (h^3)⁻¹ * Smoothing.kernel (h⁻¹ • y)) y (Pi.single d 1) = _
  rw [h₂.fderiv]
  simp only [smul_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply,map_smul,
    smul_eq_mul]
  ring

theorem axis_mass (hh : 0 < h) (d : Fin 3) : (∫ y, |axisDerivative d (window h) y|) =
    h⁻¹ * ∫ y, |fderiv ℝ Smoothing.kernel y (Pi.single d 1)| := by
  simp only [window_axis]
  rw [scale_mass (G := fun y => fderiv ℝ Smoothing.kernel y (Pi.single d 1)) hh,
    abs_of_pos (by positivity)]
  field_simp

theorem profile_axis (d : Fin 3) : axisDerivative d (profile b h) =
    Cell.probe (axisDerivative d (window h)) (compact_axisDerivative d (compact_bump h)) b.val :=
  SchwartzMap.ext fun y => Cell.probe_derivative d (window h) (compact_bump h) b.val y

theorem window_convolve (hh : 0 < h) (y : Point 2) :
    (∫ u, window h u * f (y - u)) = Smoothing.convolve f h y :=
  Response.Probe.integrate_bump hh fun u => f (y - u)

theorem axis_convolve (hh : 0 < h) (d : Fin 3) (y : Point 2) :
    (∫ u, axisDerivative d (window h) u * f (y - u)) = Smoothing.convolve (axisDerivative d f) h y := by
  have hs : ContDiff ℝ ∞ fun u : Point 2 => f (y - u) := (f.smooth _).comp (by fun_prop)
  have ht := transpose_derivative (F := fun u => f (y - u)) (Pi.single d 1) ((window h).smooth _)
    (compact_bump h) (fun _ _ => hs.contDiffAt)
  simp only [Response.Probe.center_derivative,neg_mul,integral_neg,neg_neg] at ht
  rw [← window_convolve hh]
  refine Eq.trans ?_ (ht.trans ?_)
  · exact integral_congr_ae (.of_forall fun u => mul_comm _ _)
  exact integral_congr_ae (.of_forall fun u => mul_comm _ _)

theorem blur_near (hf : HasCompactSupport ⇑f) (hh : 0 < h) (hL : 0 ≤ L)
    (hl : ∀ x y, |f x - f y| ≤ L * ‖x - y‖) (y : Point 2) :
    |blur b f hf (profile b h) y - f y| ≤ L * b.val * (∫ y, |Smoothing.kernel y|) +
      SchwartzMap.seminorm ℝ 0 7 f * h^7 := by
  have h₁ := blur_error (b := b) (g := window h) hf (compact_bump h) hL hl y
  change |blur b f hf (profile b h) y - ∫ u, window h u * f (y - u)| ≤ _ at h₁
  rw [window_convolve hh,show (∫ u, |(window h) u|) = _ from window_mass hh] at h₁
  have h₂ := Smoothing.convolution_error f h y
  rw [abs_of_pos hh] at h₂
  exact (abs_sub_le _ _ _).trans (add_le_add h₁ h₂)

theorem blur_axis (hf : HasCompactSupport ⇑f) (hh : 0 < h) (hL : 0 ≤ L)
    (hl : ∀ x y, |f x - f y| ≤ L * ‖x - y‖) (d : Fin 3) (y : Point 2) :
    |blur b f hf (axisDerivative d (profile b h)) y - axisDerivative d f y| ≤
      L * (∫ y, |fderiv ℝ Smoothing.kernel y (Pi.single d 1)|) * (b.val / h) +
        SchwartzMap.seminorm ℝ 0 7 (axisDerivative d f) * h^7 := by
  have h₁ := blur_error (b := b) (g := axisDerivative d (window h)) hf
    (compact_axisDerivative d (show HasCompactSupport ⇑(window h) from compact_bump h)) hL hl y
  rw [← profile_axis] at h₁
  change |blur b f hf (axisDerivative d (profile b h)) y -
    ∫ u, axisDerivative d (window h) u * f (y - u)| ≤
      L * b.val * ∫ u, |axisDerivative d (window h) u| at h₁
  rw [axis_convolve hh,axis_mass hh] at h₁
  have h₂ := Smoothing.convolution_error (axisDerivative d f) h y
  rw [abs_of_pos hh] at h₂
  refine (abs_sub_le _ _ _).trans (add_le_add (h₁.trans_eq ?_) h₂)
  ring

/-- Uniform convergence with supports in one compact set. -/
theorem motion_of_error {g : ℕ → RealTest} {K : Set (Point 2)} (hK : IsCompact K) {E : ℕ → ℝ}
    (hg : ∀ n, HasCompactSupport ⇑(g n)) (hf : HasCompactSupport ⇑f)
    (hs : ∀ᶠ n in atTop, ∀ y ∉ K, g n y = 0) (hz : ∀ y ∉ K, f y = 0)
    (hE : Tendsto E atTop (𝓝 0)) (he : ∀ᶠ n in atTop, ∀ y, |g n y - f y| ≤ E n) : Motion g f := by
  obtain ⟨R,hR,hr⟩ := hK.isBounded.exists_pos_norm_le
  let q : ContDiffBump (0 : Point 2) := ⟨R,R+1,hR,lt_add_one _⟩
  refine ⟨hf,hg,q.hasCompactSupport.toSchwartzMap q.contDiff,
    ⟨q.hasCompactSupport,fun _ => q.nonneg⟩,fun ε hε => ?_⟩
  filter_upwards [hs,he,hE.eventually_le_const hε] with n h₁ h₂ h₃ y
  change _ ≤ ε * q y
  by_cases hy : y ∈ K
  · rw [q.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr (hr y hy)),mul_one]
    exact (h₂ y).trans h₃
  rw [h₁ y hy,hz y hy,sub_zero,abs_zero]
  exact mul_nonneg hε.le q.nonneg

variable {β : ℕ → Spacing} {η : ℕ → ℝ}

theorem blur_support (hf : HasCompactSupport ⇑f) (hu : 7*h + b.val ≤ 1)
    (hg : ∀ y, 7*h + b.val < ‖y‖ → g y = 0) {y : Point 2}
    (hy : y ∉ Metric.cthickening 1 (tsupport ⇑f)) : blur b f hf g y = 0 := by
  refine blur_far hf hg fun x hx => ?_
  by_contra hd
  exact hy (Metric.mem_cthickening_of_dist_le y x _ _ hx
    (by rw [dist_eq_norm]; exact (not_lt.mp hd).trans hu))

theorem profile_far (hh : 0 ≤ h) {y : Point 2} (hy : 7*h + b.val < ‖y‖) :
    y ∉ tsupport ⇑(profile b h) := by
  intro hm
  have h₁ := Cell.average_support (window h) b.val hm
  have h₂ := Metric.cthickening_subset_of_subset _ (Response.Probe.support_bump h) h₁
  rw [abs_of_pos b.property,cthickening_closedBall b.property.le (by positivity),
    Metric.mem_closedBall,dist_zero_right,abs_of_nonneg hh] at h₂
  linarith only [h₂,hy]

theorem profile_motion (hf : HasCompactSupport ⇑f) (hη : ∀ n, 0 < η n)
    (h₁ : Tendsto η atTop (𝓝 0)) (h₂ : Tendsto (fun n => (β n).val) atTop (𝓝 0)) :
    Motion (fun n => blur (β n) f hf (profile (β n) (η n))) f := by
  obtain ⟨L,hL,hl⟩ := exists_lipschitz f
  have ht := ((h₁.const_mul 7).add h₂)
  rw [mul_zero,add_zero] at ht
  have hE := ((h₂.const_mul L).mul_const (∫ y, |Smoothing.kernel y|)).add
    ((h₁.pow 7).const_mul (SchwartzMap.seminorm ℝ 0 7 f))
  rw [mul_zero,zero_mul,zero_pow (by decide),mul_zero,add_zero] at hE
  refine motion_of_error (hf.isCompact.cthickening (r := 1)) (fun n => blur_compact hf (compact_profile _ _)) hf
    ?_ (fun y hy => image_eq_zero_of_notMem_tsupport fun hm =>
      hy (Metric.self_subset_cthickening _ hm)) hE (.of_forall fun n y => blur_near hf (hη n) hL hl y)
  filter_upwards [ht.eventually_le_const one_pos] with n hn y hy
  exact blur_support hf hn (fun z hz =>
    image_eq_zero_of_notMem_tsupport (profile_far (hη n).le hz)) hy

theorem axis_motion (hf : HasCompactSupport ⇑f) (hη : ∀ n, 0 < η n)
    (h₁ : Tendsto η atTop (𝓝 0)) (h₂ : Tendsto (fun n => (β n).val) atTop (𝓝 0))
    (h₃ : Tendsto (fun n => (β n).val / η n) atTop (𝓝 0)) (d : Fin 3) :
    Motion (fun n => blur (β n) f hf (axisDerivative d (profile (β n) (η n)))) (axisDerivative d f) := by
  obtain ⟨L,hL,hl⟩ := exists_lipschitz f
  have ht := ((h₁.const_mul 7).add h₂)
  rw [mul_zero,add_zero] at ht
  have hE := (h₃.const_mul (L * ∫ y, |fderiv ℝ Smoothing.kernel y (Pi.single d 1)|)).add
    ((h₁.pow 7).const_mul (SchwartzMap.seminorm ℝ 0 7 (axisDerivative d f)))
  rw [mul_zero,zero_pow (by decide),mul_zero,add_zero] at hE
  have hsub (g : RealTest) : tsupport ⇑(axisDerivative d g) ⊆ tsupport ⇑g :=
    tsupport_fderiv_apply_subset ℝ _
  refine motion_of_error (hf.isCompact.cthickening (r := 1))
    (fun n => blur_compact hf (compact_axisDerivative d (compact_profile _ _)))
    (compact_axisDerivative d hf) ?_ (fun y hy => image_eq_zero_of_notMem_tsupport fun hm =>
      hy (Metric.self_subset_cthickening _ (hsub f hm))) hE
    (.of_forall fun n y => blur_axis hf (hη n) hL hl d y)
  filter_upwards [ht.eventually_le_const one_pos] with n hn y hy
  exact blur_support hf hn (fun z hz => image_eq_zero_of_notMem_tsupport fun hm =>
    profile_far (hη n).le hz (hsub _ hm)) hy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction
end
