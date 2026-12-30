module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Radial.Kernel.Mass
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Smoothing.Convolution
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A window summed over the mesh against a cell average of a compact
kernel. The sum differs from the convolution by one Lipschitz step of the
window times the mass of the kernel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction

open Critical NonGaussian Stress Stress.Fixed Stress.Fixed.Construction MeasureTheory
open QFTInfra.Foundation
open Mesh.Root (nearest)
open Mesh.Root.Pulse.Cell (region mem_region region_integral)
open Response.Cell (cube probe compact_cube cube_mass)
open OrderedPhase.Wick (axisDerivative)

variable {f g : RealTest} {b : Spacing} {L : ℝ}

/-- The translates of `g` to the sites, weighted by the values of `f`. -/
def blur (b : Spacing) (f : RealTest) (hf : HasCompactSupport ⇑f) (g : RealTest) : RealTest :=
  ∑ x ∈ (finite_position_support b hf).toFinset,
    (b.val^3 * f (position b x)) • SchwartzMap.compSubConstCLM ℝ (position b x) g

theorem blur_apply (hf : HasCompactSupport ⇑f) (y : Point 2) : blur b f hf g y =
    ∑ x ∈ (finite_position_support b hf).toFinset, b.val^3 * f (position b x) * g (y - position b x) := by
  unfold blur
  rw [sum_apply]
  rfl

theorem blur_far (hf : HasCompactSupport ⇑f) {r : ℝ} (hg : ∀ y, r < ‖y‖ → g y = 0) {y : Point 2}
    (hy : ∀ x ∈ tsupport ⇑f, r < ‖y - x‖) : blur b f hf g y = 0 := by
  rw [blur_apply]
  refine Finset.sum_eq_zero fun x _ => ?_
  by_cases hx : f (position b x) = 0
  · rw [hx,mul_zero,zero_mul]
  rw [hg _ (hy _ (subset_tsupport _ hx)),mul_zero]

theorem blur_compact (hf : HasCompactSupport ⇑f) (hg : HasCompactSupport ⇑g) :
    HasCompactSupport ⇑(blur b f hf g) := by
  obtain ⟨r,hr,hr'⟩ := hg.isCompact.isBounded.exists_pos_norm_le
  refine HasCompactSupport.of_support_subset_isCompact (K := Metric.cthickening r (tsupport ⇑f)) hf.isCompact.cthickening fun y hy => ?_
  by_contra hn
  refine hy (blur_far hf (r := r) (fun z hz => image_eq_zero_of_notMem_tsupport fun hm =>
    (hr' z hm).not_gt hz) fun x hx => ?_)
  by_contra hd
  exact hn (Metric.mem_cthickening_of_dist_le y x _ _ hx (by rw [dist_eq_norm]; exact not_lt.mp hd))

private theorem cube_neg (F : Point 2 → ℝ) : (∫ t in cube, F (-t)) = ∫ t in cube, F t := by
  have h := (Measure.measurePreserving_neg (volume : Measure (Point 2))).setIntegral_preimage_emb
    (MeasurableEquiv.neg (Point 2)).measurableEmbedding F cube
  have he : (Neg.neg ⁻¹' cube : Set (Point 2)) = cube := by
    ext t
    simp [cube]
  rwa [he] at h

/-- The sum over the mesh is close to the convolution. -/
theorem blur_error (hf : HasCompactSupport ⇑f) (hg : HasCompactSupport ⇑g) (hL : 0 ≤ L)
    (hl : ∀ x y, |f x - f y| ≤ L * ‖x - y‖) (y : Point 2) :
    |blur b f hf (probe g hg b.val) y - ∫ u, g u * f (y - u)| ≤ L * b.val * ∫ u, |g u| := by
  have hb : 0 < b.val := b.property
  obtain ⟨r,hr,hr'⟩ := hg.isCompact.isBounded.exists_pos_norm_le
  have hg₀ (z : Point 2) (hz : r < ‖z‖) : g z = 0 :=
    image_eq_zero_of_notMem_tsupport fun hm => (hr' z hm).not_gt hz
  let s := (finite_position_support b hf).toFinset
  obtain ⟨N,hN⟩ : ∃ N : ℕ, s ⊆ box N ∧ (‖y‖+r)/b.val + 1 ≤ N := by
    obtain ⟨N₁,h₁⟩ : ∃ N : ℕ, ∀ x ∈ s, ⌈‖x‖⌉₊ ≤ N := ⟨s.sup fun x => ⌈‖x‖⌉₊,fun x hx => Finset.le_sup (f := fun x : Site => ⌈‖x‖⌉₊) hx⟩
    obtain ⟨N₂,h₂⟩ := exists_nat_ge ((‖y‖+r)/b.val + 1)
    refine ⟨max N₁ N₂,fun x hx => mem_box_norm.mpr ?_,h₂.trans (Nat.cast_le.mpr (le_max_right ..))⟩
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr ((h₁ x hx).trans (le_max_left ..)))
  let S := box N
  let F (c w : Point 2) : ℝ := b.val^3 * f (b.val • c) * g (y - b.val • w)
  have hfar {w : Point 2} (hw : nearest w ∉ S) : g (y - b.val • w) = 0 := by
    refine hg₀ _ ?_
    have h₁ : (N:ℝ) < ‖nearest w‖ := by
      by_contra h
      exact hw (mem_box_norm.mpr (not_lt.mp h))
    have h₂ : ‖(nearest w : Site)‖ ≤ ‖w‖ + 1/2 := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
      have hy := norm_le_pi_norm w i
      rw [Real.norm_eq_abs, abs_le] at hy
      have hl := Int.lt_floor_add_one (w i + 1/2)
      have hu := Int.floor_le (w i + 1/2)
      change ‖⌊w i + 1/2⌋‖ ≤ _
      rw [Int.norm_eq_abs, abs_le]
      constructor <;> linarith [hy.1, hy.2]
    have h₃ : (‖y‖+r)/b.val < ‖w‖ := by linarith only [h₁,h₂,hN.2]
    rw [div_lt_iff₀ hb] at h₃
    have h₄ := norm_sub_norm_le (b.val • w) y
    rw [norm_smul,Real.norm_of_nonneg hb.le,norm_sub_rev] at h₄
    linarith only [h₃,h₄,mul_comm ‖w‖ b.val]
  have hcg : Continuous fun w : Point 2 => g (y - b.val • w) := g.continuous.comp (by fun_prop)
  have hig : Integrable fun w : Point 2 => g (y - b.val • w) :=
    (g.integrable.comp_sub_left y).comp_smul hb.ne'
  have hH : Continuous fun w : Point 2 => F w w :=
    (continuous_const.mul (f.continuous.comp (by fun_prop))).mul hcg
  obtain ⟨C,hC⟩ := hf.exists_bound_of_continuous f.continuous
  have hiH : Integrable fun w : Point 2 => F w w := by
    refine (hig.norm.const_mul (b.val^3 * C)).mono' hH.aestronglyMeasurable (.of_forall fun w => ?_)
    rw [norm_mul,norm_mul,Real.norm_of_nonneg (by positivity : 0 ≤ b.val^3)]
    gcongr
    exact hC _
  have hscale (G : Point 2 → ℝ) : (∫ w : Point 2, b.val^3 * G (b.val • w)) = ∫ v, G v := by
    have hd : Module.finrank ℝ (Point 2) = 3 := by simp [Point]
    rw [integral_const_mul,Measure.integral_comp_smul_of_nonneg volume _ _ (hR := hb.le),hd,
      smul_eq_mul,← mul_assoc,mul_inv_cancel₀ (pow_ne_zero 3 hb.ne'),one_mul]
  have h₁ : (∫ u, g u * f (y - u)) = ∑ x ∈ S, ∫ t in cube, F (Mesh.Grid.embed x + t) (Mesh.Grid.embed x + t) := by
    rw [← region_integral hiH,setIntegral_eq_integral_of_forall_compl_eq_zero fun w hw => ?_]
    · have := hscale fun v => f v * g (y - v)
      simp only [← mul_assoc] at this
      rw [this,← integral_sub_left_eq_self (fun v => f v * g (y - v)) volume y]
      refine integral_congr_ae (.of_forall fun u => ?_)
      dsimp only
      rw [sub_sub_cancel,mul_comm]
    exact mul_eq_zero_of_right _ (hfar fun h => hw (mem_region.mpr h))
  have h₂ : blur b f hf (probe g hg b.val) y =
      ∑ x ∈ S, ∫ t in cube, F (Mesh.Grid.embed x) (Mesh.Grid.embed x + t) := by
    rw [blur_apply,Finset.sum_subset hN.1 fun x _ hx => ?_]
    · refine Finset.sum_congr rfl fun x _ => ?_
      rw [integral_const_mul]
      refine congrArg₂ (· * ·) rfl ?_
      rw [Response.Cell.probe_apply,Response.Cell.average,← cube_neg]
      refine integral_congr_ae (.of_forall fun t => congrArg g ?_)
      rw [smul_add,smul_neg]
      change y - b.val • Mesh.Grid.embed x + -(b.val • t) = _
      abel
    have hz : f (position b x) = 0 := by
      by_contra h
      exact hx ((finite_position_support b hf).mem_toFinset.mpr h)
    rw [hz,mul_zero,zero_mul]
  have hc₁ (x : Site) : Continuous fun t : Point 2 => F (Mesh.Grid.embed x) (Mesh.Grid.embed x + t) :=
    continuous_const.mul (hcg.comp (by fun_prop))
  have hc₂ (x : Site) : Continuous fun t : Point 2 => F (Mesh.Grid.embed x + t) (Mesh.Grid.embed x + t) :=
    hH.comp (by fun_prop)
  have hon {G : Point 2 → ℝ} (hG : Continuous G) : IntegrableOn G cube :=
    hG.continuousOn.integrableOn_compact compact_cube
  let D (w : Point 2) : ℝ := L * b.val * (b.val^3 * |g (y - b.val • w)|)
  have hD : Continuous D := continuous_const.mul (continuous_const.mul hcg.abs)
  have hiD : Integrable D := (hig.norm.const_mul (b.val^3)).const_mul (L * b.val)
  rw [h₁,h₂,← Finset.sum_sub_distrib]
  have h₃ (x : Site) : |(∫ t in cube, F (Mesh.Grid.embed x) (Mesh.Grid.embed x + t)) -
      ∫ t in cube, F (Mesh.Grid.embed x + t) (Mesh.Grid.embed x + t)| ≤
        ∫ t in cube, D (Mesh.Grid.embed x + t) := by
    rw [← integral_sub (hon (hc₁ x)) (hon (hc₂ x)),← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le (hon (hD.comp (by fun_prop))) ?_
    filter_upwards [ae_restrict_mem compact_cube.measurableSet] with t ht
    have hs := hl (b.val • Mesh.Grid.embed x) (b.val • (Mesh.Grid.embed x + t))
    have hs' : ‖b.val • Mesh.Grid.embed x - b.val • (Mesh.Grid.embed x + t)‖ ≤ b.val := by
      rw [smul_add,sub_add_cancel_left,norm_neg]
      exact (Response.Cell.displacement ht b.val).trans_eq (abs_of_pos hb)
    have hs'' := hs.trans (mul_le_mul_of_nonneg_left hs' hL)
    change |b.val^3 * f _ * g _ - b.val^3 * f _ * g _| ≤ _
    rw [← sub_mul,← mul_sub,abs_mul,abs_mul,abs_of_pos (pow_pos hb 3)]
    unfold D
    rw [← mul_assoc,mul_comm (L * b.val)]
    gcongr
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun x _ => h₃ x).trans ?_)
  rw [← region_integral hiD]
  refine (setIntegral_le_integral hiD (.of_forall fun w => by unfold D; positivity)).trans_eq ?_
  unfold D
  rw [integral_const_mul,hscale (fun v => |g (y - v)|),integral_sub_left_eq_self (fun v => |g v|) volume y]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction
end
