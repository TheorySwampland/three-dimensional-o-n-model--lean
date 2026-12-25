module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Propagate.Kernel
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! The Laplacian of the inverse distance times a cutoff is the core at the pole and an
error at the cutoff. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Propagate

open InnerProductSpace Finset Metric
open scoped ContDiff Laplacian Topology

/-- The core of size `s` at `x`. -/
def core (s : ℝ) (x y : Space) : ℝ := (Δ newton) (s⁻¹ • y - s⁻¹ • x)

/-- The error of a cutoff. -/
def error (χ : Space → ℝ) (x y : Space) : ℝ :=
  (Δ χ) y * ‖y - x‖⁻¹ - 2 * (∑ i, slope χ i y * (y - x) i) * ‖y - x‖⁻¹^3

theorem scaled_norm {s : ℝ} (hs : 0 < s) (x y : Space) :
    ‖s⁻¹ • y - s⁻¹ • x‖ = s⁻¹ * ‖y - x‖ := by
  rw [← smul_sub,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hs).le]

theorem core_support {s : ℝ} (hs : 0 < s) {x y : Space} (hy : core s x y ≠ 0) : ‖y - x‖ ≤ s := by
  by_contra h
  refine hy (core_far ?_)
  rw [scaled_norm hs,inv_mul_eq_div,one_lt_div hs]
  exact not_le.mp h

theorem core_tsupport {s : ℝ} (hs : 0 < s) (x : Space) : tsupport (core s x) ⊆ closedBall x s :=
  closure_minimal (fun y hy => by
    rw [mem_closedBall,dist_eq_norm]; exact core_support hs hy) isClosed_closedBall

theorem core_window {s : ℝ} (hs : 0 < s) (x : Space) : Smooth (core s x) :=
  ⟨core_smooth.smooth.comp ((contDiff_const_smul _).sub contDiff_const),
    (isCompact_closedBall x s).of_isClosed_subset (isClosed_tsupport _) (core_tsupport hs x)⟩

/-- A cutoff is constant near the inner ball. -/
theorem cutoff_flat {x₀ y : Space} (χ : ContDiffBump x₀) (hy : ‖y - x₀‖ < χ.rIn) :
    (Δ (χ : Space → ℝ)) y = 0 ∧ ∀ i, slope χ i y = 0 := by
  have h1 : (χ : Space → ℝ) =ᶠ[𝓝 y] fun _ => 1 := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_iff_norm.mpr hy)] with u hu
    exact χ.one_of_mem_closedBall (ball_subset_closedBall hu)
  refine ⟨?_,fun i => ?_⟩
  · rw [(laplacian_congr_nhds h1).eq_of_nhds]
    simp
  · unfold slope
    rw [h1.fderiv_eq]
    simp

theorem cutoff_split {x₀ x : Space} (χ : ContDiffBump x₀) {s : ℝ} (hs : 0 < s)
    (hx : ‖x - x₀‖ + s < χ.rIn) :
    (Δ fun y => χ y * newton (s⁻¹ • y - s⁻¹ • x)) =
      ((s⁻¹)^2 • core s x + s • error χ x : Space → ℝ) := by
  have hn : ContDiff ℝ ∞ fun y => newton (s⁻¹ • y - s⁻¹ • x) :=
    newton_smooth.comp ((contDiff_const_smul _).sub contDiff_const)
  funext y
  rw [laplace_mul χ.contDiff hn,laplace_affine newton_smooth]
  change _ = (s⁻¹)^2 * core s x y + s * error χ x y
  unfold error
  rcases lt_or_ge ‖y - x₀‖ χ.rIn with hy | hy
  · have h1 : χ y = 1 := χ.one_of_mem_closedBall (mem_closedBall_iff_norm.mpr hy.le)
    obtain ⟨h3,h2⟩ := cutoff_flat χ hy
    simp only [h1,h2,h3,zero_mul,sum_const_zero,mul_zero,sub_zero,add_zero,one_mul]
    rfl
  · have hd : s < ‖y - x‖ := by
      have := norm_sub_le_norm_sub_add_norm_sub y x x₀
      linarith
    have h0 : ‖y - x‖ ≠ 0 := by linarith
    have h1 : 1 < ‖s⁻¹ • y - s⁻¹ • x‖ := by
      rw [scaled_norm hs,inv_mul_eq_div,one_lt_div hs]; exact hd
    have h2 : core s x y = 0 := core_far h1
    have h3 : (Δ newton) (s⁻¹ • y - s⁻¹ • x) = 0 := core_far h1
    rw [h2,h3,newton_far h1.le,scaled_norm hs]
    have h4 (i : Fin 3) : slope (fun y => newton (s⁻¹ • y - s⁻¹ • x)) i y =
        -s * ((y - x) i * ‖y - x‖⁻¹^3) := by
      rw [slope_affine newton_smooth]
      simp only
      rw [slope_newton h1,scaled_norm hs]
      simp only [PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul]
      field_simp
    have h5 : ∑ i, slope χ i y * slope (fun y => newton (s⁻¹ • y - s⁻¹ • x)) i y =
        -s * ((∑ i, slope χ i y * (y - x) i) * ‖y - x‖⁻¹^3) := by
      rw [sum_mul,mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [h4]
      ring
    rw [h5,mul_inv,inv_inv]
    ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Propagate
end
