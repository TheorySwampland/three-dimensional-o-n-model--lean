module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Definition
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Tactic.Linarith

/-! Smooth a finite-order test with a nonnegative normalized bump.
Differentiating the right argument retains its bounds through order four. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Lattice

open Critical MeasureTheory QFTInfra.Foundation
open ContinuousLinearMap (lsmul)
open scoped Convolution ContDiff

private theorem mollified_bound (b : ContDiffBump (0 : Point 2)) {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {f : Point 2 → E}
    (n : ℕ) (hf : ContDiff ℝ n f) (hc : HasCompactSupport f)
    (hb : ∀ x, ‖iteratedFDeriv ℝ n f x‖ ≤ 1) (x : Point 2) :
    ‖iteratedFDeriv ℝ n (b.normed volume ⋆[lsmul ℝ ℝ,volume] f) x‖ ≤ 1 := by
  induction n generalizing E with
  | zero =>
    simp only [norm_iteratedFDeriv_zero] at hb ⊢
    rw [MeasureTheory.convolution_def]
    refine (norm_integral_le_of_norm_le b.integrable_normed
      (.of_forall fun y => ?_)).trans_eq b.integral_normed
    rw [ContinuousLinearMap.lsmul_apply,norm_smul,
      Real.norm_of_nonneg (b.nonneg_normed y)]
    exact mul_le_of_le_one_right (b.nonneg_normed y) (hb _)
  | succ n ih =>
    have hf' : ContDiff ℝ 1 f := hf.of_le (by norm_cast; omega)
    have he : fderiv ℝ (b.normed volume ⋆[lsmul ℝ ℝ,volume] f) =
        (b.normed volume ⋆[lsmul ℝ ℝ,volume] fderiv ℝ f) := by
      funext y
      rw [(hc.hasFDerivAt_convolution_right (lsmul ℝ ℝ)
        b.integrable_normed.locallyIntegrable hf' y).fderiv]
      rfl
    rw [← norm_iteratedFDeriv_fderiv,he]
    refine ih (hf.fderiv_right (by simp)) (hc.fderiv ℝ) ?_
    exact fun y => by rw [norm_iteratedFDeriv_fderiv]; exact hb y

theorem mollify {f : Point 2 → ℝ} (hf : ContDiff ℝ 5 f)
    (hs : ∀ x, 3/2 ≤ ‖x‖ → f x = 0)
    (hb : ∀ n : ℕ, n ≤ 4 → ∀ x, ‖iteratedFDeriv ℝ n f x‖ ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : RealTest, (∀ x, 2 ≤ ‖x‖ → g x = 0) ∧
      (∀ n : ℕ, n ≤ 4 → ∀ x, ‖iteratedFDeriv ℝ n g x‖ ≤ 1) ∧
      (∀ x, |f x - g x| ≤ ε) := by
  have hc : HasCompactSupport f := exists_compact_iff_hasCompactSupport.mp
    ⟨Metric.closedBall 0 (3/2),isCompact_closedBall ..,fun x hx => hs x
      (le_of_not_ge fun hu => hx (by rwa [Metric.mem_closedBall,dist_zero_right]))⟩
  let δ := min ε (1/4)
  have hδ : 0 < δ := lt_min hε (by norm_num)
  let b : ContDiffBump (0 : Point 2) := ⟨δ/2,δ,half_pos hδ,half_lt_self hδ⟩
  let G := b.normed volume ⋆[lsmul ℝ ℝ,volume] f
  have hg : ContDiff ℝ ∞ G := b.hasCompactSupport_normed.contDiff_convolution_left _
    b.contDiff_normed hf.continuous.locallyIntegrable
  have hcg : HasCompactSupport G := b.hasCompactSupport_normed.convolution _ hc
  refine ⟨hcg.toSchwartzMap hg,fun x hx => ?_,fun n hn =>
    mollified_bound b n (hf.of_le (by norm_cast; omega)) hc (hb n hn),fun x => ?_⟩
  · change G x = 0
    refine Eq.trans (b.normed_convolution_eq_right ?_) (hs x (by linarith only [hx]))
    intro y hy
    rw [Metric.mem_ball,dist_eq_norm,norm_sub_rev] at hy
    change ‖x-y‖ < δ at hy
    rw [hs x (by linarith only [hx]),hs y (by
      linarith only [hx,hy,norm_le_norm_sub_add x y,show δ ≤ 1/4 from min_le_right _ _])]
  change |f x - G x| ≤ ε
  rw [← Real.dist_eq,dist_comm]
  refine b.dist_normed_convolution_le hf.continuous.aestronglyMeasurable ?_
  intro y hy
  have hD (z) : ‖fderiv ℝ f z‖ ≤ 1 := by
    rw [← norm_iteratedFDeriv_one]
    exact hb 1 (by decide) z
  have he := (convex_univ (𝕜 := ℝ) (E := Point 2)).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hf.differentiable (by norm_num) z) (fun z _ => hD z)
    (Set.mem_univ x) (Set.mem_univ y)
  rw [dist_eq_norm]
  rw [one_mul,← dist_eq_norm] at he
  exact he.trans ((Metric.mem_ball.mp hy).le.trans (min_le_left _ _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Lattice
