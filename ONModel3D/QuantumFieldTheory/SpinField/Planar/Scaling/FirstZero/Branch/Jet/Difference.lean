module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Branch.Jet.Limit
import Mathlib.Analysis.Calculus.MeanValue

/-! A uniform oscillation bound for the first derivative controls its
difference quotients along every horizontal segment in a small disk.
The quotients are holomorphic along curves, as is their limit. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Branch

open Filter Metric
open scoped Topology

private theorem slope_bound {f : ℂ → ℂ} (hf : Differentiable ℂ f) {z t : ℂ} {r ε : ℝ}
    (hr : 0 < r) (ht : t ≠ 0) (ht' : ‖t‖ < r)
    (he : ∀ w ∈ ball z r, dist (deriv f w) (deriv f z) ≤ ε) :
    dist (deriv f z) ((f (z+t) - f z) / t) ≤ ε := by
  let g (w : ℂ) := f w - w * deriv f z
  have hd (w : ℂ) : HasDerivAt g (deriv f w - deriv f z) w := by
    simpa only [one_mul] using! (hf w).hasDerivAt.sub ((hasDerivAt_id' w).mul_const (deriv f z))
  have hz : z+t ∈ ball z r := by simpa [mem_ball,dist_eq_norm] using ht'
  have hb := (convex_ball z r).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := g) (f' := fun w => deriv f w - deriv f z) (C := ε)
    (fun w _ => (hd w).hasDerivWithinAt) (fun w hw => by rw [← dist_eq_norm]; exact he w hw)
    (mem_ball_self hr) hz
  have ha : (f (z+t) - f z) / t - deriv f z = (g (z+t) - g z) / t := by
    unfold g
    field_simp
    ring
  rw [dist_comm,dist_eq_norm,ha,norm_div,div_le_iff₀ (norm_pos_iff.mpr ht)]
  simpa only [add_sub_cancel_left] using hb

variable {H : Family}

private theorem jet_one_apply (H : Family) (p : ℂ × ℂ) :
    jet 1 H p = deriv (fun z => H (z,p.2)) p.1 :=
  congrFun iteratedDeriv_one p.1

private theorem quotient_limit (h : Entire H) :
    TendstoLocallyUniformly (fun (t : ℂ) (p : ℂ × ℂ) => (H (p.1+t,p.2) - H p) / t)
      (jet 1 H) (𝓝[≠] 0) := by
  refine Metric.tendstoLocallyUniformly_iff.mpr fun ε hε p => ?_
  obtain ⟨δ,hδ,hd⟩ := Metric.continuousAt_iff.mp
    ((continuous_jet_one h).continuousAt (x := p)) _ (half_pos (half_pos hε))
  have ht : ∀ᶠ t : ℂ in 𝓝[≠] 0, ‖t‖ < δ/2 := by
    simpa only [mem_ball,dist_zero_right] using
      (show ∀ᶠ t : ℂ in 𝓝[≠] 0, t ∈ ball 0 (δ/2) from
        nhdsWithin_le_nhds (ball_mem_nhds _ (half_pos hδ)))
  refine ⟨ball p (δ/2), ball_mem_nhds _ (half_pos hδ), ?_⟩
  filter_upwards [self_mem_nhdsWithin,ht] with t ht₀ ht' q hq
  rw [jet_one_apply]
  refine lt_of_le_of_lt (slope_bound (h.left q.2) (half_pos hδ) ht₀ ht' ?_) (half_lt_self hε)
  intro w hw
  have hw' : dist (w,q.2) q < δ/2 := by
    rw [Prod.dist_eq]
    exact max_lt (mem_ball.mp hw) ((dist_self q.2).trans_lt (half_pos hδ))
  have hp := (dist_triangle _ q p).trans_lt ((add_lt_add hw' (mem_ball.mp hq)).trans_eq
    (add_halves δ))
  have hq' := (mem_ball.mp hq).trans (half_lt_self hδ)
  have hb := (dist_triangle_right _ _ (jet 1 H p)).trans_lt
    ((add_lt_add (hd hp) (hd hq')).trans_eq (add_halves (ε/2)))
  simpa only [jet_one_apply] using hb.le

theorem entire_jet_one (h : Entire H) : Entire (jet 1 H) := by
  refine Entire.of_tendsto (fun t => ?_) (quotient_limit h)
  have hs : Entire (fun p => H (p.1+t,p.2)) := {
    continuous := h.continuous.comp ((continuous_fst.add continuous_const).prodMk continuous_snd)
    curve hU _ _ hu hv := h.curve hU (hu.add (differentiableOn_const t)) hv }
  exact (hs.sub h).div_const t

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Branch
