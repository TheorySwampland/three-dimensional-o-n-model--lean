module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Branch.Basic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Branch.Meet
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Branch.Contraction

/-! The neighborhoods of common zeros of two families may shrink with
the index. An affine limit with nonzero slope provides a fixed disk of
holomorphic graphs on which the second family must still vanish. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Branch

open Filter Metric
open scoped Topology

variable {ι : Type*} {L : Filter ι} {F G : ι → Family} {H : Family} {z : ℂ}
  {f g : ℂ → ℂ}

private theorem cylinder (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (hz : f z = 0) (hne : g z ≠ 0) (ht : TendstoLocallyUniformly F (affine f g) L) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ i in L, ∀ w ∈ ball z r, ∀ u : ℂ, ‖u‖ ≤ 2 →
      ‖F i (w,u) - u * g z‖ ≤ ‖g z‖ / 4 := by
  have hp := norm_pos_iff.mpr hne
  obtain ⟨r, hr, h⟩ := Metric.mem_nhds_iff.mp
    ((((hf.continuous.tendsto z).norm.eventually_le_const
      (show ‖f z‖ < ‖g z‖ / 16 by rw [hz,norm_zero]; positivity)).and
      (Metric.tendsto_nhds.mp (hg.continuous.tendsto z) (‖g z‖/16) (by positivity))) :
      {w | ‖f w‖ ≤ ‖g z‖/16 ∧ dist (g w) (g z) < ‖g z‖/16} ∈ 𝓝 z)
  have hK := (isCompact_closedBall z r).prod (isCompact_closedBall (0 : ℂ) 2)
  have hu := (tendstoLocallyUniformly_iff_forall_isCompact.mp ht _ hK)
  refine ⟨r, hr, ?_⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu (‖g z‖/16) (by positivity)] with i hi w hw u h2
  obtain ⟨h₁,h₃⟩ := h hw
  have h₄ := hi (w,u) ⟨ball_subset_closedBall hw, mem_closedBall_zero_iff.mpr h2⟩
  rw [dist_comm,dist_eq_norm, affine] at h₄
  rw [dist_eq_norm] at h₃
  calc
    _ = ‖(F i (w,u) - (f w + u*g w)) + f w + u * (g w - g z)‖ := by congr 1; ring
    _ ≤ ‖F i (w,u) - (f w + u*g w)‖ + ‖f w‖ + ‖u * (g w - g z)‖ :=
      (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    _ ≤ _ := by
      rw [norm_mul]
      linarith only [h₁,h₄,mul_le_mul h2 h₃.le (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 2)]

private theorem graph_value (ht : TendstoLocallyUniformly F (affine f g) L)
    (hu : TendstoLocallyUniformly G H L) (hh : Entire H) {w : ℂ} (hne : g w ≠ 0)
    (h : ∀ᶠ i in L, ∃ u : ℂ, ‖u‖ ≤ 1 ∧ F i (w,u) = 0 ∧ G i (w,u) = 0)
    [L.NeBot] : H (w, -f w / g w) = 0 := by
  obtain ⟨u,he⟩ := Filter.eventually_iff_exists_mem.mp h
  choose s hs using fun i : u => he.2 _ i.property
  classical
  let t (i : ι) := if hi : i ∈ u then s ⟨i,hi⟩ else 0
  have hd : ∀ᶠ i in L, ‖t i‖ ≤ 1 ∧ F i (w,t i) = 0 ∧ G i (w,t i) = 0 := by
    filter_upwards [show u ∈ L from he.1] with i hi
    simpa only [t,dite_eq_left hi] using hs ⟨i,hi⟩
  have hK := (isCompact_singleton (x := w)).prod (isCompact_closedBall (0 : ℂ) 1)
  have htu : Tendsto (fun i => f w + t i * g w) L (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp
      (tendstoLocallyUniformly_iff_forall_isCompact.mp ht _ hK) ε hε, hd] with i hi hi'
    simpa only [hi'.2.1,affine] using hi (w,t i) ⟨rfl,mem_closedBall_zero_iff.mpr hi'.1⟩
  have hlim : Tendsto t L (𝓝 (-f w / g w)) := by
    have heq := (htu.sub_const (f w)).div_const (g w)
    rw [zero_sub] at heq
    exact heq.congr fun i => by rw [add_sub_cancel_left, mul_div_cancel_right₀ _ hne]
  have hth := (hh.continuous.tendsto (w, -f w / g w)).comp (tendsto_const_nhds.prodMk_nhds hlim)
  have hc : Tendsto (fun i => G i (w,t i)) L (𝓝 (H (w,-f w / g w))) := by
    refine hth.congr_dist (Metric.tendsto_nhds.mpr fun ε hε => ?_)
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp
      (tendstoLocallyUniformly_iff_forall_isCompact.mp hu _ hK) ε hε, hd] with i hi hi'
    rw [Real.dist_eq,sub_zero,abs_of_nonneg dist_nonneg]
    exact hi (w,t i) ⟨rfl,mem_closedBall_zero_iff.mpr hi'.1⟩
  exact tendsto_nhds_unique_of_eventuallyEq hc tendsto_const_nhds (hd.mono fun _ h' => h'.2.2)

theorem affine_limit [L.NeBot] (he : ∀ i, Entire (F i)) (hd : ∀ i, Entire (G i))
    (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (hz : f z = 0) (hne : g z ≠ 0) (hb : ∀ i, F i (z,0) = 0)
    (ht : TendstoLocallyUniformly F (affine f g) L)
    (hu : TendstoLocallyUniformly G H L)
    (hm : ∀ i, Meets (F i) (G i) z) :
    ∀ w, g w ≠ 0 → H (w, -f w / g w) = 0 := by
  have hh := Entire.of_tendsto hd hu
  obtain ⟨r,hr,hc⟩ := cylinder hf hg hz hne ht
  refine continue_graph hh hf hg hne ?_
  filter_upwards [ball_mem_nhds z hr, hg.continuous.continuousAt.eventually_ne hne] with w hw hn
  refine graph_value ht hu hh hn ?_
  filter_upwards [hc] with i hi
  obtain ⟨s,hs⟩ := contraction (he i) hne hi
  exact ⟨s w,(hs.2 w hw).1,(hs.2 w hw).2.1,(hm i).graph (hd i) (hb i) hr hs w hw⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Branch
