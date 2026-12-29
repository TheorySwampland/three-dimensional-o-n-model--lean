module

public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import Mathlib.Tactic.Linarith

/-! Cauchy's estimate on a disk gives interior control common to the tail.
The pointwise limit inherits this estimate on the same disk. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Arc

open Filter Set Metric
open scoped Topology

private theorem high {r : ℝ} {x y : ℂ} (hx : 2*r ≤ x.im) (hy : y ∈ ball x r) :
    r < y.im := by
  have h := Complex.abs_im_le_norm (x-y)
  rw [Complex.sub_im,← dist_eq_norm,dist_comm] at h
  linarith only [hx,mem_ball.mp hy,(le_abs_self _).trans h]

private theorem estimate {f : ℂ → ℂ} {C r : ℝ} {x y : ℂ}
    (hf : Differentiable ℂ f) (hr : 0 < r) (hx : 2*r ≤ x.im)
    (hb : ∀ z : ℂ, 0 ≤ z.im → ‖f z‖ ≤ C) (hy : y ∈ ball x r) :
    dist (f y) (f x) ≤ C/r * dist y x := by
  have hd (z : ℂ) (hz : z ∈ ball x r) : ‖deriv f z‖ ≤ C/r := by
    refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr hf.diffContOnCl
      (fun w hw => hb w ?_)
    have h := Complex.abs_im_le_norm (z-w)
    rw [Complex.sub_im,← dist_eq_norm,dist_comm,mem_sphere.mp hw] at h
    linarith only [high hx hz,(le_abs_self _).trans h]
  rw [dist_eq_norm,dist_eq_norm]
  exact Convex.norm_image_sub_le_of_norm_deriv_le (fun z _ => hf z) hd
    (convex_ball x r) (mem_ball_self hr) hy

theorem uniform_of_bounded {ι : Type*} {l : Filter ι} [l.NeBot]
    {f : ι → ℂ → ℂ} {F : ℂ → ℂ} {C : ℝ}
    (hf : ∀ i, Differentiable ℂ (f i)) (_hc : 0 ≤ C)
    (hb : ∀ᶠ i in l, ∀ z : ℂ, 0 ≤ z.im → ‖f i z‖ ≤ C)
    (hl : ∀ z : ℂ, 0 < z.im → Tendsto (fun i => f i z) l (𝓝 (F z))) :
    ∀ K : Set ℂ, IsCompact K → K ⊆ {z : ℂ | 0 < z.im} → TendstoUniformlyOn f F l K := by
  intro K hK h
  rw [← tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK,
    Metric.tendstoLocallyUniformlyOn_iff]
  intro ε hε x hx
  have hp : 0 < x.im := h hx
  let r := x.im/2
  have hr : 0 < r := half_pos hp
  have he : 2*r ≤ x.im := (two_mul _).trans_le (add_halves _).le
  have hj : {y : ℂ | C/r * dist y x < ε/3} ∈ 𝓝 x :=
    (isOpen_lt (continuous_const.mul (continuous_id.dist continuous_const)) continuous_const).mem_nhds
      (by simpa using (div_pos hε (by norm_num : (0:ℝ) < 3)))
  refine ⟨_,mem_nhdsWithin_of_mem_nhds (inter_mem (ball_mem_nhds x hr) hj),?_⟩
  filter_upwards [hb,Metric.tendsto_nhds.mp (hl x hp) (ε/3) (by positivity)]
    with i hi hi' y hy
  have h₁ := estimate (hf i) hr he hi hy.1
  have h₂ : dist (F y) (F x) ≤ C/r * dist y x :=
    le_of_tendsto ((hl y (hr.trans (high he hy.1))).dist (hl x hp))
      (hb.mono fun j hj => estimate (hf j) hr he hj hy.1)
  have hd : C/r * dist y x < ε/3 := hy.2
  have h₃ := dist_triangle (F y) (F x) (f i y)
  have h₄ := dist_triangle (F x) (f i x) (f i y)
  rw [dist_comm (F x) (f i x),dist_comm (f i x) (f i y)] at h₄
  linarith only [h₁,h₂,hi',hd,h₃,h₄]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Arc
