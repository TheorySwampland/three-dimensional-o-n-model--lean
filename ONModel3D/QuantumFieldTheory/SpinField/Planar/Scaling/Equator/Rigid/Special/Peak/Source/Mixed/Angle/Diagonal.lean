module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Angle.Parameter
import Mathlib.Tactic.Linarith

/-! Positivity of a real kernel only uses its germ. In the
diagonal chart this germ has a holomorphic representative
throughout the unit disk. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Angle

open Complex Filter Set
open scoped Classical Topology

theorem LocalPositive.congr {u v : ℝ → ℂ} (hu : LocalPositive u)
    (h : u =ᶠ[𝓝 (0:ℝ)] v) : LocalPositive v := by
  obtain ⟨δ,hδ,hp⟩ := hu
  obtain ⟨r,hr,he⟩ := Metric.mem_nhds_iff.mp h
  refine ⟨min δ (r/2),lt_min hδ (half_pos hr),?_⟩
  intro ι inst c x hx
  have hb (i : ι) := lt_min_iff.mp (hx i)
  have ha (i j : ι) : u (x i-x j) = v (x i-x j) := by
    apply he
    rw [Metric.mem_ball,dist_zero_right,Real.norm_eq_abs]
    exact (abs_sub ..).trans_lt (by linarith only [(hb i).2,(hb j).2])
  simpa only [ha] using hp ι c x fun i => (hb i).1

def tilt (f : ℂ → ℂ) (z : ℂ) := angular f (I*parameter z)/(1+z^2)^3

variable {f : ℂ → ℂ}

theorem Slice.tilt_analytic (h : Slice f) : AnalyticOnNhd ℂ (tilt f) (Metric.ball 0 1) := by
  intro z hz
  have hp : AnalyticAt ℂ (fun t => I*parameter t) z :=
    analyticAt_const.mul (parameter_analytic hz)
  exact ((h.holomorphic (mul_ne_zero I_ne_zero (parameter_ne hz))).comp (f := fun t => I*parameter t) hp).div
    ((analyticAt_const.add (analyticAt_id.pow 2)).pow 3) (pow_ne_zero _ (weight_ne hz))

theorem Slice.tilt_germ (h : Slice f) : diagonal f =ᶠ[𝓝 (0:ℝ)] fun x => tilt f x := by
  have hz : (0:ℂ) ∈ Metric.ball (0:ℂ) 1 := Metric.mem_ball_self one_pos
  have ht : Tendsto (fun x : ℝ => (x:ℂ)) (𝓝 0) (𝓝 0) := by
    simpa only [ofReal_zero] using Complex.continuous_ofReal.tendsto (0:ℝ)
  have hs : Tendsto (fun x : ℝ => I * parameter x) (𝓝 0) (𝓝 I) := by
    simpa only [Function.comp_def,parameter_zero,mul_one] using
      ((parameter_analytic hz).continuousAt.tendsto.comp ht).const_mul I
  have hn : ∀ᶠ z in 𝓝 I, 1 + z ≠ 0 :=
    (continuous_const.add continuous_id).continuousAt.eventually_ne (add_ne (by simp))
  filter_upwards [ht.eventually (Metric.ball_mem_nhds _ zero_lt_one),hs.eventually hn,
    hs.eventually h.cross] with x hx hu hv
  change right f (I*parameter x) = right f (-(I*parameter x)) at hv
  rw [diagonal,← diagonal_ratio hx hu,tilt,angular]
  split
  · rfl
  exact congrArg (· / (1+(x:ℂ)^2)^3) hv

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Angle
end
