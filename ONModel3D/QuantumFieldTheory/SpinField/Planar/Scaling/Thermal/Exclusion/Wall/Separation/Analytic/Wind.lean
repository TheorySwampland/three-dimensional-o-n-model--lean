module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Analytic.PhysicalFlux
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Analytic.Vertical

/-! The transported velocity has the prescribed germ at each
insertion. Its support stays a positive distance from the boundary
of the available physical test region. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Analytic.Parallel

open Filter QFTInfra.Foundation
open scoped Topology ContDiff
open Delete.Exterior.Shell (base cutoff inside cutoff_constant fraction_pos)
open Delete.Exterior.Packing (radius_pos)
open Delete.Exterior.Packing renaming sites → insertionSites

variable {o : Point 2} {r t : ℝ}

theorem Deformation.wind_zero (h : Deformation r t) (s : Marks)
    {x : Point 2} (hx : 80*r ≤ dist x o) :
    wind o r t s x = 0 := by
  have hr := h.positive
  have hn : 71 ≤ ‖returnTo o r t x‖ := by
    by_contra! h'
    have hh := near_origin hr h.small o (show ‖returnTo o r t x‖ ≤ 75 by linarith)
    rw [h.right] at hh
    linarith
  rw [wind,Delete.Exterior.Shell.outside hn,sub_self]

theorem Deformation.wind_origin (h : Deformation r t) (o : Point 2) (s : Marks) :
    wind o r t s =ᶠ[𝓝 (travel o r t 0)] fun _ => 1 := by
  have ht := (h.smooth_return o).continuous.tendsto (travel o r t 0)
  rw [h.left] at ht
  filter_upwards [ht.eventually (Metric.ball_mem_nhds 0 (by norm_num : (0:ℝ)<59))] with x hx
  rw [dist_zero_right] at hx
  rw [wind,inside hx.le,sub_zero]

theorem Deformation.wind_stored (h : Deformation r t) (o : Point 2) (s : Marks)
    (k : Fin s.length) :
    wind o r t s =ᶠ[𝓝 (travel o r t (s.get k).1)] fun _ => 1 - base (s.get k).1 := by
  let y := (s.get k).1
  have hy : y ∈ insertionSites s := by
    simp only [insertionSites,List.mem_toFinset]
    exact List.mem_map.mpr ⟨s.get k,List.get_mem _ _,rfl⟩
  have ht := (h.smooth_return o).continuous.tendsto (travel o r t y)
  rw [h.left] at ht
  have hn := cutoff_constant hy (show dist y y < _ from
    (dist_self _).trans_lt (mul_pos fraction_pos (radius_pos _ _)))
  filter_upwards [ht.eventually hn] with x hx
  exact congrArg (1-·) hx

namespace Experiment

variable {ι : Type*} {Z : Experiment ι} {s : Marks} {l : Filter ι}
    {A B C : ℝ} {p d : ℕ}

structure Flat (Z : Experiment ι) (s : Marks) (t : ℝ) (v : Fin (s.length+2) → ℝ)
    (f : Point 2 → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  outer : ∀ x, 80*Z.unit ≤ dist x Z.origin → f x = 0
  localize : ∀ k, f =ᶠ[𝓝 (Z.site s t k)] fun _ => v k

theorem Fits.wind (h : Z.Fits l p d A B C) (ht : Deformation Z.unit t) (s : Marks) :
    Z.Flat s t (rate s) (Parallel.wind Z.origin Z.unit t s) := by
  refine ⟨ht.wind_smooth _ _,fun _ hx => ht.wind_zero s hx,?_⟩
  intro k
  cases k using Fin.cases with
  | zero => exact ht.wind_origin _ _
  | succ k =>
    cases k using Fin.cases with
    | zero =>
      have he : 80*Z.unit < dist Z.fixed Z.origin := by
        rw [dist_comm]
        linarith only [h.positive,h.gap]
      filter_upwards [((continuous_id.dist (continuous_const (y := Z.origin))).tendsto Z.fixed).eventually_const_lt he]
        with x hx
      exact ht.wind_zero s hx.le
    | succ k =>
      simp only [site,rate,Parallel.join,Fin.cons_succ]
      exact ht.wind_stored _ _ _

end Experiment
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Analytic.Parallel
end
