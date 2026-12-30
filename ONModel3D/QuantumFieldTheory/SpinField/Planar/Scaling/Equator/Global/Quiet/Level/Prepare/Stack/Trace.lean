module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Stack.Approximate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Ray.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Tilt.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Angular disintegration of the field of a compact window away from
the time-zero plane. One first replaces all the traces by slabs at the
same resolution and then refines the angular grid. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Stack

open Critical Filter MeasureTheory Set Real NonGaussian
open Critical.Rotation (Plane)
open QFTInfra.Foundation (Point)
open Rigid.Special.Axis.Margin (slabTest)
open scoped Topology Matrix

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {Q : FieldLaw 2} {M : MomentFamily 2} {hm : RepresentsMoments Q M}
    {c Δ A R : ℝ} {n : ℕ} {f : RealTest} {Y : ℝ → Lp ℝ 2 Q.toMeasure}
    (hu : Stress.UnitCovariance (Q.map fun w => c • w) Δ)

theorem reading_tilt {θ : ℝ} (ht : MeasurePreserving (tiltField θ) Q.toMeasure Q.toMeasure)
    {f g : RealTest} (h : ∀ x, g x = f (tiltMatrix (-θ) *ᵥ x)) :
    Lp.compMeasurePreserving _ ht (reading hu f) = reading hu g := by
  apply Lp.ext
  refine (Lp.coeFn_compMeasurePreserving _ ht).trans
    ((ht.quasiMeasurePreserving.ae_eq_comp (reading_ae hu f)).trans ?_)
  refine (EventuallyEq.of_eq ?_).trans (reading_ae hu g).symm
  funext w
  change c * (tiltField θ w (componentTest 0 f)) = c * w (componentTest 0 g)
  rw [tiltField_apply]
  refine congrArg (c * ·) (congrArg w (SchwartzMap.ext fun x => ?_))
  rw [tiltTest_apply,componentTest_apply,componentTest_apply,h]

namespace Window

variable (h : Window n R f)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p)
    (hΔ : Δ ∈ Ioo (0:ℝ) 1) (hA : 0 < A) (hb : ∀ x, f x ≤ A * Sphere.weight (3-Δ) x)
    (hY : ∀ θ, RayReading hm c (leaf n f θ) (Y θ))

include h hν hS hp hQ in
theorem rays (hm : RepresentsMoments Q M) (c : ℝ) :
    ∃ Y : ℝ → Lp ℝ 2 Q.toMeasure, ∀ θ, RayReading hm c (leaf n f θ) (Y θ) := by
  choose Y hY using fun θ => exists_ray hν hS hp hQ hm c
    (leaf_smooth (f.smooth ⊤) n θ) (leaf_compact h.extent n θ)
  exact ⟨Y,hY⟩

include hu h hΔ hb hY

theorem continuous_ray : Continuous Y := by
  apply continuous_iff_continuousAt.mpr
  intro a
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine RayReading.dist_tendsto hu hΔ (A := A+A) hY (fun _ => hY a) ?_ ?_
  · intro θ p
    rw [add_mul]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_of_nonneg (leaf_nonneg h.window.2 _ _ _)]
      exact leaf_le h.window.2 hb _ _ _
    · rw [abs_of_nonneg (leaf_nonneg h.window.2 _ _ _)]
      exact leaf_le h.window.2 hb _ _ _
  · intro p
    have hc := leafPoint_continuous.comp
      (show Continuous (fun θ : ℝ => (θ,p)) from continuous_id.prodMk continuous_const)
    have he : Continuous fun θ => leaf n f θ p :=
      continuous_const.mul (f.continuous.comp hc)
    exact tendsto_sub_nhds_zero_iff.mpr (he.tendsto a)

include hν hS hp hQ hA

/-- Equal angular sums of the actual traces converge to the field reading. -/
theorem quad_ray :
    Tendsto (fun N => quad N (fun θ =>
      Lp.compMeasurePreserving _ (tilt_preserving hν hS hp hQ θ) (Y θ))) atTop (𝓝 (reading hu f)) := by
  let B := A * 2
  have hB : 0 < B := mul_pos hA two_pos
  have hg (θ : ℝ) (x : Plane) : |leaf n f θ x| ≤ B := by
    rw [abs_of_nonneg (leaf_nonneg h.window.2 _ _ _)]
    exact (leaf_le h.window.2 hb _ _ _).trans (mul_le_mul_of_nonneg_left
      ((le_abs_self _).trans (base_le (by linarith only [hΔ.2]) _)) hA.le)
  have hz (θ : ℝ) (x : Plane) (hx : R < ‖x‖) : leaf n f θ x = 0 := by
    by_contra hh
    have hr := h.extent _ (right_ne_zero_of_mul hh)
    rw [leafPoint_radius] at hr
    exact hx.not_ge hr
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  have hu' := RayReading.uniform hν hS hp hQ hm hu R
    (show 0 < ε/2/π/B from div_pos (div_pos (half_pos he) pi_pos) hB)
  have hl := eventually_curry_iff.mp (Metric.tendsto_nhds.mp
    (h.quad_limit hu ⟨hΔ.1,by linarith only [hΔ.2]⟩) _ (half_pos he))
  obtain ⟨m,hm',hl'⟩ := (hu'.and hl).exists
  filter_upwards [eventually_gt_atTop 0,hl'] with N hN hn
  refine (dist_triangle _ (quad N (fun θ => reading hu (h.test m θ))) _).trans_lt ?_
  have ht (θ : ℝ) (_ : θ ∈ Icc 0 π) :
      ‖Lp.compMeasurePreserving _ (tilt_preserving hν hS hp hQ θ) (Y θ) -
        reading hu (h.test m θ)‖ ≤ B * (ε/2/π/B) := by
    have htp := tilt_preserving hν hS hp hQ θ
    rw [← reading_tilt hu htp (h.test_rotated m θ),norm_sub_rev]
    change ‖Lp.compMeasurePreservingₗᵢ ℝ _ htp (reading hu (h.flatTest m θ)) -
      Lp.compMeasurePreservingₗᵢ ℝ _ htp (Y θ)‖ ≤ _
    rw [← map_sub,LinearIsometry.norm_map]
    exact hm' B _ (leaf_smooth (f.smooth ⊤) n θ) (leaf_compact h.extent n θ)
      _ (hY θ) hB.le (hg θ) (hz θ)
  have ht' := quad_le hN ht
  rw [mul_div_cancel₀ _ hB.ne',div_mul_cancel₀ _ pi_ne_zero] at ht'
  rw [dist_eq_norm]
  exact (add_lt_add_of_le_of_lt ht' hn).trans_eq (add_halves ε)

/-- The angular integral is exact. -/
theorem integral_ray :
    (∫ θ in 0..π, Lp.compMeasurePreserving _ (tilt_preserving hν hS hp hQ θ) (Y θ)) = reading hu f :=
  by
    have ht := tilt_preserving hν hS hp hQ
    let F := fun θ => Lp.compMeasurePreserving _ (ht θ) (Y θ)
    have hh := (tilt_real_joint ht).comp ((h.continuous_ray hu hΔ hb hY).prodMk continuous_id)
    have hc : Continuous F := hh
    exact tendsto_nhds_unique (quad_tendsto hc) (h.quad_ray hu hν hS hp hQ hΔ hA hb hY)

end Window
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Stack
