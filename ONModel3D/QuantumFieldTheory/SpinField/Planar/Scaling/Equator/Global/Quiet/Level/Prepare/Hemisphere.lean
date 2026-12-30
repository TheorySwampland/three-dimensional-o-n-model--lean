module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Hemisphere.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Ray.Action
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith

/-! The spherical upper source is the angular integral of a single
reading on the half plane. It is approximated by compact readings with
a common square exponential bound. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level

open Critical Filter MeasureTheory Set Real NonGaussian
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {Q : FieldLaw 2} {M : MomentFamily 2} {c Δ : ℝ}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p)
    (hm : RepresentsMoments Q M) (hu : Stress.UnitCovariance (Q.map fun w => c • w) Δ)

open Hemisphere in
theorem hemisphere_integral (hΔ : Δ ∈ Ioo (0:ℝ) 1)
    {Y : ℕ → ℝ → Lp ℝ 2 Q.toMeasure}
    (hY : ∀ n θ, RayReading hm c (leaf n (Sphere.test (3-Δ) n) θ) (Y n θ))
    {X : Lp ℝ 2 Q.toMeasure}
    (hX : ∀ θ ∈ Ioo 0 π, Tendsto (fun n => Y n θ) atTop (𝓝 X)) :
    (∫ θ in 0..π, Lp.compMeasurePreserving _ (tilt_preserving hν hS hp hQ θ) X) =
        Sphere.half hu := by
  have ht := tilt_preserving hν hS hp hQ
  let F := fun n θ => Lp.compMeasurePreserving _ (ht θ) (Y n θ)
  have hc (n : ℕ) : Continuous (F n) := by
    have hh := (tilt_real_joint ht).comp
      (((window (3-Δ) n).continuous_ray hu hΔ (bound (3-Δ) n) (hY n)).prodMk continuous_id)
    exact hh
  have he (n : ℕ) : (∫ θ in 0..π, F n θ) = Sphere.sample hu n := by
    refine ((window (3-Δ) n).integral_ray hu hν hS hp hQ hΔ one_pos (bound (3-Δ) n) (hY n)).trans ?_
    exact Lp.ext ((reading_ae hu _).trans (Sphere.sample_ae hu n).symm)

  refine tendsto_nhds_unique (f := fun n => ∫ θ in 0..π, F n θ) (l := atTop) ?_
    ((Sphere.sample_limit hu ⟨hΔ.1,by linarith only [hΔ.2]⟩).congr fun n => (he n).symm)
  simp only [intervalIntegral.integral_of_le pi_pos.le,integral_Ioc_eq_integral_Ioo]
  refine tendsto_integral_of_dominated_convergence (fun _ => 1 * √(size Δ))
    (fun n => (hc n).aestronglyMeasurable) (integrable_const _) (fun n => .of_forall fun θ => ?_) ?_
  · change ‖Lp.compMeasurePreservingₗᵢ ℝ _ (ht θ) (Y n θ)‖ ≤ _
    rw [LinearIsometry.norm_map]
    exact RayReading.norm_le hu hΔ (hY n θ) zero_le_one
      (leaf_nonneg (Sphere.valid _ _).2 _ _) (leaf_le (Sphere.valid _ _).2 (bound _ _) _ _)
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
    have hh := ((Lp.compMeasurePreservingₗᵢ ℝ _ (ht θ)).continuous.tendsto X).comp (hX θ hθ)
    exact hh

open Hemisphere in
theorem hemisphere_ray
    (hr : FirstZero.RegularLaw (Q.map fun w => c • w)) (hΔ : Δ ∈ Ioo (0:ℝ) 1) :
    ∃ (X : Lp ℝ 2 Q.toMeasure) (Z : ℕ → Lp ℝ 2 Q.toMeasure) (σ : ℝ), 0 < σ ∧
      (∀ n, RayReading hm c (leaf n (Sphere.test (3-Δ) n) (π/2)) (Z n)) ∧
      (∀ n, Tame Q.toMeasure rate σ (Z n)) ∧ Tendsto Z atTop (𝓝 X) ∧
      (∫ θ in 0..π, Lp.compMeasurePreserving _ (tilt_preserving hν hS hp hQ θ) X) =
        Sphere.half hu := by
  choose Y hY using fun n => (window (3-Δ) n).rays hν hS hp hQ hm c
  obtain ⟨X,hX⟩ := common hu hΔ hY
  have hs := add_pos_of_nonneg_of_pos (size_nonneg Δ) zero_lt_one
  refine ⟨X,fun n => Y n (π/2),√(size Δ + 1),sqrt_pos_of_pos hs,fun n => hY n (π/2),
    fun n => ?_,hX _ ⟨pi_div_two_pos,half_lt_self pi_pos⟩,?_⟩
  · refine RayReading.tame hu hr hΔ (hY n (π/2)) zero_le_one
      (leaf_nonneg (Sphere.valid _ _).2 _ _) (leaf_le (Sphere.valid _ _).2 (bound _ _) _ _)
      (sqrt_pos_of_pos hs) ?_
    rw [one_pow,one_mul,sq_sqrt hs.le]
    exact le_add_of_nonneg_right zero_le_one
  · exact hemisphere_integral hν hS hp hQ hm hu hΔ hY hX

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level
