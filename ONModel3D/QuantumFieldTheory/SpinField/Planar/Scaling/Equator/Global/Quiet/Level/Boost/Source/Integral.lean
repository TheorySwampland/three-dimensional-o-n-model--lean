module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Boost.Source.Support
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith

/-! Disintegrate the compact field into a continuous family of
rays. The angular endpoint issue is confined to a null set. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost.Source

open Critical Filter MeasureTheory Set Real NonGaussian
open Critical.Interaction (radius)
open Critical.Rotation (Plane)
open QFTInfra.Foundation (Point)
open Recovery.Plane (future)
open scoped Topology ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {Q : FieldLaw 2} {M : MomentFamily 2} {hm : RepresentsMoments Q M}
    {c Δ A B σ : ℝ} {F : Point 2 → ℝ} {Y : ℝ → Lp ℝ 2 Q.toMeasure}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p)
    (hu : Stress.UnitCovariance (Q.map fun w => c • w) Δ)
    (hΔ : Δ ∈ Ioo (0:ℝ) 1)

namespace Interior

variable (h : Interior F) (ha : Upper (3-Δ) A F)
    (hY : ∀ θ, RayReading hm c (leaf 1 F θ) (Y θ))

include hν hS hp hQ h in
theorem rays (hm : RepresentsMoments Q M) (c : ℝ) :
    ∃ Y : ℝ → Lp ℝ 2 Q.toMeasure, ∀ θ, RayReading hm c (leaf 1 F θ) (Y θ) := by
  obtain ⟨R,_,hr⟩ := extent h.compact
  choose Y hy using fun θ => exists_ray hν hS hp hQ hm c
    (leaf_smooth h.smooth 1 θ) (leaf_compact hr 1 θ)
  exact ⟨Y,hy⟩

include hu hΔ ha hY h

theorem continuous : Continuous Y := by
  apply continuous_iff_continuousAt.mpr
  intro a
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine RayReading.dist_tendsto hu hΔ (A := A+A) hY (fun _ => hY a) ?_ ?_
  · intro θ p
    rw [add_mul]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_of_nonneg (leaf_nonneg ha.nonneg _ _ _)]
      exact leaf_le ha.nonneg ha.le _ _ _
    rw [abs_of_nonneg (leaf_nonneg ha.nonneg _ _ _)]
    exact leaf_le ha.nonneg ha.le _ _ _
  intro p
  have hc := leafPoint_continuous.comp
    (show Continuous (fun θ : ℝ => (θ,p)) from continuous_id.prodMk continuous_const)
  have he : Continuous fun θ => leaf 1 F θ p :=
    continuous_const.mul (h.smooth.continuous.comp hc)
  exact tendsto_sub_nhds_zero_iff.mpr (he.tendsto a)

theorem limit {Z : ℕ → ℝ → Lp ℝ 2 Q.toMeasure}
    (hZ : ∀ n θ, RayReading hm c (leaf n (ha.cut n) θ) (Z n θ))
    (hb : ∀ n x, ha.cut n x ≤ A * Sphere.weight (3-Δ) x)
    (θ : ℝ) (hθ : θ ∈ Ioo 0 π) : Tendsto (fun n => Z n θ) atTop (𝓝 (Y θ)) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine RayReading.dist_tendsto hu hΔ (A := A+A) (fun n => hZ n θ) (fun _ => hY θ) ?_ ?_
    · intro n p
      rw [add_mul]
      refine (abs_sub _ _).trans (add_le_add ?_ ?_)
      · rw [abs_of_nonneg (leaf_nonneg (ha.window n).window.2 _ _ _)]
        exact leaf_le (ha.window n).window.2 (hb n) _ _ _
      rw [abs_of_nonneg (leaf_nonneg ha.nonneg _ _ _)]
      exact leaf_le ha.nonneg ha.le _ _ _
    exact fun p => tendsto_sub_nhds_zero_iff.mpr (tendsto_const_nhds.congr' ((h.leaf_eventually θ hθ p ha).mono fun _ e => e.symm))

include hν hS hp hQ

set_option maxHeartbeats 1800000 in
theorem integral (hA : 0 < A) {x : Lp ℝ 2 Q.toMeasure}
    (hx : DensityReads hu (future.indicator F) x) :
    (∫ θ in 0..π, Lp.compMeasurePreserving _ (tilt_preserving hν hS hp hQ θ) (Y θ)) = x := by
  choose Z hZ using fun n => (ha.window n).rays hν hS hp hQ hm c
  have ht := tilt_preserving hν hS hp hQ
  let U := fun n θ => Lp.compMeasurePreserving _ (ht θ) (Z n θ)
  have hb (n : ℕ) (x : Point 2) : ha.cut n x ≤ A * Sphere.weight (3-Δ) x :=
    (mul_le_of_le_one_right (ha.nonneg x) (curb_le n x)).trans (ha.le x)
  have hc (n : ℕ) : Continuous (U n) := by
    have hh := (tilt_real_joint ht).comp
      (((ha.window n).continuous_ray hu hΔ (hb n) (hZ n)).prodMk continuous_id)
    exact hh
  have he (n : ℕ) : (∫ θ in 0..π, U n θ) = reading hu (ha.cut n) :=
    (ha.window n).integral_ray hu hν hS hp hQ hΔ hA (hb n) (hZ n)
  have hl := Interior.limit hu hΔ h ha hY hZ hb
  refine tendsto_nhds_unique (f := fun n => ∫ θ in 0..π, U n θ) (l := atTop) ?_
    ((hx.limit ⟨hΔ.1,by linarith only [hΔ.2]⟩ ha.exhaust).congr fun n => (he n).symm)
  simp only [intervalIntegral.integral_of_le pi_pos.le,integral_Ioc_eq_integral_Ioo]
  refine tendsto_integral_of_dominated_convergence (fun _ => A * √(size Δ))
    (fun n => (hc n).aestronglyMeasurable) (integrable_const _) (fun n => .of_forall fun θ => ?_) ?_
  · change ‖Lp.compMeasurePreservingₗᵢ ℝ _ (ht θ) (Z n θ)‖ ≤ _
    rw [LinearIsometry.norm_map]
    exact RayReading.norm_le hu hΔ (hZ n θ) hA.le
      (leaf_nonneg (ha.window n).window.2 _ _) (leaf_le (ha.window n).window.2 (hb n) _ _)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
  exact ((Lp.compMeasurePreservingₗᵢ ℝ _ (ht θ)).continuous.tendsto _).comp (hl θ hθ)

end Interior

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost.Source
end
