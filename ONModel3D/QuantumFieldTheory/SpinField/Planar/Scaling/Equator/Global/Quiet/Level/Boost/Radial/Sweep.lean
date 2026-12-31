module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Boost.Radial.Ray
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-! A compact radial profile is the angular integral of a single initial reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost.Radial

open Critical Filter MeasureTheory Set Real NonGaussian
open Critical.Interaction (radius)
open Critical.Rotation (Plane)
open QFTInfra.Foundation (Point)
open Planar.Recovery.Plane (future)
open scoped Topology ContDiff

variable {d c Δ : ℝ} {n i : ℕ}

variable {Q : FieldLaw 2} {M : MomentFamily 2} {hm : RepresentsMoments Q M}
    {ψ χ : Plane → ℝ} {X Y : Lp ℝ 2 Q.toMeasure}
    (hu : Stress.UnitCovariance (Q.map fun w => c • w) Δ)
    {ht : ∀ θ, MeasurePreserving (tiltField θ) Q.toMeasure Q.toMeasure}

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p)

structure Datum (hu : Stress.UnitCovariance (Q.map fun w => c • w) Δ)
    (ht : ∀ θ, MeasurePreserving (tiltField θ) Q.toMeasure Q.toMeasure)
    (hm : RepresentsMoments Q M) (n : ℕ) where
  initial : Lp ℝ 2 Q.toMeasure
  sample : ℕ → Lp ℝ 2 Q.toMeasure
  reads : ∀ i, RayReading hm c (half (3-Δ) n i (π/2)) (sample i)
  limit : Tendsto sample atTop (𝓝 initial)
  sides : RayReading hm c (signed (3-Δ) n) (initial - Tangent.opposite ht initial)
  density : DensityReads hu (future.indicator (profile (3-Δ) n)) (Dyson.sweep ht initial)

theorem exists_datum (hm : RepresentsMoments Q M) (hΔ : Δ ∈ Ioo (0:ℝ) 1) (n : ℕ) :
    Nonempty (Datum hu (tilt_preserving hν hS hp hQ) hm n) := by
  let ht := tilt_preserving hν hS hp hQ
  let b := upper (3-Δ) n
  choose Z hZ using fun i => (b.window i).rays hν hS hp hQ hm c
  obtain ⟨x,hx⟩ := common hu hΔ (n := n) hZ
  have hm' : π/2 ∈ Ioo (0:ℝ) π := ⟨pi_div_two_pos,half_lt_self pi_pos⟩
  have hv : Reads hm c := fun _ => exists_ray hν hS hp hQ hm c
  refine ⟨x,fun i => Z i (π/2),fun i => hZ i (π/2),hx _ hm',
    signed_limit hu hΔ ht hv hm' (fun i => hZ i (π/2)) (hx _ hm'),1,b.cut,b.exhaust,?_⟩
  let F := fun i θ => Lp.compMeasurePreserving _ (ht θ) (Z i θ)
  have hc (i : ℕ) : Continuous (F i) := by
    have hh := (tilt_real_joint ht).comp
      (((b.window i).continuous_ray hu hΔ (bound _ _ _) (hZ i)).prodMk continuous_id)
    exact hh
  have he (i : ℕ) : (∫ θ in 0..π, F i θ) = reading hu (b.cut i) :=
    (b.window i).integral_ray hu hν hS hp hQ hΔ one_pos (bound _ _ _) (hZ i)
  simp_rw [← he]
  change Tendsto _ atTop (𝓝 (∫ θ in 0..π, Lp.compMeasurePreserving _ (ht θ) x))
  simp only [intervalIntegral.integral_of_le pi_pos.le,integral_Ioc_eq_integral_Ioo]
  refine tendsto_integral_of_dominated_convergence (fun _ => 1 * √(size Δ))
    (fun i => (hc i).aestronglyMeasurable) (integrable_const _) (fun i => .of_forall fun θ => ?_) ?_
  · change ‖Lp.compMeasurePreservingₗᵢ ℝ _ (ht θ) (Z i θ)‖ ≤ _
    rw [LinearIsometry.norm_map]
    exact RayReading.norm_le hu hΔ (hZ i θ) zero_le_one
      (leaf_nonneg (b.window i).window.2 _ _) (leaf_le (b.window i).window.2 (bound _ _ _) _ _)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
  exact ((Lp.compMeasurePreservingₗᵢ ℝ _ (ht θ)).continuous.tendsto x).comp (hx θ hθ)

theorem Datum.tame (a : Datum hu ht hm n)
    (hr : FirstZero.RegularLaw (Q.map fun w => c • w)) (hΔ : Δ ∈ Ioo (0:ℝ) 1) (i : ℕ) :
    Tame Q.toMeasure rate (√(size Δ + 1)) (a.sample i) := by
  have hs := add_pos_of_nonneg_of_pos (size_nonneg Δ) zero_lt_one
  have hw := ((upper (3-Δ) n).window i).window
  refine RayReading.tame hu hr hΔ (a.reads i) zero_le_one (leaf_nonneg hw.2 _ _)
    (leaf_le hw.2 (bound _ _ _) _ _) (sqrt_pos_of_pos hs) ?_
  rw [one_pow,one_mul,sq_sqrt hs.le]
  exact le_add_of_nonneg_right zero_le_one

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost.Radial
end
