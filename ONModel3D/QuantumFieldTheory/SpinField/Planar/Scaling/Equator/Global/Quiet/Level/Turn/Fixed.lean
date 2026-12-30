module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Turn.Plane
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Cluster

/-! The uniform spherical source is invariant under rotations about the time
axis: its density depends on the radius only and the half space is kept. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level

open Critical Critical.Interaction Collision Filter MeasureTheory NonGaussian Set Matrix
open QFTInfra.Foundation (Point)
open Recovery.Plane (space project)
open Sphere (cut test half half_ae wave wave_ae state prepared source calibrate)
open scoped Topology

variable {μ : FieldLaw 2} {c Δ θ : ℝ}

theorem test_turn (d : ℝ) (n : ℕ) (y : Point 2) : test d n (turnMatrix θ *ᵥ y) = test d n y := by
  exact congrArg₂ (fun s u : ℝ => (1 + s^2/4)^(-d) * Real.smoothTransition ((n:ℝ) + 1 - s^2) *
    Real.smoothTransition (n*u - 1)) (Stress.Geometry.radius_mulVec (turnMatrix_orthogonal θ) y)
      (turnMatrix_time θ y)

theorem read_turn (n : ℕ) (w : Field 2) : Sphere.read c Δ n (turnField θ w) = Sphere.read c Δ n w := by
  change c * turnField θ w (componentTest 0 (test (3-Δ) n)) = c * w (componentTest 0 (test (3-Δ) n))
  rw [turnField_apply]
  refine congrArg (c * w ·) (SchwartzMap.ext fun y => ?_)
  rw [turnTest_apply]
  erw [componentTest_apply,componentTest_apply]
  rw [test_turn]

variable (h : Keeps μ (turnField θ)) (hu : Stress.UnitCovariance (μ.map fun ω => c • ω) Δ)
    (hm : FirstZero.RegularLaw (μ.map fun ω => c • ω)) (hΔ : Δ ∈ Ioo (0:ℝ) (3/2))

include h hΔ in
theorem half_turn : (half hu) ∘ turnField θ =ᵐ[μ.toMeasure] half hu := by
  obtain ⟨j,-,hj⟩ := half_ae hu hΔ
  filter_upwards [hj,h.preserving.quasiMeasurePreserving.ae hj] with w h₁ h₂
  exact tendsto_nhds_unique (h₂.congr fun n => read_turn (j n) w) h₁

theorem wave_turn (T : ℝ) : h.lift (wave hu hm hΔ T) = wave hu hm hΔ T := by
  apply Lp.ext
  filter_upwards [h.lift_ae (wave hu hm hΔ T),
    h.preserving.quasiMeasurePreserving.ae_eq_comp (wave_ae hu hm hΔ T),wave_ae hu hm hΔ T,
    half_turn h hu hΔ] with w h₁ h₂ h₃ h₄
  rw [h₁,h₂,h₃,Function.comp_apply]
  rw [Function.comp_apply] at h₄
  rw [h₄]

theorem state_turn (T : ℝ) : h.act (state hu hm hΔ T) = state hu hm hΔ T := by
  rw [state,map_smul]
  refine congrArg _ ?_
  rw [prepared,h.act_project,wave_turn]

/-- The source state of a cluster law is fixed by rotations of the field. -/
theorem source_turn {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hμ : μ ∈ clusterLaws ν S p) (hs : Scales μ Δ) (T : ℝ) :
    h.act (source hν hS hp hμ hs T) = source hν hS hp hμ hs T :=
  state_turn h _ _ _ T

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level
