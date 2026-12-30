module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Motion.Source.Transport
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Motion.Path.Conjugate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Hemisphere.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Vector
import Mathlib.Tactic.Ring

/-! The spherical density is fixed by every great-circle inversion.
This is an invariance of the vector, including the vacuum normalization,
for every value of the source. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Disk

open Critical Critical.Interaction Filter MeasureTheory Set
open QFTInfra.Foundation (Point)
open Planar.Recovery.Plane (space project future past halfSpace recordSpace)
open Planar.Recovery.Plane.Footprint (planeLift)
open scoped Topology
open NonGaussian (betaChi)
open Sphere (half wave state source)

variable {Q : FieldLaw 2} {Δ s c : ℝ}
    (hd : Scales Q Δ) (hc : Stress.ConformalLaw Q Δ)
    (hm : halfSpace Q future ⊓ halfSpace Q past = recordSpace Q)
    (hu : Stress.UnitCovariance (Q.map fun ω => c • ω) Δ)
    (hQ : FirstZero.RegularLaw (Q.map fun ω => c • ω)) (hΔ : Δ ∈ Ioo (0:ℝ) (3/2))

include hΔ in
theorem half_reads :
    DensityReads hu (future.indicator (Sphere.weight (3-Δ))) (half hu) := by
  let F := Hemisphere.upper (3-Δ)
  refine ⟨1,F.cut,F.exhaust,(Sphere.sample_limit hu hΔ).congr fun n => ?_⟩
  refine Lp.ext ((Sphere.sample_ae hu n).trans ?_)
  rw [show F.cut n = Sphere.test (3-Δ) n from (Hemisphere.test_eq _ _).symm]
  exact (reading_ae hu (Sphere.test (3-Δ) n)).symm

theorem plane_radius (w : ℂ) : radius (planeLift w)^2 = ‖w‖^2 := by
  rw [radius,Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),Fin.sum_univ_three,
    Complex.sq_norm,Complex.normSq_apply]
  simp [planeLift,sq]

theorem great_weight (d : ℝ) (w : ℂ) (h : s^2 = 4 + ‖w‖^2) :
    ∀ x ∈ future, Sphere.weight d x = factor w s x ^ d * Sphere.weight d (turn w s x) := by
  intro x hx
  have he : factor w s x = Sphere.factor (planeLift w) x := by
    rw [factor,h,← plane_radius]
    rfl
  have ht : turn w s x = Sphere.turn (planeLift w) x := by rw [turn,he,Sphere.turn_affine]
  rw [ht,he,mul_comm]
  exact (Sphere.weight_turn d (sub_ne_zero.mp (off_centre w hx))).symm

theorem state_fixed (w : ℂ) (hs : 0 < s) (h : s^2 = 4 + ‖w‖^2) (T : ℝ) :
    lawCircle hd hc hm w hs (state hu hQ hΔ T) = state hu hQ hΔ T := by
  have hx := half_reads hu hΔ
  have hr := transfer hd hc hm hu hΔ w hs (Hemisphere.upper _) (Hemisphere.upper _)
    (great_weight _ _ h) hx hx
  rw [state,map_smul]
  exact congrArg _ (hr.project (f := fun x => (Real.exp (T*x) : ℂ)) (by fun_prop)
    (Sphere.wave_ae hu hQ hΔ T) (Sphere.wave_ae hu hQ hΔ T))

theorem state_real (T : ℝ) :
    (Path.recordStar Q).act (state hu hQ hΔ T) = state hu hQ hΔ T := by
  rw [state,map_smulₛₗ,Complex.conj_ofReal,Sphere.prepared,Path.recordStar_project]
  refine congrArg _ (congrArg (project Q) (Lp.ext ?_))
  refine (Rigid.Special.Axis.Dilation.Reality.square_ae _ _).trans ?_
  filter_upwards [Sphere.wave_ae hu hQ hΔ T] with x hx
  rw [hx,Complex.conj_ofReal]

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hpQ : Q ∈ clusterLaws ν S p)

theorem source_fixed (w : ℂ) (hs : 0 < s) (h : s^2 = 4 + ‖w‖^2) (T : ℝ) :
    lawCircle hd hc hm w hs (source hν hS hp hpQ hd T) = source hν hS hp hpQ hd T :=
  state_fixed hd hc hm _ _ _ w hs h T

theorem source_real (T : ℝ) :
    (Path.recordStar Q).act (source hν hS hp hpQ hd T) = source hν hS hp hpQ hd T :=
  state_real _ _ _ T

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Disk
