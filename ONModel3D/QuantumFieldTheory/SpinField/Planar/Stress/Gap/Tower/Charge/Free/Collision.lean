module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Free.Trace
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Free.Cluster

/-! # Growth at the collision of a magnetic leg with a primary -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge.Chart

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction Construction.ContactGrid
open Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology ContDiff

open Tier (Space basis turn basis_unit basis_inner)
open Tier.Ward (Velocity quadratic)
open Gap.Free.Motion (fromChart weights pull original translated response)
open Gap.Free (moved)
open scoped InnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {n : ℕ → ℕ} {E : Type} [AddCommGroup E] [Module ℝ E] {P : System ν z n E}
    {Δ B : ℝ} {m : ℕ} {a : Fin m → Space} {V : Point 2 → Point 2}

local notation "p₀" => basis 2
open WardFlux.Single (localAction)
open Gap.Free.Reading (place labels correl injective_motion)

variable {S : LatticeFamily} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2}
    {x y : P.carrier} {d : ℝ}

open Gap.Free.Motion (exceptions EndBounds Generic)
open Gap.Free (SmallAt TraceAt OrderAt Regular)
open Gap.Free.Multipole (Growth Silent)

theorem point_degree (F : Realization P Δ B) (hx : x ∈ P.quotient.space 3) :
    (F.source (F.point x.val)).Degree 3 := by
  rw [PointSource.Degree,F.point_eq]
  exact hx

theorem reflected_primary (F : Realization P Δ B) (hp : F.action.Primary d x) :
    F.action.Primary d (F.symmetry.J p₀ x) := by
  let g := planeMotion p₀
  change F.action.Primary d (F.symmetry.rotate g x)
  refine ⟨?_,fun i => ?_⟩
  · rw [← F.filtration.covariant.scale,hp.eigen,map_smul]
  have he := F.filtration.covariant.special g i x
  rw [hp.kill,map_zero] at he
  refine (smul_eq_zero.mp he.symm).resolve_left ?_
  intro hz
  have hh := Tier.Ward.Covariant.sign_square g i
  rw [hz] at hh
  norm_num at hh

theorem bounds (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (F : Realization P Δ B) (hx : x ∈ P.quotient.space 3)
    (hy : y ∈ P.quotient.space 3) (l : Fin m → Fin 2)
    (ha : Gap.Free.Motion.Admissible p₀ a) (hg : Generic p₀ a) :
    EndBounds p₀ Δ (correl F.kernel (fun u : P.carrier => F.point u.val) F.spin l x y) a :=
  Gap.Free.Reading.endBounds hν hS h ht F.readings.growing F.joint F.spin_eq
    (point_degree F hx) (point_degree F hy) l ha hg

theorem growth (F : Realization P Δ B) (l : Fin m → Fin 2)
    (ha : Function.Injective a) (hp : F.action.Primary d x) (hl : F.action.laplace x = 0)
    (hq : F.action.Primary d y) (hΔ : 1/2 < Δ) (hΔ' : Δ < 1)
    {u : Space} (hg : OrderAt (fun t => value F l x y (translated a t)) u (3+Δ)) :
    ∃ r, Growth (fun t => value F l x y (translated a (u+t))) r (3+Δ) := by
  obtain ⟨r,C,hr,hC,hh⟩ := hg.radius (exceptions p₀ a)
  have h₁ (z : Space) (hz : 0 < ‖z‖) (hu : ‖z‖ < 2*r) :
      ContDiffAt ℝ 2 (fun t => value F l x y (translated a (u+t))) z :=
    (response_smooth F l x y ha (hh z hz hu).1).comp z (contDiffAt_const.add contDiffAt_id)
  refine ⟨r,⟨hr,h₁,?_⟩,by linarith,by linarith,C,hC,?_⟩
  · intro z hz hu
    have ht : ‖z‖ < 2*r := by linarith
    exact Gap.Free.Multipole.laplacian_eq (h₁ z hz ht)
      (TraceAt.translate u (trace_at F l ha (hh z hz ht).1 hp hl hq))
  exact fun z hz hu => (hh z hz (by linarith)).2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge.Chart
end
