module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Free.Collision
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Free.Travel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Free.Travel.Relate

/-! # Liouville reduction to local magnetic multipole readings -/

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

open Gap.Free.Motion (exceptions Generic)
open Gap.Free (SmallAt)
open Gap.Free.Reading (travel reflected_pair)
open Gap.Free.Multipole (Silent)

theorem regular_response (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (F : Realization P Δ B) (hx : x ∈ P.quotient.space 3) (hy : y ∈ P.quotient.space 3)
    (hp : F.action.Primary d x) (hl : F.action.laplace x = 0)
    (hq : F.action.Primary d y) (l : Fin m → Fin 2)
    (ha : Gap.Free.Motion.Admissible p₀ a) (hg : Generic p₀ a)
    (hs : ∀ i, Silent (fun u => value F l x y (translated a (-a i + u)))) :
    Gap.Free.Regular (exceptions p₀ a) (fun t => value F l x y (translated a t)) := by
  have hb := bounds hν hS h ht F hx hy l ha hg
  have hc t ht := (response_smooth F l x y ha.injective (t := t) ht).continuousAt
  refine ⟨hc,fun _ ht => trace_at F l ha.injective ht hp hl hq,fun t => ?_⟩
  by_cases he : t ∈ exceptions p₀ a
  · classical
    rw [exceptions,Finset.mem_union,Finset.mem_image,Finset.mem_image] at he
    apply SmallAt.of_abs
    rcases he with ⟨i,_,rfl⟩|⟨i,_,rfl⟩
    · obtain ⟨r,hr⟩ := growth F l ha.injective hp hl hq h.lower (by linarith [h.upper])
        (hb.first (basis_unit 2) hg i)
      exact SmallAt.of_shift (hr.small (hs i))
    exact (hb.second ha.injective i).small (by linarith [h.upper])
  exact SmallAt.of_continuous (hc t he)

theorem value_eq (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (F : Realization P Δ B) (hx : x ∈ P.quotient.space 3)
    (hp : F.action.Primary d x) (hl : F.action.laplace x = 0)
    (l : Fin m → Fin 2) (ha : Gap.Free.Motion.Admissible p₀ a) (hg : Generic p₀ a)
    (hs : ∀ i, Silent (fun u => value F l x (F.symmetry.J p₀ x) (translated a (-a i + u)))) :
    value F l x (F.symmetry.J p₀ x) a =
      weights p₀ Δ a * Gap.Free.product (P.quotient.plane 1 x x) K l (fromChart p₀ ∘ a) := by
  have hy := F.symmetry.stable p₀ x hx
  have hq := reflected_primary F hp
  have hr := regular_response hν hS h ht F hx hy hp hl hq l ha hg hs
  have hm := travel hν hS h ht F.readings.growing F.joint F.spin_eq
    (point_degree F hx) (point_degree F hy) l ha (exterior_scale F l ha.injective hp hq)
  rw [reflected_pair F x] at hm
  have hb := hm.remote (basis_unit _) (by linarith [h.lower]) ha.injective
    (f := fun t => value F l x (F.symmetry.J p₀ x) (translated a t)) (fun _ => rfl)
  obtain ⟨u,hu,he⟩ := hb.sequence
  have ht := hr.limit_value hb.exterior ha.zero_regular hu he
  rwa [show translated a 0 = a from funext fun _ => add_zero _] at ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge.Chart
end
