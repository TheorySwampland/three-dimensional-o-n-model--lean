module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Free.Radial

/-! # A simultaneous two-leg translation towards a primary -/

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

open Gap.Free.Multipole (Bounded Expansion)

theorem Ray.shift (u z : Space) :
    translated (Ray.initial u) (-Ray.initial u 0 + z) = ![z,(2:ℝ) • u + z] := by
  funext i
  fin_cases i
  · exact add_neg_cancel_left _ _
  change (5/2:ℝ) • u + (-((1/2:ℝ) • u) + z) = (2:ℝ) • u + z
  rw [← add_assoc,← sub_eq_add_neg,← sub_smul]
  norm_num

theorem expansion (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (F : Realization P Δ B) (hx : x ∈ P.quotient.space 3) (hp : F.action.Primary d x)
    (hl : F.action.laplace x = 0) (i : Fin 2) (u : Space) (hu : ‖u‖ = 1) :
    ∃ (R : ℝ) (g : Space → ℝ), 0 < R ∧ Bounded g R ∧
      Expansion (fun z => value F (fun _ : Fin 2 => i) x (F.symmetry.J p₀ x)
        ![z,(2:ℝ) • u + z]) g R := by
  let l := fun _ : Fin 2 => i
  have ha : Gap.Free.Motion.Admissible p₀ (Ray.initial u) :=
    Ray.admissible hu (by norm_num) (by norm_num) (by norm_num)
  have hb := bounds hν hS h ht F hx (F.symmetry.stable p₀ x hx) l ha (Ray.generic hu)
  have hq := reflected_primary F hp
  obtain ⟨R,hR⟩ := growth F l ha.injective hp hl hq h.lower (by linarith [h.upper])
    (hb.first (basis_unit 2) (Ray.generic hu) 0)
  simp_rw [Ray.shift] at hR
  exact ⟨R/2,_,half_pos hR.pos,hR.representation.regular,hR.expansion⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge.Chart
end
