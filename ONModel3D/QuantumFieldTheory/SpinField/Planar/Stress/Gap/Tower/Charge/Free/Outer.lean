module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Free.Collision

/-! # Simultaneous translation with a fixed exterior separation -/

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
open Gap.Free.Motion (Generic)

theorem outer_pair {v : Space} (hv : 1 < ‖v‖) :
    Gap.Free.Motion.Admissible p₀ ![v,v+v] ∧ Generic p₀ ![v,v+v] := by
  have hs : ‖v+v‖ = 2 * ‖v‖ := by rw [← two_smul ℝ v,norm_smul]; norm_num
  have ht : 1 < ‖v+v‖ := by linarith
  have hn (z : Space) (h : 1 < ‖z‖) : z ≠ 0 :=
    norm_pos_iff.mp (one_pos.trans h)
  have hp (z : Space) (h : 1 < ‖z‖) : z ≠ -p₀ := fun he =>
    h.ne' ((congrArg norm he).trans ((norm_neg _).trans (basis_unit _)))
  have he : v ≠ v+v := fun e => by linarith [congrArg norm e]
  constructor
  · constructor
    · intro i j hij
      fin_cases i <;> fin_cases j
      · rfl
      · exact (he hij).elim
      · exact (he hij.symm).elim
      · rfl
    · intro i
      fin_cases i
      · exact hn _ hv
      exact hn _ ht
    intro i
    fin_cases i
    · exact hp _ hv
    exact hp _ ht
  intro i j hij
  have h := (congrArg norm hij).trans (basis_unit _)
  fin_cases i <;> fin_cases j <;> simp at h <;> linarith

theorem outer_shift (v z : Space) :
    translated ![v,v+v] (- (![v,v+v] 0) + z) = ![z,v+z] := by
  funext i
  fin_cases i
  · exact add_neg_cancel_left _ _
  change v+v+(-v+z) = v+z
  abel

theorem expansion_outer (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (F : Realization P Δ B) (hx : x ∈ P.quotient.space 3) (hp : F.action.Primary d x)
    (hl : F.action.laplace x = 0) (i : Fin 2) (v : Space) (hv : 1 < ‖v‖) :
    ∃ (R : ℝ) (g : Space → ℝ), 0 < R ∧ Bounded g R ∧
      Expansion (fun z => value F (fun _ : Fin 2 => i) x (F.symmetry.J p₀ x)
        ![z,v + z]) g R := by
  let l := fun _ : Fin 2 => i
  obtain ⟨ha,hg⟩ := outer_pair hv
  have hb := bounds hν hS h ht F hx (F.symmetry.stable p₀ x hx) l ha hg
  have hq := reflected_primary F hp
  obtain ⟨R,hR⟩ := growth F l ha.injective hp hl hq h.lower (by linarith [h.upper])
    (hb.first (basis_unit 2) hg 0)
  simp_rw [outer_shift] at hR
  exact ⟨R/2,_,half_pos hR.pos,hR.representation.regular,hR.expansion⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge.Chart
end
