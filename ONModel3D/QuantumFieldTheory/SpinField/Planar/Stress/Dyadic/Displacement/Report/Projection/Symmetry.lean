module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.Projection.Membership

/-!
# The projected polynomial has the two internal signs and spatial oddness
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report

open Critical NonGaussian MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (IsLocalL2 shift incr shift_zero shift_sub shift_shift)
open Shell (mirror mirror_nonneg)
open Displacement.Odd

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {X Y : Observable} {r s : ℕ}

namespace Projection

open Fold
open StatisticalMechanics.PhaseDiagram (rotateConfig)

variable {n : ℕ}

abbrev turn (j : Fin 2) := rotateConfig (Fold.reflect j)

theorem turn_apply (j i : Fin 2) (σ : SpinConfiguration 2) (x : Site) :
    (turn j σ x).val i = if i = j then -(σ x).val i else (σ x).val i :=
  reflect_apply _ _ _

theorem turn_sq (j : Fin 2) (σ : SpinConfiguration 2) : turn j (turn j σ) = σ := by
  have he (x : Site) (i : Fin 2) :
      (turn j (turn j σ) x).val i = (σ x).val i := by
    simp only [turn_apply]
    split <;> simp
  funext x
  apply Subtype.ext
  ext i
  exact he x i

theorem turn_comm (j k : Fin 2) (σ : SpinConfiguration 2) :
    turn j (turn k σ) = turn k (turn j σ) := by
  have he (x : Site) (i : Fin 2) :
      (turn j (turn k σ) x).val i = (turn k (turn j σ) x).val i := by
    simp only [turn_apply]
    split_ifs <;> rfl
  funext x
  apply Subtype.ext
  ext i
  exact he x i

theorem average_invariant (j : Fin 2) (X : Observable) (σ : SpinConfiguration 2) :
    Fold.average j X (turn j σ) = Fold.average j X σ := by
  change 1/2 * (X (turn j σ) + X (turn j (turn j σ))) = 1/2 * (X σ + X (turn j σ))
  rw [turn_sq, add_comm]

theorem both_turn (j : Fin 2) (X : Observable) (σ : SpinConfiguration 2) :
    Fold.average 1 (Fold.average 0 X) (turn j σ) = Fold.average 1 (Fold.average 0 X) σ := by
  fin_cases j
  · let Y := Fold.average 0 X
    change 1/2 * (Y (turn 0 σ) + Y (turn 1 (turn 0 σ))) = 1/2 * (Y σ + Y (turn 1 σ))
    rw [turn_comm 1 0]
    unfold Y
    rw [average_invariant, average_invariant]
  · exact average_invariant 1 _ _

def turns (e : Fin 2 → Bool) (σ : SpinConfiguration 2) : SpinConfiguration 2 :=
  let τ := if e 1 then turn 1 σ else σ
  if e 0 then turn 0 τ else τ

theorem turns_apply (e : Fin 2 → Bool) (σ : SpinConfiguration 2) (x : Site) (i : Fin 2) :
    (turns e σ x).val i = if e i then -(σ x).val i else (σ x).val i := by
  fin_cases i <;> cases h₀ : e 0 <;> cases h₁ : e 1 <;>
    simp [turns,h₀,h₁,turn_apply]

theorem both_internal (X : Observable) (O : SpinSpace 2 ≃ₗᵢ[ℝ] SpinSpace 2)
    (hO : O ∈ Parity.signs) (σ τ : SpinConfiguration 2)
    (h : ∀ x, (τ x).val = O (σ x).val) :
    Fold.average 1 (Fold.average 0 X) τ = Fold.average 1 (Fold.average 0 X) σ := by
  obtain ⟨e,he⟩ := hO
  have ht : τ = turns e σ := by
    funext x
    apply Subtype.ext
    ext i
    rw [h]
    exact (he (σ x).val i).trans (turns_apply e σ x i).symm
  rw [ht]
  unfold turns
  split_ifs <;> simp only [both_turn]

theorem project_test (hX : X ∈ polynomial ν n r) :
    Test (3*r) (Fold.project X) (.axial 0) := by
  have hp := project_mem hX
  refine ⟨Expansion.bounded hp,(Expansion.properties hp).2,?_,?_⟩
  · intro O hO σ τ h
    simp only [Fold.project, Pi.smul_apply, Fold.skew, Pi.sub_apply, Fold.flip]
    rw [both_internal X O hO σ τ h,
      both_internal X O hO (σ ∘ M) (τ ∘ M) (fun x => h (M x))]
  · intro σ
    change Fold.flip (Fold.project X) σ = _
    rw [Fold.project,Fold.flip_smul,flip_skew,smul_neg]
    rfl

end Projection

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report
end
