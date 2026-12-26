module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.One.Cost.Plain

/-! The top dyadic interval serves as the positive-order unmarked block. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Four

open MeasureTheory Finset Ladder Endpoint
open Walk (Entry)
open Ladder.Insert (Scale)
open Report (Record Known)
open Joint (Mark)
open Joint.Control (sheet width width_pos)
open scoped Classical

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {K J m R : ℕ}
  {T : Walk μ K} {S : Low.Stop T} {s w p δ b u : ℝ}
  {Λ : Scale ↥(slab s w R)} {B : One.Column S ↥(slab s w R)} {ξ : Record K}

open Joint (Tag)

/-- A mark that excludes precisely the zero grade when the mark is absent. -/
def promote (U : Mark R) : Mark R := some (U.getD ⟨0,⟨0,by simp⟩⟩)

theorem promote_label (s w : ℝ) (U : Mark R) :
    (promote U).label s w = trim (U.label s w) := by
  cases U with
  | some => rfl
  | none =>
    let V : Tag R := ⟨0,⟨0,by simp⟩⟩
    have h : V.region s w = Set.univ := by
      refine Set.eq_univ_of_forall fun x => ?_
      change Cut.faceCell Cut.slabHeight 0 x = _
      exact Subsingleton.elim (α := Fin 1) _ _
    exact congrArg some h

theorem promote_size (U : Mark R) : (promote U).size = U.size := by
  cases U with
  | some => rfl
  | none =>
    let V : Tag R := ⟨0,⟨0,by simp⟩⟩
    change V.width = 1
    rw [V.width_div]
    simp [V]

theorem promote_zero (U : Mark R) : (promote U).elim (2:ℝ) (fun _ => 0) = 0 := rfl

theorem promoted {F : One.Stream K ↥(slab s w R)} {C : ℝ}
    (h : One.Stack B m J Λ p δ b C F) (U : Mark R) :
    Joint.One S.chance.tree p δ b C U (fun ξ =>
      Schatten.norm 4 (Lift.pulse B.site m J Λ (trim (U.label s w)) (F ξ))) := by
  have h₀ := h (promote U)
  rw [promote_label] at h₀
  exact ⟨h₀.nonneg,fun ξ => (h₀.weak ξ).trans_eq (by rw [promote_size]),
    h₀.strong.trans_eq (by rw [promote_size])⟩

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Four
end
