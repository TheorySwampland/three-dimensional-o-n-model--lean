module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Lift.Answer
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Pinch.Known
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Pair.Term
import Mathlib.Tactic.FinCases

/-! Splitting the actual reported low coefficients in endpoint coordinates. This identifies
the matrices in positive/pinch.md (6)–(8) with those of the drift estimates in
positive/insert.md (9). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Low.Stop

open Matrix Finset Schatten MeasureTheory
open Report (Record Known)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Lift
  (Slot sheet tag unary binary sites deadline fraction test restrict)

variable {V Ω : Type} [Fintype V] [DecidableEq V] [MeasurableSpace Ω] {μ : Measure Ω}
  {K m : ℕ} {T : Walk μ K} (S : Stop T) {Q : V → Ω → ℝ}
  (hQ : ∀ x, Walk.Tame μ (Q x)) (step : V × Fin m ≃ Fin K) (start : V → Fin m → ℕ)
  (g : Record K → Fin K → ℝ) (site : Fin K → V) (I : Option (Set V))

/-- The reported low coefficient with the stopping indicator. -/
def reported (Q : V → Ω → ℝ) (d : ℕ) (ξ : Record K) (k : Fin K) (x : Fin d → V) : ℝ :=
  upTo (S.time ξ) k (replyAt T Q k ξ x)

omit [Fintype V] [DecidableEq V] in
theorem reported_live {k : Fin K} {ξ : Record K} (hk : k.val < S.time ξ) (d : ℕ) :
    S.reported Q d ξ k = Pair.atom d (T.reports Q k ξ) := by
  funext x
  rw [reported,upTo_of_lt hk,Walk.atom_reports]

omit [Fintype V] in
theorem adapted_reported (Q : V → Ω → ℝ) (d m : ℕ) :
    Cut.Adapted S.chance.tree K Fin.val fun ξ => sheet site m I (S.reported Q d ξ) := by
  refine Cut.adapted_of_known fun k _ z ξ ξ' h => ?_
  have he : S.reported Q d ξ k = S.reported Q d ξ' k := by
    funext x
    simp only [reported,upTo,S.known k.val ξ ξ' h,replyAt_known T Q k x ξ ξ' h]
  simp only [sheet,of_apply,he]

/-- The phase term of the first coefficient. -/
def frozenOne (ξ : Record K) : Matrix (Fin K) (Fin 1 → Slot V K) ℝ :=
  restrict (unary V) (test I) (staticOne (S.path hQ ξ) step start (g ξ) (fun _ => 1)
    (deadline site m) (fraction site m) (unary V ∘ sites))

/-- The moving term of the first coefficient. -/
def movingOne (ξ : Record K) : Matrix (Fin K) (Fin 1 → Slot V K) ℝ :=
  restrict (unary V) (test I) (restOne (S.path hQ ξ) step start (g ξ) (fun _ => 1)
    (deadline site m) (fraction site m) (unary V ∘ sites))

/-- The phase term of the second coefficient. -/
def frozenTwo (ξ : Record K) : Matrix (Fin K) (Fin 2 → Slot V K) ℝ :=
  restrict (binary V) (fun p => test I p.1) (staticTwo (S.path hQ ξ) step (g ξ) (fun _ => 1)
    (deadline site m) (fraction site m) (binary V ∘ sites))

/-- The moving term of the second coefficient. -/
def movingTwo (ξ : Record K) : Matrix (Fin K) (Fin 2 → Slot V K) ℝ :=
  restrict (binary V) (fun p => test I p.1) (restTwo (S.path hQ ξ) step (g ξ) (fun _ => 1)
    (deadline site m) (fraction site m) (binary V ∘ sites))

omit [Fintype V] in
theorem sheet_one (ξ : Record K) :
    sheet site m I (S.reported Q 1 ξ) = S.frozenOne hQ step start g site I ξ +
      S.movingOne hQ step start g site I ξ := by
  have h₁ (j : Fin K) (x : Fin 1 → V) : S.reported Q 1 ξ j x =
      if j.val < (S.path hQ ξ).τ then (S.path hQ ξ).first j (unary V x) else 0 := by
    have h₂ : ![unary V x] = x := (unary V).left_inv x
    change upTo (S.time ξ) j (replyAt T Q j ξ x) =
      if j.val < S.time ξ then upTo (S.time ξ) j (replyAt T Q j ξ ![unary V x]) else 0
    rw [h₂]; unfold upTo; split_ifs <;> rfl
  rw [Lift.sheet_eq site m (e := unary V) (p := id) (fun _ => rfl) I _ h₁,split_one _ step start (g ξ),
    Lift.restrict_add]
  rfl

omit [Fintype V] in
theorem sheet_two (ξ : Record K) :
    sheet site m I (S.reported Q 2 ξ) = S.frozenTwo hQ step g site I ξ +
      S.movingTwo hQ step g site I ξ := by
  have h₁ (j : Fin K) (x : Fin 2 → V) : S.reported Q 2 ξ j x =
      if j.val < (S.path hQ ξ).τ then (S.path hQ ξ).second j (binary V x).1 (binary V x).2 else 0 := by
    have h₂ : ![(binary V x).1,(binary V x).2] = x := (binary V).left_inv x
    change upTo (S.time ξ) j (replyAt T Q j ξ x) =
      if j.val < S.time ξ then upTo (S.time ξ) j (replyAt T Q j ξ ![(binary V x).1,(binary V x).2]) else 0
    rw [h₂]; unfold upTo; split_ifs <;> rfl
  rw [Lift.sheet_eq site m (e := binary V) (p := Prod.fst)
      (Y := fun j p => (S.path hQ ξ).second j p.1 p.2) (fun _ => rfl) I _ h₁,
    split_two _ step (g ξ),Lift.restrict_add]
  rfl

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Low.Stop
end
