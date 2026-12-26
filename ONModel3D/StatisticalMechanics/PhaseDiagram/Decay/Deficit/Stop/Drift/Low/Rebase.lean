module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Drift.Low.Contract
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Drift.Frozen

/-! The split of the first two replies with prescribed initial pair and triple.
The original replies are unchanged by the replacement. See positive/pinch.md (6)–(8). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.LowSplit

open Matrix Finset Schatten Endpoint Ladder
open Report (Record)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Walk (Entry)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Insert (Scale Pick Old)
open scoped Classical

open MeasureTheory
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Lift
  (test unary binary sheet sites deadline fraction phase)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Low
  (Flow initialPhase initThree staticOne staticTwo restOne restTwo upTo upTo_of_lt upTo_of_ge)

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {K m J ℓ R : ℕ}
  {T : Walk μ K} {S : Low.Stop T} {s w : ℝ}
  {Q : ↥(slab s w R) → Ω → ℝ} {site : Fin K → ↥(slab s w R)}
  {Λ : Scale ↥(slab s w R)} {p δ B a : ℝ}
  (P : LowSplit S Q site m Λ p δ B a)

/-- The path used for the low estimates. -/
def flow (ξ : Record K) := (S.path P.tame ξ).rebase P.pair P.triple

/-- Pair plus static innovation, stopped at the start of each phase. -/
def firstPhase (ξ : Record K) := initialPhase (P.flow ξ) P.step P.start (P.g ξ)

/-- Only the initial triple is used in the second static component. -/
def secondPhase (ξ : Record K) (_ : Fin m) := initThree (P.flow ξ)

def weight (ξ : Record K) (j : Fin K) := 1 * P.g ξ j

def firstStatic := Lift.frozen site P.step S.time P.weight (unary _) id P.firstPhase

def secondStatic := Lift.frozen site P.step S.time P.weight (binary _) Prod.fst P.secondPhase

def firstMoving (I : Option (Set ↥(slab s w R))) (ξ : Record K) :=
  sheet site m I (S.reported Q 1 ξ) - P.firstStatic I ξ

def secondMoving (I : Option (Set ↥(slab s w R))) (ξ : Record K) :=
  sheet site m I (S.reported Q 2 ξ) - P.secondStatic I ξ

theorem sheet_first (I) (ξ) :
    sheet site m I (S.reported Q 1 ξ) = P.firstStatic I ξ + P.firstMoving I ξ :=
  (add_sub_cancel _ _).symm

theorem sheet_second (I) (ξ) :
    sheet site m I (S.reported Q 2 ξ) = P.secondStatic I ξ + P.secondMoving I ξ :=
  (add_sub_cancel _ _).symm

theorem firstMoving_eq (I) (ξ) :
    P.firstMoving I ξ = Lift.restrict (unary _) (test I)
      (restOne (P.flow ξ) P.step P.start (P.g ξ) (fun _ => 1)
        (deadline site m) (fraction site m) (unary _ ∘ sites)) := by
  have h₁ (j : Fin K) (x : Fin 1 → ↥(slab s w R)) : S.reported Q 1 ξ j x =
      if j.val < (P.flow ξ).τ then (P.flow ξ).first j (unary _ x) else 0 := by
    have h₂ : ![unary _ x] = x := (unary _).left_inv x
    change upTo (S.time ξ) j (Low.replyAt T Q j ξ x) =
      if j.val < S.time ξ then upTo (S.time ξ) j (Low.replyAt T Q j ξ ![unary _ x]) else 0
    rw [h₂]; unfold upTo; split_ifs <;> rfl
  rw [firstMoving,Lift.sheet_eq site m (e := unary _) (p := id) (fun _ => rfl) I _ h₁,
    Low.split_one _ P.step P.start (P.g ξ),Lift.restrict_add]
  exact add_sub_cancel_left _ _

theorem secondMoving_eq (I) (ξ) :
    P.secondMoving I ξ = Lift.restrict (binary _) (fun y => test I y.1)
      (restTwo (P.flow ξ) P.step (P.g ξ) (fun _ => 1)
        (deadline site m) (fraction site m) (binary _ ∘ sites)) := by
  have h₁ (j : Fin K) (x : Fin 2 → ↥(slab s w R)) : S.reported Q 2 ξ j x =
      if j.val < (P.flow ξ).τ then (P.flow ξ).second j (binary _ x).1 (binary _ x).2 else 0 := by
    have h₂ : ![(binary _ x).1,(binary _ x).2] = x := (binary _).left_inv x
    change upTo (S.time ξ) j (Low.replyAt T Q j ξ x) =
      if j.val < S.time ξ then
        upTo (S.time ξ) j (Low.replyAt T Q j ξ ![(binary _ x).1,(binary _ x).2]) else 0
    rw [h₂]; unfold upTo; split_ifs <;> rfl
  rw [secondMoving,Lift.sheet_eq site m (e := binary _) (p := Prod.fst)
    (Y := fun j y => (P.flow ξ).second j y.1 y.2) (fun _ => rfl) I _ h₁,
    Low.split_two _ P.step (P.g ξ),Lift.restrict_add]
  exact add_sub_cancel_left _ _

theorem weight_le (ξ j) : P.weight ξ j^2 ≤ P.l/m := by
  rw [weight,one_mul]
  exact P.gain ξ j

theorem firstMoving_le (I : Option (Set ↥(slab s w R))) (ξ) :
    norm 2 (P.firstMoving I ξ) ≤
      √P.l * Low.gapRest (P.flow ξ) (P.g ξ) (fun j => (P.step.symm j).1) P.start (test I) +
        Low.errOne (P.flow ξ) m (Low.maskOne site m (P.δ₁ ξ)) P.l P.N (test I) := by
  rw [firstMoving_eq]
  refine Low.restOne_masked (θ := fun _ => 1) (P.family.observed ξ) (P.weight_le ξ) (by norm_num)
    (deadline site m) (fraction site m) (unary _ ∘ sites) (Lift.sum_chart site m (unary _))
    (fun x u z hz => ?_) (Low.maskOne site m (P.δ₁ ξ))
    (fun _ _ h => ite_eq_left (Low.open_deadline h 0)) (test I)
  exact Lift.start_le P.label P.ordered P.monotone hz 0

theorem secondMoving_le (I : Option (Set ↥(slab s w R))) (ξ) :
    norm 2 (P.secondMoving I ξ) ≤
      √P.l * Low.gapThree (P.flow ξ) P.start (test I) +
        Low.errTwo (P.flow ξ) m (Low.maskTwo site m (P.δ₂ ξ)) P.l P.N (test I) := by
  rw [secondMoving_eq]
  refine Low.restTwo_masked (θ := fun _ => 1) (P.family.observed ξ) (P.family.symmetric ξ)
    (P.weight_le ξ) (by norm_num) (deadline site m) (fraction site m)
    (binary _ ∘ sites) (Lift.sum_chart site m (binary _)) (fun x u z hz => ?_)
    (Low.maskTwo site m (P.δ₂ ξ))
    (fun _ _ h => ite_eq_left ⟨Low.open_deadline h 0,Low.open_deadline h 1⟩) (test I)
  exact ⟨Lift.start_le P.label P.ordered P.monotone hz 0,
    Lift.start_le P.label P.ordered P.monotone hz 1⟩

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.LowSplit
end
