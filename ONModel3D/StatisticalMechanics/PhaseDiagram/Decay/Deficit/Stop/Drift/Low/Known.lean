module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Drift.Low.Rebase

/-! The static rows are predictable after rebasing. The path carrying their
innovation is only evaluated through the start of the phase. See positive/pinch.md (6), (7). -/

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

open Report (Same)
open Ladder.Low (phaseRows)

theorem firstPhase_eq {ξ ξ' : Record K} (x : ↥(slab s w R)) (u : Fin m)
    (y : ↥(slab s w R)) (h : Same (P.step (x,u)).val ξ ξ') (hl : (P.step (x,u)).val < S.time ξ) :
    P.firstPhase ξ u x y = P.firstPhase ξ' u x y := by
  let k := P.step (x,u)
  have hl' : k.val < S.time ξ' := (Eq.to_iff (S.known k.val ξ ξ' h)).mp hl
  have ht : min (P.start x u) (P.start y u) ≤ k.val :=
    (min_le_left _ _).trans ((P.family.observed ξ).sweep.before x u)
  have ht' (ξ : Record K) : (P.flow ξ).τ = S.time ξ := rfl
  have h₂ (ξ : Record K) : (P.flow ξ).two 0 = P.pair := Flow.rebase_two_zero _ _ _
  have h₃ (ξ : Record K) : (P.flow ξ).three 0 = P.triple := Flow.rebase_three_zero _ _ _
  simp only [firstPhase,initialPhase,Flow.frozenTwo,of_apply,Flow.still,h₂,h₃,ht',
    min_eq_left (ht.trans hl.le),min_eq_left (ht.trans hl'.le)]
  refine congrArg (_ + ·) (sum_congr rfl fun j hj => ?_)
  have hj' := (mem_filter.mp hj).2.trans_le ht
  have ht'' (ξ : Record K) : (P.flow ξ).θ j = upTo (S.time ξ) j (T.strength j ξ) := rfl
  rw [ht'',ht'',upTo_of_lt (hj'.trans hl),upTo_of_lt (hj'.trans hl'),
    Low.Stop.strength_known j ξ ξ' (h.mono hj')]
  simp only [P.known j ξ ξ' (h.mono hj'.le)]

theorem firstStatic_known (I) :
    Cut.Adapted S.chance.tree K Fin.val (P.firstStatic I) := by
  refine Cut.adapted_of_known fun j _ z ξ ξ' h => ?_
  obtain ⟨⟨x,u⟩,rfl⟩ := P.step.surjective j
  have h₁ : (P.step (x,u)).val < S.time ξ ↔ (P.step (x,u)).val < S.time ξ' :=
    Eq.to_iff (S.known _ ξ ξ' h)
  simp only [firstStatic,Lift.frozen,Lift.phase,Lift.restrict,Low.keep,phaseRows,of_apply,
    ← h₁,Equiv.symm_apply_apply,weight,P.known (P.step (x,u)) ξ ξ' h]
  split_ifs with h₂ h₃
  · rw [P.firstPhase_eq x u _ h h₃.2]
  all_goals rfl

theorem secondStatic_known (I) :
    Cut.Adapted S.chance.tree K Fin.val (P.secondStatic I) := by
  refine Cut.adapted_of_known fun j _ z ξ ξ' h => ?_
  have h₃ (ξ : Record K) : (P.flow ξ).three 0 = P.triple := Flow.rebase_three_zero _ _ _
  simp only [secondStatic,Lift.frozen,Lift.phase,Lift.restrict,Low.keep,phaseRows,of_apply,
    secondPhase,initThree,h₃,S.known _ ξ ξ' h,weight,P.known j ξ ξ' h]

theorem firstMoving_known (I) :
    Cut.Adapted S.chance.tree K Fin.val (P.firstMoving I) :=
  (S.adapted_reported site I Q 1 m).sub (P.firstStatic_known I)

theorem secondMoving_known (I) :
    Cut.Adapted S.chance.tree K Fin.val (P.secondMoving I) :=
  (S.adapted_reported site I Q 2 m).sub (P.secondStatic_known I)

theorem firstStatic_marks (ξ) : Lift.MarkedColumns fun I => P.firstStatic I ξ := by
  refine Lift.marked_phase site P.step (S.time ξ) (P.weight ξ) (unary _) id
    (P.firstPhase ξ) (fun _ => rfl) ?_
  intro _ _ _ i
  rw [Subsingleton.elim i (0 : Fin 1),Equiv.swap_self]
  rfl

theorem secondStatic_marks (ξ) : Lift.MarkedColumns fun I => P.secondStatic I ξ := by
  refine Lift.marked_phase site P.step (S.time ξ) (P.weight ξ) (binary _) Prod.fst
    (P.secondPhase ξ) (fun _ => rfl) ?_
  exact fun _ => Low.Stop.initThree_binary (P.family.symmetric ξ)

theorem firstMoving_marks (ξ) : Lift.MarkedColumns fun I => P.firstMoving I ξ :=
  (S.marked_reported site Q m 1 ξ).sub (P.firstStatic_marks ξ)

theorem secondMoving_marks (ξ) : Lift.MarkedColumns fun I => P.secondMoving I ξ :=
  (S.marked_reported site Q m 2 ξ).sub (P.secondStatic_marks ξ)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.LowSplit
end
