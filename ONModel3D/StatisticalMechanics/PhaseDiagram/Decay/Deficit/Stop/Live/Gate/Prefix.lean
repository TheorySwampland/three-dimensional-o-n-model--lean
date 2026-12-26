module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Live.Gate.Plan

/-! Every frozen table up to a given prefix is independent of the
remainder of the record and of the choice of a later stopping time. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Live.Plan

open MeasureTheory Matrix Finset Ladder Report
open Schatten (norm)
open scoped Classical

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {s w τ : ℝ} {K R m : ℕ}
  {T : Walk μ K} {site : Fin K → ↥(slab s w R)}
  {D : Plan T site m τ} {S : Low.Stop T} {ξ : Record K} {a b δ σ p B ε : ℝ}

variable (D : Plan T site m τ) {U : Low.Stop T} {η : Record K} {k : ℕ}

/-- The rebased path through a particular prefix. -/
def segment (S : Low.Stop T) (ξ : Record K) (k : ℕ) (h : k ≤ S.time ξ) :=
  ((D.family S).F ξ).cut k h

theorem prefix_pair (h : k ≤ S.time ξ) (h' : k ≤ U.time η) (he : Same k ξ η)
    (e : ↥(slab s w R) → ℕ) :
    (D.segment S ξ k h).frozenTwo e = (D.segment U η k h').frozenTwo e := by
  ext x y
  let t := min (min (e x) (e y)) k
  have h₁ := Low.mean_known T (he.mono (show t ≤ k from min_le_right _ _))
  unfold t at h₁
  have h₂ := Low.mean_known T (he.mono (Nat.zero_le _))
  simp only [Low.Flow.frozenTwo,Matrix.of_apply,segment,family,Low.Flow.cut,Low.Flow.rebase,
    Low.Stop.path,Low.flow,Low.cumulantAt,h₁,h₂]

theorem prefix_triple (h : k ≤ S.time ξ) (h' : k ≤ U.time η) (he : Same k ξ η)
    (e : ↥(slab s w R) → ℕ) :
    (D.segment S ξ k h).frozenThree e = (D.segment U η k h').frozenThree e := by
  ext x y
  let t := min (min (e x) (min (e y.1) (e y.2))) k
  have h₁ := Low.mean_known T (he.mono (show t ≤ k from min_le_right _ _))
  unfold t at h₁
  have h₂ := Low.mean_known T (he.mono (Nat.zero_le _))
  simp only [Low.Flow.frozenThree,Matrix.of_apply,segment,family,Low.Flow.cut,Low.Flow.rebase,
    Low.Stop.path,Low.flow_three,Low.thirdAt,Low.cumulantAt,h₁,h₂]

theorem prefix_static (h : k ≤ S.time ξ) (h' : k ≤ U.time η) (he : Same k ξ η)
    (e : ↥(slab s w R) → ℕ) :
    ((D.segment S ξ k h).still (D.g S ξ) site).frozenTwo e =
      ((D.segment U η k h').still (D.g U η) site).frozenTwo e := by
  ext x y
  have h₁ (S : Low.Stop T) (ξ : Record K) (h : k ≤ S.time ξ) :
      (D.segment S ξ k h).two 0 = D.Z₂ := D.first_pair S ξ
  have h₂ (S : Low.Stop T) (ξ : Record K) (h : k ≤ S.time ξ) :
      (D.segment S ξ k h).three 0 = D.Z₃ := D.first_triple S ξ
  have h₃ (S : Low.Stop T) (ξ : Record K) (h : k ≤ S.time ξ) :
      (D.segment S ξ k h).τ = k := rfl
  have h₄ (S : Low.Stop T) (ξ : Record K) (h : k ≤ S.time ξ) (j : Fin K) :
      (D.segment S ξ k h).θ j = Low.upTo (S.time ξ) j (T.strength j ξ) := rfl
  simp only [Low.Flow.frozenTwo,Matrix.of_apply,Low.Flow.still,h₁,h₂,h₃]
  refine congrArg (_ + ·) (sum_congr rfl fun j hj => ?_)
  have hj' := (mem_filter.mp hj).2.trans_le (min_le_right _ _)
  rw [h₄,h₄,g,g,Low.upTo_of_lt (hj'.trans_le h),Low.upTo_of_lt (hj'.trans_le h'),
    Low.upTo_of_lt (hj'.trans_le h),Low.upTo_of_lt (hj'.trans_le h'),
    Low.Stop.strength_known j ξ η (he.mono hj'),D.known j ξ η (he.mono hj'.le)]

theorem prefix_changes (h : k ≤ S.time ξ) (h' : k ≤ U.time η) (he : Same k ξ η)
    (I : ↥(slab s w R) → Prop) :
    Low.changes (D.segment S ξ k h) (D.g S ξ) site D.start D.finish I =
      Low.changes (D.segment U η k h') (D.g U η) site D.start D.finish I := by
  have h₁ (S : Low.Stop T) (ξ : Record K) (h : k ≤ S.time ξ) :
      (D.segment S ξ k h).two 0 = D.Z₂ := D.first_pair S ξ
  have h₂ (S : Low.Stop T) (ξ : Record K) (h : k ≤ S.time ξ) :
      (D.segment S ξ k h).three 0 = D.Z₃ := D.first_triple S ξ
  simp only [Low.changes,Low.gapTwo,Low.gapThree,Low.gapRest,Low.changeTwo,Low.changeThree,
    Low.initThree,h₁,h₂,D.prefix_pair h h' he,D.prefix_triple h h' he,D.prefix_static h h' he]

theorem prefix_phase (h : k ≤ S.time ξ) (h' : k ≤ U.time η) (he : Same k ξ η) :
    Low.initialPhase (D.segment S ξ k h) D.step D.start (D.g S ξ) =
      Low.initialPhase (D.segment U η k h') D.step D.start (D.g U η) := by
  funext t
  rw [Low.initialPhase,Low.initialPhase,← (show site = fun i => (D.step.symm i).1 from funext D.read)]
  exact D.prefix_static h h' he _

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Live.Plan
end
