module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Live.Gate.Prefix

/-! Predictable low-order tests. Existence of a stopped path extending the
prefix is independent of which path is subsequently used, by the prefix
identities. The time K requires no further test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Live.Plan

open MeasureTheory Matrix Finset Ladder Report
open Schatten (norm)
open scoped Classical

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {s w τ : ℝ} {K R m : ℕ}
  {T : Walk μ K} {site : Fin K → ↥(slab s w R)}
  {D : Plan T site m τ} {S : Low.Stop T} {ξ : Record K} {a b δ σ p B ε : ℝ}

/-- The inequalities at a particular prefix. -/
structure Pass (D : Plan T site m τ) (S : Low.Stop T) (ξ : Record K) (k : ℕ) (h : k ≤ S.time ξ)
    (δ a : ℝ) : Prop where
  moving : ∀ I : Mark R, Low.changes (D.segment S ξ k h) (D.g S ξ) site D.start D.finish
    (Lift.test (I.label s w)) ≤ a/100 * I.size^(δ/2)
  phase : ∀ l : Level R, Low.phaseCharge
    (Low.initialPhase (D.segment S ξ k h) D.step D.start (D.g S ξ))
    (Cut.faceCell Cut.slabHeight l.val) ≤ a/100 * level l

/-- A test independent of any particular act, checked before executing
a further report. -/
def inside (D : Plan T site m τ) (δ a : ℝ) (k : ℕ) (ξ : Record K) : Prop :=
  k < K → ∃ (S : Low.Stop T) (h : k ≤ S.time ξ), D.Pass S ξ k h δ a

variable {U : Low.Stop T} {η : Record K} {k : ℕ}

theorem Pass.transfer {h : k ≤ S.time ξ} (hp : D.Pass S ξ k h δ a) (he : Same k ξ η)
    (h' : k ≤ U.time η) : D.Pass U η k h' δ a := by
  constructor
  · intro I
    rw [← D.prefix_changes h h' he]
    exact hp.moving I
  · intro l
    rw [← D.prefix_phase h h' he]
    exact hp.phase l

theorem pass_of_inside (hi : D.inside δ a k ξ) (hk : k < K) (h : k ≤ S.time ξ) :
    D.Pass S ξ k h δ a := by
  obtain ⟨_,_,hp⟩ := hi hk
  exact hp.transfer (Same.refl k ξ) h

theorem same_inside (hi : D.inside δ a k ξ) (he : Same k ξ η) :
    D.inside δ a k η := by
  intro hk
  obtain ⟨S,h,hp⟩ := hi hk
  have h' : k ≤ S.time η := by
    cases k with
    | zero => exact Nat.zero_le _
    | succ k => exact (Eq.to_iff (S.known k ξ η (he.mono (Nat.le_succ _)))).mp h
  exact ⟨S,h',hp.transfer he h'⟩

theorem known_inside (D : Plan T site m τ) (δ a : ℝ) (k : ℕ) : Known k (D.inside δ a k) :=
  fun _ _ h => propext ⟨fun hi => same_inside hi h,fun hi => same_inside hi h.symm⟩

theorem end_inside (D : Plan T site m τ) (δ a : ℝ) (ξ : Record K) : D.inside δ a K ξ :=
  fun h => False.elim (lt_irrefl _ h)

/-- Actual values of the tests at a common stopping time. -/
def scores (D : Plan T site m τ) (S : Low.Stop T) : Scores K R where
  moving I := (D.family S).total D.finish (Lift.test (I.label s w))
  phase l ξ := Low.phaseCharge
    (Low.initialPhase ((D.family S).F ξ) D.step D.start (D.g S ξ))
    (Cut.faceCell Cut.slabHeight l.val)
  moving_nonneg _ _ := Low.changes_nonneg _ _ _ _ _ _
  phase_nonneg _ _ := Low.phaseCharge_nonneg _ _

theorem reach (D : Plan T site m τ) (S : Low.Stop T) (hp : 0 < p) (δ : ℝ) (ha : 0 < a)
    (ξ : Record K) (hi : ¬D.inside δ a (S.time ξ) ξ) :
    ∃ i, ((D.scores S).tests hp δ ha).level i ≤ ((D.scores S).tests hp δ ha).X i ξ := by
  by_contra! hn
  refine hi (fun _ => ⟨S,le_rfl,?_,?_⟩)
  · intro I
    exact (hn (.inl I)).le
  · intro l
    exact (hn (.inr l)).le

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Live.Plan
end
