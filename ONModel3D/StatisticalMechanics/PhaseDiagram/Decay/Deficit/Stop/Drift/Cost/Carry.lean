module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Drift.Cost.Stack

/-! Carrying both endpoint weights and the stopping indicator through a
homogeneous insertion, with symmetry of the slots of each carried column. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint

open Matrix Finset Schatten Endpoint Ladder
open Report (Record)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Walk (Entry)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Insert (Scale Pick Old)
open scoped Classical

open MeasureTheory
open Ladder.Pair (Form value Natural)
open Ladder.Lift (price block sheet)
open LowSplit (power rate fractionPower)

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {K m J ℓ R d n n' : ℕ}
  {T : Walk μ K} {S : Low.Stop T} {s w : ℝ}
  {Q : ↥(slab s w R) → Ω → ℝ} {site : Fin K → ↥(slab s w R)}
  {Λ : Scale ↥(slab s w R)} {p δ B C A E a b c c' D D' : ℝ}
  {v : Fin K → Record K → Ω → ℝ} {g : Fin K → Record K → ℝ}
  {I I' : Mark R} {P : LowSplit S Q site m Λ p δ B a}

variable {V : Type} [Fintype V] [DecidableEq V] {Λ₀ : Scale V} {site₀ : Fin K → V}
  {F G : PairStream V K} {U : Record K → Fin K → (Fin d → V) → ℝ}
  {L : Option (Set V)} {ξ : Record K} {j : Fin K}

/-- The stopped old coefficients with the right endpoint included. -/
def carry (S : Low.Stop T) (site : Fin K → V) (m J : ℕ) (Λ : Scale V) (L : Option (Set V))
    (F : PairStream V K) (ξ : Record K) (j : Fin K) (x : Entry V) (b : Cell J K V) : ℝ :=
  Lift.column site m J Λ L j b * (if j.val < S.time ξ then F j ξ else 0) x (Report.table b)

omit [Fintype V] in
theorem carry_block (L' : Option (Set V)) :
    Lift.cellRows site₀ m J Λ₀ L' j (carry S site₀ m J Λ₀ L F ξ j) =
      block site₀ m J Λ₀ L' L j (if j.val < S.time ξ then F j ξ else 0) :=
  (Lift.block_eq _ _ _ _ _ _ _ _).symm

omit [Fintype V] in
theorem carry_dead (hj : ¬ j.val < S.time ξ) :
    carry S site₀ m J Λ₀ L F ξ j = 0 := by
  funext x b
  simp [carry,hj]

omit [Fintype V] in
theorem carry_known (h : ∀ j : Fin K, Report.Known j.val (F j)) (j : Fin K) :
    S.chance.tree.Known j.val fun ξ => carry S site₀ m J Λ₀ L F ξ j := by
  intro ξ ξ' hh
  funext x b
  simp only [carry,h j ξ ξ' hh,S.known j.val ξ ξ' hh]

omit [Fintype V] in
theorem carry_symmetric {M : Fin K → Record K → Form V}
    (h : ∀ j ξ, Natural (M j ξ)) (ξ : Record K) (j : Fin K) :
    Lift.Symmetric (carry S site₀ m J Λ₀ L (fun j ξ => value (M j ξ)) ξ j) := by
  intro r π x c
  by_cases hj : j.val < S.time ξ
  · simp only [carry,hj,ite_true,(h j ξ).perm]
  · rw [carry_dead hj]; rfl

omit [Fintype V] in
theorem carry_adds {M N : Fin K → Record K → Form V}
    (hM : ∀ j ξ, Natural (M j ξ)) (hN : ∀ j ξ, Natural (N j ξ))
    (h : ∀ j : Fin K, ∀ ξ, j.val < S.time ξ → U ξ j = Pair.atom d (M j ξ))
    (ξ : Record K) (j : Fin K) :
    Lift.Adds (U ξ j) (carry S site₀ m J Λ₀ L (fun j ξ => value (N j ξ)) ξ j)
      (carry S site₀ m J Λ₀ L (fun j ξ => Pair.single d (M j ξ) (N j ξ)) ξ j) := by
  by_cases hj : j.val < S.time ξ
  · rw [h j ξ hj]
    unfold carry
    simp only [hj,ite_true]
    exact Lift.adds_single (hM j ξ) (hN j ξ) d Report.table (Lift.column site₀ m J Λ₀ L j)
  · rw [carry_dead hj,carry_dead hj]
    exact ⟨fun _ _ _ => rfl, fun _ _ _ => by simp⟩

omit [Fintype V] in
theorem carry_pulse {F : PairStream ↥(slab s w R) K} :
    Lift.pulse site m J Λ (I.label s w) (carry S site m J Λ (I'.label s w) F ξ) =
      stacked S site m J Λ I I' F ξ := by
  ext ⟨j,x⟩ y
  change Lift.cellRows _ _ _ _ _ _ _ x y = _
  rw [carry_block]
  rfl

theorem carry_reverse {F : PairStream ↥(slab s w R) K} :
    Lift.reverse site m J Λ (I.label s w) (carry S site m J Λ (I'.label s w) F ξ) =
      stacked S site m J Λ I' I (fun j ξ x y => F j ξ y x) ξ := by
  ext ⟨j,x⟩ y
  change Lift.cellRows site m J Λ (I.label s w) j
    (carry S site m J Λ (I'.label s w) F ξ j) y x = _
  rw [carry_block]
  by_cases hj : j.val < S.time ξ <;>
    simp [stacked,noiseMatrix,block,raise,and_comm,hj,
      mul_comm (labelWeight _ _ _ _ _ _ _ _ x)]

theorem carry_current (hQ : ∀ x, Walk.Tame μ (Q x)) {L' : Option (Set ↥(slab s w R))} :
    (fun j : Fin K => Lift.cellRows site m J Λ L' j
      (carry S site m J Λ (I'.label s w) (fun j ξ => value (T.pairSeries Q j ξ)) ξ j)) =
        current S Q site m J Λ L' (I'.label s w) ξ := by
  funext j
  rw [carry_block,current]
  by_cases hj : j.val < S.time ξ
  · rw [ite_eq_left hj,ite_eq_left hj]
    congr 1
    funext x y
    exact T.pairSeries_univ j ξ x y hQ
  · rw [ite_eq_right hj,ite_eq_right hj]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint
end
