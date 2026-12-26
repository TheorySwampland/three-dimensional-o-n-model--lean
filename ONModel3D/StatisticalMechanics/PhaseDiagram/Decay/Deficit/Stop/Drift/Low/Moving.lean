module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Drift.Low.Static
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Drift.Low.Shift

/-! The moving pieces and the third reply use only the Hilbert–Schmidt estimates.
The same argument applies to the sheets of the extra signal. See positive/pinch.md (8),
positive/insert.md (3). -/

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

open Ladder.Lift (MarkedColumns Piece TwinPiece Local Slot)

variable {P} {z : ℝ} {d : ℕ} [NeZero d]
  {X : Option (Set ↥(slab s w R)) → Record K →
    Matrix (Fin K) (Fin d → Slot ↥(slab s w R) K) ℝ}

/-- The unmarked cost after passing from first-slot cells to windows. -/
def dynamic (δ z : ℝ) := 2 * 4^(δ/2) * z

omit [NeZero d] in
theorem local_of_one (hr : Layout Λ J ℓ δ)
    (h : ∀ I : Mark R, One S.chance.tree p δ B z I (fun ξ => norm 2 (X (I.label s w) ξ)))
    (ξ : Record K) : Local Λ 2 (fun I => X I ξ) z (δ/2) := by
  constructor
  · have h₁ : norm 2 (X none ξ) ≤ z * 1^(δ/2) := (h none).weak ξ
    simpa only [Real.one_rpow,mul_one] using h₁
  · intro k hk c hc
    rw [hr.height] at hk
    rw [← Tag.region_atLevel hr.height hr.coord hk hc]
    exact (h (some (Tag.atLevel hk hc))).weak ξ

theorem new_of_one (hr : Layout Λ J ℓ δ) (hd : d ≤ 3)
    (hm : ∀ ξ, MarkedColumns fun I => X I ξ)
    (h : ∀ I : Mark R, One S.chance.tree p δ B z I (fun ξ => norm 2 (X (I.label s w) ξ)))
    (ξ : Record K) :
    Insert.NewGain (Lift.fine K Λ) (Lift.rankBase Λ) ℓ 2 (X none ξ) (dynamic δ z) (2*((d:ℝ)+3)) := by
  have hδ := hr.positive
  refine (hm ξ).newGain hr.rank (by omega) (by norm_num)
    (by positivity) ?_ (local_of_one hr h ξ).1 (local_of_one hr h ξ).2
  have hd' : (d:ℝ) ≤ 3 := by exact_mod_cast hd
  linarith [hr.reserve]

theorem moving_of_one (P : LowSplit S Q site m Λ p δ B a)
    (hr : Layout Λ J ℓ δ) (hd : d ≤ 3)
    (hk : ∀ I, Cut.Adapted S.chance.tree K Fin.val (X I))
    (hm : ∀ ξ, MarkedColumns fun I => X I ξ)
    (h : ∀ I : Mark R, One S.chance.tree p δ B z I (fun ξ => norm 2 (X (I.label s w) ξ)))
    (I : Mark R) :
    Piece S.chance.tree P.clock rate power Λ ℓ (I.label s w) X
      (fun _ => dynamic δ z) (fun ξ => norm 2 (X (I.label s w) ξ)) ∧
    TwinPiece Λ ℓ power (I.label s w) X
      (fun _ => dynamic δ z) (fun ξ => norm 2 (X (I.label s w) ξ)) := by
  have hδ := hr.positive
  have hd' : (d:ℝ) ≤ 3 := by exact_mod_cast hd
  have h₁ := Lift.moving_piece (fixed := P.clock) (γ := rate)
    (α := fun _ => z) (α' := fun ξ => norm 2 (X (I.label s w) ξ))
    hr.rank (by omega : d ≤ 6) (by positivity) hr.moving
    (by unfold power; linarith) hk hm (local_of_one hr h) (fun _ => le_rfl)
  exact ⟨h₁.1,h₁.2.1⟩

theorem Charges.first_norm (h : P.Charges z) (hp : 0 ≤ p) (I : Mark R) :
    One S.chance.tree p δ B z I (fun ξ => norm 2 (P.firstMoving (I.label s w) ξ)) :=
  (h.rest I).le hp (fun _ => norm_nonneg _ _) (P.firstMoving_le _)

theorem Charges.second_norm (h : P.Charges z) (hp : 0 ≤ p) (I : Mark R) :
    One S.chance.tree p δ B z I (fun ξ => norm 2 (P.secondMoving (I.label s w) ξ)) :=
  (h.moving I).le hp (fun _ => norm_nonneg _ _) (P.secondMoving_le _)

theorem dynamic_le (hr : Layout Λ J ℓ δ) (hz : 0 ≤ z) : dynamic δ z ≤ 8*z :=
  mul_le_mul_of_nonneg_right hr.price hz

theorem dynamic_one (hr : Layout Λ J ℓ δ) (hp : 1 ≤ p) (hB : 1 ≤ B) (hz : 0 ≤ z) :
    One S.chance.tree p δ B (8*z) (none : Mark R) (fun _ => dynamic δ z) := by
  refine One.of_const (by linarith) hB (by positivity) hr.positive.le
    (fun _ => by unfold dynamic; positivity) fun _ => ?_
  change dynamic δ z ≤ 8*z * 1^δ
  rw [Real.one_rpow,mul_one]
  exact dynamic_le hr hz

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.LowSplit
end
