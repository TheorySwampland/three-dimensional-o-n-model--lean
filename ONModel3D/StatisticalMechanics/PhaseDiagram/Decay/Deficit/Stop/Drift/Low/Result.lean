module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Drift.Low.Moving

/-! The three actual stopped reply matrices, with costs at both label exponents
and the time and window gains in each orientation. See positive/insert.md (3), (8), (9)
and positive/pinch.md (6)–(8). -/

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

variable {P} {z : ℝ}
open Ladder.Lift (phasePrice Piece TwinPiece)

theorem plain_price (hr : Layout Λ J ℓ δ) (hp : 1 ≤ p) (hB : 1 ≤ B)
    (ha : 0 ≤ a) (hz : 0 ≤ z) :
    One S.chance.tree p δ B (P.price z) (none : Mark R)
      (fun _ => phasePrice P.l a + dynamic δ z) := by
  have h₁ : One S.chance.tree p δ B (phasePrice P.l a) (none : Mark R)
      (fun _ => phasePrice P.l a) := by
    refine One.of_const (by linarith) hB (by unfold phasePrice; positivity)
      hr.positive.le (fun _ => by unfold phasePrice; positivity) fun _ => ?_
    change _ ≤ phasePrice P.l a * 1^δ
    rw [Real.one_rpow,mul_one]
  exact h₁.add hp (dynamic_one hr hp hB hz)

theorem marked_price (hr : Layout Λ J ℓ δ) (hp : 1 ≤ p) (hB : 1 ≤ B)
    (ha : 0 ≤ a) (hz : 0 ≤ z) {I : Mark R} {X : Record K → ℝ}
    (h : One S.chance.tree p δ B z I X) :
    One S.chance.tree p δ B (P.price z) I
      (fun ξ => phasePrice P.l a * I.size^δ + X ξ) := by
  have hi := I.size_pos
  have h₁ : One S.chance.tree p δ B (phasePrice P.l a) I (fun _ => phasePrice P.l a * I.size^δ) :=
    One.of_const (by linarith) hB (by unfold phasePrice; positivity)
      hr.positive.le (fun _ => by unfold phasePrice; positivity) fun _ => le_rfl
  exact h₁.add hp (h.mono (by linarith) (by linarith))

/-- The phase piece with the static innovation, and its moving correction. -/
def Charges.first (h : P.Charges z) (hr : Layout Λ J ℓ δ) (hK : K ≤ m^2) (hm : 0 < m)
    (hp : 1 ≤ p) (hB : 1 ≤ B) (ha : 0 ≤ a) (hz : 0 ≤ z) (I : Mark R) :
    P.Package ℓ 1 I Bool (P.price z) := by
  have hn := h.first_norm (by linarith)
  have h₁ := P.first_piece hr hK hm I
  have h₂ := P.moving_of_one hr (by decide : 1 ≤ 3)
    P.firstMoving_known P.firstMoving_marks hn I
  exact ⟨_,_,plain_price hr hp hB ha hz,marked_price hr hp hB ha hz (hn I),
    h₁.join h₂.1 P.sheet_first,fun h₃ => by omega⟩

/-- The initial triple and the moving second rows, including the two-copy estimate. -/
def Charges.second (h : P.Charges z) (hr : Layout Λ J ℓ δ) (hK : K ≤ m^2) (hm : 0 < m)
    (hp : 1 ≤ p) (hB : 1 ≤ B) (ha : 0 ≤ a) (hz : 0 ≤ z) (I : Mark R) :
    P.Package ℓ 2 I Bool (P.price z) := by
  have hn := h.second_norm (by linarith)
  have h₁ := P.second_piece hr hK hm I
  have h₂ := P.moving_of_one hr (by decide : 2 ≤ 3)
    P.secondMoving_known P.secondMoving_marks hn I
  exact ⟨_,_,plain_price hr hp hB ha hz,marked_price hr hp hB ha hz (hn I),
    h₁.1.join h₂.1 P.sheet_second,
    fun _ => h₁.1.join_twin h₂.1 P.sheet_second h₁.2 h₂.2⟩

/-- The third rows, whose full sheet is square-summable. -/
def Charges.thirdPackage (h : P.Charges z) (hr : Layout Λ J ℓ δ)
    (hp : 1 ≤ p) (hB : 1 ≤ B) (hz : 0 ≤ z) (I : Mark R) :
    P.Package ℓ 3 I Unit (8*z) := by
  have h₁ := P.moving_of_one hr (by decide : 3 ≤ 3)
    (X := fun I ξ => sheet site m I (S.reported Q 3 ξ))
    (fun I => S.adapted_reported site I Q 3 m) (S.marked_reported site Q m 3) h.third I
  exact ⟨_,_,dynamic_one hr hp hB hz,(h.third I).mono (by linarith) (by linarith),
    h₁.1.alone,fun _ => h₁.1.alone_twin h₁.2⟩

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.LowSplit
end
