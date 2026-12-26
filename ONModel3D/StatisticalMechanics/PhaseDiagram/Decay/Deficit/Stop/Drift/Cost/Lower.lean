module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Drift.Cost.Reply

/-! The noise after removing the single upward derivative. No provisional noise
bound enters this estimate. The shifted noise and the opposite correction are then
available for the drift. See positive/companion.md (3), (4). -/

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

theorem other_value (T : Walk μ K) (Q : ↥(slab s w R) → Ω → ℝ)
    (j : Fin K) (ξ : Record K) (x y : Entry ↥(slab s w R)) :
    value (T.otherHeat Q j ξ) x y =
      Pair.singles (T.reports Q j ξ) (T.pairSeries Q j ξ) y x := by
  change (Pair.low false (T.reports Q j ξ x y) * T.pairSeries Q j ξ x y) univ = _
  rw [Pair.low_right,Walk.turn_reports,Walk.turn_pair]

theorem drift_denom {x : ℝ} (hx : |x| ≤ 1/2) :
    0 < 1-x^2 ∧ |1-x^2| ≤ 1 ∧ |-(1-x^2)⁻¹| ≤ 2 := by
  have h : 3/4 ≤ 1-x^2 := by rw [← sq_abs]; nlinarith [abs_nonneg x]
  have h' : 0 < 1-x^2 := by linarith
  rw [abs_neg,abs_of_pos h',abs_of_pos (inv_pos.mpr h'),inv_le_iff_one_le_mul₀ h']
  exact ⟨h',by nlinarith,by linarith⟩

theorem lower_stack (hA : 1 ≤ A) (hC : 1 ≤ C) :
    ∃ D > 0, ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {K m J ℓ R : ℕ} {T : Walk μ K}
      {S : Low.Stop T} {s w : ℝ} {Q : ↥(slab s w R) → Ω → ℝ} {site : Fin K → ↥(slab s w R)}
      {Λ : Scale ↥(slab s w R)} {p δ B E a : ℝ} {P : LowSplit S Q site m Λ p δ B a}
      {v : Fin K → Record K → Ω → ℝ} {g : Fin K → Record K → ℝ}, Λ.A=A → Inputs P J ℓ v g C E →
      LowerBound S Q site m J Λ g p δ B (D * price Λ * a) := by
  obtain ⟨D₁,h₁,r₁⟩ := shift_stack hA hC 1 (by decide)
  obtain ⟨D₂,h₂,r₂⟩ := shift_stack hA hC 2 (by decide)
  obtain ⟨D₃,h₃,r₃⟩ := report_stack hA hC
  obtain ⟨D₄,h₄,r₄⟩ := other_stack hA hC
  refine ⟨2*(C*C + (D₁+D₂+D₃+D₄)),by positivity,fun {Ω} _ {μ K m J ℓ R T S s w Q site Λ p δ B E a P v g} hΛ h => ?_⟩
  have h₅ := (((r₁ hΛ h).add h.moment (r₂ hΛ h)).add h.moment (r₃ hΛ h)).add h.moment (r₄ hΛ h)
  have h₆ := h.mean_stack.add h.moment h₅
  have h₇ := h₆.scale (t := fun j ξ => -(1-T.drift j ξ ^ 2)⁻¹) h.positive zero_le_two
    fun j ξ hj => (drift_denom (S.small ξ j hj)).2.2
  unfold LowerBound
  refine Stacked.mono (h₇.congr (fun j ξ hj x y => ?_)) h.provisional_nonneg (le_of_eq (by ring))
  rw [S.heat_live hj P.tame (h.tame j ξ) (h.signal j ξ) (h.raw j ξ),
    T.lowerTable_eq Q j ξ P.tame,other_value]
  unfold correction
  ring

/-- Auxiliary costs for the single insertions of the drift. -/
structure Prepared (S : Low.Stop T) (Q : ↥(slab s w R) → Ω → ℝ)
    (site : Fin K → ↥(slab s w R)) (m J : ℕ) (Λ : Scale ↥(slab s w R)) (p δ B C : ℝ) : Prop where
  same : Stacked S site m J Λ p δ B (C+1) (fun j ξ => value (T.shiftHeat Q j ξ true))
  other : Stacked S site m J Λ p δ B (C+1) (fun j ξ => value (T.otherHeat Q j ξ))

theorem prepare (hA : 1 ≤ A) (hC : 1 ≤ C) :
    ∃ D > 0, ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {K m J ℓ R : ℕ} {T : Walk μ K}
      {S : Low.Stop T} {s w : ℝ} {Q : ↥(slab s w R) → Ω → ℝ} {site : Fin K → ↥(slab s w R)}
      {Λ : Scale ↥(slab s w R)} {p δ B E a : ℝ} {P : LowSplit S Q site m Λ p δ B a}
      {v : Fin K → Record K → Ω → ℝ} {g : Fin K → Record K → ℝ}, Λ.A=A → Inputs P J ℓ v g C E →
      D * price Λ * a ≤ 1 → HeatBound S Q site m J Λ p δ B C →
      Prepared S Q site m J Λ p δ B C := by
  obtain ⟨D₁,h₁,r₁⟩ := report_stack hA hC
  obtain ⟨D₂,h₂,r₂⟩ := other_stack hA hC
  refine ⟨D₁+D₂,by positivity,fun {Ω} _ {μ K m J ℓ R T S s w Q site Λ p δ B E a P v g} hΛ h hsmall hH => ?_⟩
  have h₃ : Stacked S site m J Λ p δ B C (T.heat Q) := hH
  have h₄ := h₃.scale (t := fun j ξ => 1-T.drift j ξ ^ 2) h.positive zero_le_one
    fun j ξ hj => (drift_denom (S.small ξ j hj)).2.1
  have hp := Lift.price_pos Λ
  have ha := h.nonneg
  have h₅ := fun (D : ℝ) (hD : D ≤ D₁+D₂) =>
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hD hp.le) ha).trans hsmall
  refine ⟨Stacked.mono ((h₄.add h.moment (r₁ hΛ h)).congr
    (fun j ξ hj x y => ?_)) h.provisional_nonneg ?_,
    (r₂ hΛ h).mono h.provisional_nonneg ?_⟩
  · rw [T.heatSeries_univ, mul_div_cancel₀ _ (drift_denom (S.small ξ j hj)).1.ne']
    rfl
  · linarith [h₅ D₁ (by linarith)]
  · linarith [h₅ D₂ (by linarith)]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint
end
