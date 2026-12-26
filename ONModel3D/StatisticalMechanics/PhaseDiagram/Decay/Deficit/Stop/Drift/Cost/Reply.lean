module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Drift.Cost.Mean

/-! Combining the two shift responses and the three reported responses with their
actual orders. All constants are independent of the maximum order. See positive/insert.md (4). -/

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

namespace Inputs

variable (h : Inputs P J ℓ v g C E)

def first (I : Mark R) : P.Package ℓ 1 I Bool (40*a) :=
  (h.charges.first h.layout h.horizon h.count h.one h.provisional h.nonneg h.nonneg I).mono
    h.provisional_nonneg (P.price_le h.nonneg)

def second (I : Mark R) : P.Package ℓ 2 I Bool (40*a) :=
  (h.charges.second h.layout h.horizon h.count h.one h.provisional h.nonneg h.nonneg I).mono
    h.provisional_nonneg (P.price_le h.nonneg)

def third (I : Mark R) : P.Package ℓ 3 I Unit (40*a) :=
  (h.charges.thirdPackage h.layout h.one h.provisional h.nonneg I).mono
    h.provisional_nonneg (by linarith [h.nonneg])

end Inputs

/-- Applying the insertion on the same side as the observation to the shift responses. -/
theorem shift_stack (hA : 1 ≤ A) (hC : 1 ≤ C) (d : ℕ) [NeZero d] (hd : d ≤ 3) :
    ∃ D > 0, ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {K m J ℓ R : ℕ} {T : Walk μ K}
      {S : Low.Stop T} {s w : ℝ} {Q : ↥(slab s w R) → Ω → ℝ} {site : Fin K → ↥(slab s w R)}
      {Λ : Scale ↥(slab s w R)} {p δ B E a : ℝ} {P : LowSplit S Q site m Λ p δ B a}
      {v : Fin K → Record K → Ω → ℝ} {g : Fin K → Record K → ℝ}, Λ.A=A → Inputs P J ℓ v g C E →
      Stacked S site m J Λ p δ B (D * price Λ * a)
        (correction T Q d (fun j ξ => T.responses Q j ξ (v j ξ))) := by
  obtain ⟨D,hD,h₁⟩ := same_stack hA d hd
  refine ⟨D*3*C*(C*C),by positivity,fun {Ω} _ {μ K m J ℓ R T S s w Q site Λ p δ B E a P v g} hΛ h => ?_⟩
  have he := h.energy
  have hp := Lift.price_pos Λ
  refine (h₁ hΛ h (U := shifted S Q v d) (by positivity : 0 ≤ 3*E*C)
    (fun j ξ => T.natural_responses Q j ξ (v j ξ)) (fun _ _ hj => shifted_live hj Q)
    (marked_shifted hd P.tame h.tame site m)
    (h.majorants.shifted h.layout hd P.tame h.tame h.positive he h.paid)).mono h.provisional_nonneg ?_
  refine le_trans (le_of_eq (by ring : _ = D*3*C*(C*C)*price Λ*E)) ?_
  exact mul_le_mul_of_nonneg_left h.energy_le (by positivity)

/-- The third report needs no static subtraction. -/
theorem report_stack (hA : 1 ≤ A) (hC : 1 ≤ C) :
    ∃ D > 0, ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {K m J ℓ R : ℕ} {T : Walk μ K}
      {S : Low.Stop T} {s w : ℝ} {Q : ↥(slab s w R) → Ω → ℝ} {site : Fin K → ↥(slab s w R)}
      {Λ : Scale ↥(slab s w R)} {p δ B E a : ℝ} {P : LowSplit S Q site m Λ p δ B a}
      {v : Fin K → Record K → Ω → ℝ} {g : Fin K → Record K → ℝ}, Λ.A=A → Inputs P J ℓ v g C E →
      Stacked S site m J Λ p δ B (D * price Λ * a) (correction T Q 3 (T.reports Q)) := by
  obtain ⟨D,hD,h₁⟩ := same_stack hA 3 (by decide)
  refine ⟨D*(C*C),by positivity,fun {Ω} _ {μ K m J ℓ R T S s w Q site Λ p δ B E a P v g} hΛ h => ?_⟩
  exact (h₁ hΛ h h.nonneg (T.natural_reports Q) (fun _ _ hj => S.reported_live hj 3)
    (S.marked_reported site Q m 3) h.charges.third).mono h.provisional_nonneg (le_of_eq (by ring))

/-- The other side uses all three low replies. -/
theorem other_stack (hA : 1 ≤ A) (hC : 1 ≤ C) :
    ∃ D > 0, ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {K m J ℓ R : ℕ} {T : Walk μ K}
      {S : Low.Stop T} {s w : ℝ} {Q : ↥(slab s w R) → Ω → ℝ} {site : Fin K → ↥(slab s w R)}
      {Λ : Scale ↥(slab s w R)} {p δ B E a : ℝ} {P : LowSplit S Q site m Λ p δ B a}
      {v : Fin K → Record K → Ω → ℝ} {g : Fin K → Record K → ℝ}, Λ.A=A → Inputs P J ℓ v g C E →
      Stacked S site m J Λ p δ B (D * price Λ * a)
        (fun j ξ => value (T.otherHeat Q j ξ)) := by
  obtain ⟨D₁,h₁,r₁⟩ := reverse_stack hA 1 (by decide)
  obtain ⟨D₂,h₂,r₂⟩ := reverse_stack hA 2 (by decide)
  obtain ⟨D₃,h₃,r₃⟩ := reverse_stack hA 3 (by decide)
  refine ⟨(D₁+D₂+D₃)*40*(C*C),by positivity,fun {Ω} _ {μ K m J ℓ R T S s w Q site Λ p δ B E a P v g} hΛ h => ?_⟩
  have ha : 0 ≤ 40*a := by linarith [h.nonneg]
  have ht := ((r₁ hΛ h ha h.first).add h.moment (r₂ hΛ h ha h.second)).add h.moment
    (r₃ hΛ h ha h.third)
  refine Stacked.mono (ht.congr (fun j ξ _ x y => ?_)) h.provisional_nonneg (le_of_eq (by ring))
  change Pair.singles (T.reports Q j ξ) (T.pairSeries Q j ξ) y x =
    (Pair.low false (T.reports Q j ξ x y) * T.pairSeries Q j ξ x y) univ
  rw [Pair.low_right,Walk.turn_reports,Walk.turn_pair]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint
end
