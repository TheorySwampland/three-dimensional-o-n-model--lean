module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Drift.Cost.Double

/-! The principal drift of the actual pair. There are 98 terms on either side and
10 cross terms. All share the common schedule and one interpolation constant.
See positive/companion.md (3). -/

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

def principal (T : Walk μ K) (Q : ↥(slab s w R) → Ω → ℝ) :
    PairStream ↥(slab s w R) K :=
  fun j ξ x y => -(T.leftFlux Q j ξ x y + T.leftFlux Q j ξ y x + T.crossFlux Q j ξ x y)

/-- The cost before applying the common insertion constant. -/
def fluxCost (C : ℝ) := 9000*(C+1) + 1497600*(C*C)

theorem charged_principal (hA : 1 ≤ A) :
    ∃ D ≥ 1, ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {K m J ℓ R : ℕ} {T : Walk μ K}
      {S : Low.Stop T} {s w : ℝ} {Q : ↥(slab s w R) → Ω → ℝ} {site : Fin K → ↥(slab s w R)}
      {Λ : Scale ↥(slab s w R)} {p δ B C E a : ℝ} {P : LowSplit S Q site m Λ p δ B a}
      {v : Fin K → Record K → Ω → ℝ} {g : Fin K → Record K → ℝ}, Λ.A=A → Inputs P J ℓ v g C E →
      Prepared S Q site m J Λ p δ B C →
      ∀ I I' : Mark R, Charged P J I I' 206 (D*price Λ) (fluxCost C * a) (principal T Q) := by
  obtain ⟨D₁,h₁,r₁⟩ := charged_singles hA
  obtain ⟨D₂,h₂,r₂⟩ := charged_double hA 2 (by decide) (by decide)
  obtain ⟨D₃,h₃,r₃⟩ := charged_double hA 3 (by decide) (by decide)
  let D := 1+D₁+D₂+D₃
  refine ⟨D,by unfold D; linarith,fun {Ω} _ {μ K m J ℓ R T S s w Q site Λ p δ B C E a P v g} hΛ h hY I I' => ?_⟩
  have hp := Lift.price_pos Λ
  have hD₁ : D₁*price Λ ≤ D*price Λ := by gcongr; unfold D; linarith
  have hD₂ : D₂*price Λ ≤ D*price Λ := by gcongr; unfold D; linarith
  have hD₃ : D₃*price Λ ≤ D*price Λ := by gcongr; unfold D; linarith
  have hL (i i' : Mark R) : Charged P J i i' 98 (D*price Λ)
      ((3000*(C+1)+748800*(C*C))*a) (T.leftFlux Q) := by
    have h₄ := (r₁ hΛ h (M := fun j ξ => T.shiftHeat Q j ξ true)
      (fun j ξ => T.natural_shiftHeat Q j ξ true) (known_shiftHeat T Q) hY.same i i').weaken hD₁
    have h₅ := ((r₂ hΛ h i i' (h.second i)).weaken hD₂).scale
      (by norm_num : |(1/2:ℝ)| ≤ 1)
    have h₆ := ((r₃ hΛ h i i' (h.third i)).weaken hD₃).scale
      (by norm_num : |(-1/2:ℝ)| ≤ 1)
    rw [Fintype.card_bool] at h₅
    rw [Fintype.card_unit] at h₆
    refine Charged.mono (Charged.congr ((h₄.add h.moment h₅).add h.moment h₆)
      (fun j ξ _ x y => ?_)) h.provisional_nonneg ?_
    · rw [Walk.leftFlux]; ring
    · norm_num [Nat.choose]
      exact le_of_eq (by ring)
  have hR := (r₁ hΛ h (T.natural_otherHeat Q) (known_otherHeat T Q) hY.other I I').weaken hD₁
  refine (((hL I I').add h.moment (hL I' I).flip).add h.moment hR).neg.mono
    h.provisional_nonneg ?_
  exact le_of_eq (by unfold fluxCost; ring)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint
end
