module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Drift.Cost.Flux
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Drift.Cost.Extra
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Drift.Cost.Mixed

/-! All pieces of the actual stopped drift with a single interpolation cost and
a single deterministic schedule. See positive/companion.md (3), positive/insert.md (9)
and the discrete correction in work/deficit.md. -/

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

/-- The full drift, on the times which actually occur in the walk. -/
def rest (S : Low.Stop T) (Q : ↥(slab s w R) → Ω → ℝ) : PairStream ↥(slab s w R) K :=
  fun j ξ => T.rest Q (S.chance.noise j ξ) j ξ

theorem charged_rest (hA : 1 ≤ A) (hC : 1 ≤ C) :
    ∃ D L : ℝ, 1 ≤ D ∧ 1 ≤ L ∧ ∀ (R J : ℕ) {y : ℝ}, 0 < y → ∃ X ≥ 0,
      ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {K m ℓ : ℕ} {T : Walk μ K}
      {S : Low.Stop T} {s w : ℝ} {Q : ↥(slab s w R) → Ω → ℝ} {site : Fin K → ↥(slab s w R)}
      {Λ : Scale ↥(slab s w R)} {p δ B E a b : ℝ} {P : LowSplit S Q site m Λ p δ B a}
      {v : Fin K → Record K → Ω → ℝ} {g : Fin K → Record K → ℝ},
      Λ.A=A → Λ.v=y → Inputs P J ℓ v g C E → D*a ≤ 1 → (∀ x ω, |Q x ω| ≤ 1) →
      (∀ j : Fin K, ∀ ξ, j.val < S.time ξ → T.wide j.val ξ (fun _ => 1) ≤ 2) →
      (∀ j ξ ω, |T.raw j ξ ω| ≤ b) → 0 ≤ b → b ≤ 1 →
      X*b*((K:ℝ)*b^2 + E^2) ≤ a * ((R:ℝ)+1)^(-2*δ) →
      Prepared S Q site m J Λ p δ B C →
      ∀ I I' : Mark R, Charged P J I I' 208 (D*price Λ) (L*a) (rest S Q) := by
  obtain ⟨D₁,h₁,r₁⟩ := charged_principal hA
  obtain ⟨D₂,h₂,r₂⟩ := charged_extra hA hC
  let D := D₁+10000*D₂
  let L := fluxCost C + D₂*(C*C)+1
  have hD : 1 ≤ D := by unfold D; linarith
  have hL : 1 ≤ L := by
    have h₃ : 0 ≤ fluxCost C + D₂*(C*C) := by unfold fluxCost; positivity
    exact le_add_of_nonneg_left h₃
  refine ⟨D,L,hD,hL,fun R J {y} hy => ?_⟩
  obtain ⟨X,hX,r₃⟩ := charged_mixed J R hy
  refine ⟨X,hX,fun {Ω} _ {μ K m ℓ T S s w Q site Λ p δ B E a b P v g} hΛ hy' h hsmall
    hQ hw hb hb₀ hb₁ hx hY I I' => ?_⟩
  have h₃ : D₂*a ≤ 1/10000 := by
    unfold D at hsmall
    nlinarith [mul_nonneg (show 0 ≤ D₁ by linarith) h.nonneg]
  have h₄ := one_le_mul_of_one_le_of_one_le hD h.layout.rank.one_le_price
  have h₅ := (r₁ hΛ h hY I I').weaken
    (mul_le_mul_of_nonneg_right (show D₁ ≤ D by unfold D; linarith) (Lift.price_pos Λ).le)
  have h₆ := (r₂ hΛ h h₃ I I').weaken h₄
  have h₇ := (r₃ hy' h hQ hw hb hb₀ hb₁ hx I I').weaken h₄
  refine Charged.mono (Charged.congr ((h₅.add h.moment h₆).add h.moment h₇)
    (fun j ξ hj x y => ?_)) h.provisional_nonneg (le_of_eq (by unfold L; ring))
  exact S.rest_live hj Q (v j ξ) x y

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint
end
