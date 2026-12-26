module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.One.Cost.Group

/-! A uniform estimate for the principal drift, at all scalar thresholds and on bounded observables. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.One

open MeasureTheory Finset Matrix Ladder Endpoint Schatten
open Ladder.Insert (Scale)
open Walk (Entry)
open Report (Record)
open scoped Classical

open Joint (Mark Layout)
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {K J m R ℓ : ℕ}
  {T : Walk μ K} {S : Low.Stop T} {s w u p δ b C : ℝ}
  {Λ : Scale ↥(slab s w R)}
  {B : Column S ↥(slab s w R)}

open Joint (LowSplit)
open Joint.LowSplit (power rate fractionPower)
variable {d : ℕ} {A D E a c z η : ℝ}

structure Principal (A C D : ℝ) : Prop where
  positive : 0 < D
  marked : ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {K J m R ℓ : ℕ}
      {T : Walk μ K} {S : Low.Stop T} {s w p δ b c : ℝ}
      {Λ : Scale ↥(slab s w R)} {B : Column S ↥(slab s w R)},
      Λ.A = A → Control B m J ℓ Λ p δ b c →
      Masked B m J Λ p δ b (2*C) →
      ∀ {η : ℝ}, 0 ≤ η → Stack B m J Λ p δ b η B.raised →
      Charged B m J Λ p δ b (D * Lift.price Λ * (c*η + c^2)) B.main
  plain : ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {K J m R ℓ : ℕ}
      {T : Walk μ K} {S : Low.Stop T} {s w p δ b c : ℝ}
      {Λ : Scale ↥(slab s w R)} {B : Column S ↥(slab s w R)},
      Λ.A = A → Control B m J ℓ Λ p δ b c →
      Masked B m J Λ p δ b (2*C) →
      Charge B.site m J Λ none S.time B.main
        (fun ξ => D * Lift.price Λ * (c * norm 4 (Lift.pulse B.site m J Λ none (B.raised ξ)) + c^2))

theorem principal (hA : 1 ≤ A) (hC : 1 ≤ C) : ∃ D, Principal A C D := by
  obtain ⟨D₁,h₁,f₁⟩ := direct_marked hA
  obtain ⟨D₂,h₂,f₂⟩ := direct_plain hA
  obtain ⟨D₃,h₃,f₃⟩ := double_cost hA
  have hC' := zero_lt_one.trans_le hC
  let D := D₁+D₂+D₃*(2*C)
  have h (x c r t : ℝ) (hx : x ≤ D) (hc : 0 ≤ c) (hr : 0 ≤ r) (ht : 0 ≤ t) :
      x * r * c * t + D₃ * r * c^2 * (2*C) ≤ D * r * (c*t + c^2) := by
    have h₄ : D₃ * (2*C) ≤ D := by unfold D; linarith
    linarith only [mul_le_mul_of_nonneg_right hx (show 0 ≤ r*c*t by positivity),
      mul_le_mul_of_nonneg_right h₄ (show 0 ≤ r*c^2 by positivity)]
  refine ⟨D,by unfold D; positivity,?_,?_⟩
  · intro Ω _ μ K J m R ℓ T S s w p δ b c Λ B hΛ hc hm η hη hg
    rw [main_eq]
    exact ((f₁ hΛ hc hη hg).add hc.moment (f₃ hΛ hc (by positivity) hm)).mono
      (zero_le_one.trans hc.bound) (h _ _ _ _ (by unfold D; linarith [mul_pos h₃ (by positivity :
        0 < 2*C)]) hc.nonneg (Lift.price_pos Λ).le hη)
  · intro Ω _ μ K J m R ℓ T S s w p δ b c Λ B hΛ hc hm
    rw [main_eq]
    exact ((f₂ hΛ hc).add (f₃ hΛ hc (by positivity) hm).plain).congr (fun _ _ _ => rfl)
      fun ξ => h _ _ _ _ (by unfold D; linarith [mul_pos h₃ (by positivity :
        0 < 2*C)]) hc.nonneg (Lift.price_pos Λ).le (norm_nonneg _ _)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.One
end
