module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.One.Multiplier
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Drift.Pure.Result

/-! A common cost for repeated low insertions in any of the first three degrees. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.One

open MeasureTheory Finset Matrix Ladder Endpoint Schatten
open Ladder.Insert (Scale)
open Walk (Entry)
open Report (Record)
open scoped Classical

open Joint (Mark Snapshot Layout)
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {K J m R ℓ : ℕ}
  {T : Walk μ K} {S : Low.Stop T} {s w u p δ b C : ℝ}
  {Λ : Scale ↥(slab s w R)}
  {k : Fin K} {ξ : Record K} {a : Mark R → ℝ}


/-- All the multipliers for one observation scale. -/
structure Rule (A D : ℝ) : Prop where
  two : 2 ≤ D
  insert : ∀ d : ℕ, ∀ [NeZero d], d ≤ 3 → Step A d D

theorem rule {A : ℝ} (hA : 1 ≤ A) : ∃ D, Rule A D := by
  obtain ⟨d₁,h₁,f₁⟩ := step A hA 1 (by decide)
  obtain ⟨d₂,h₂,f₂⟩ := step A hA 2 (by decide)
  obtain ⟨d₃,h₃,f₃⟩ := step A hA 3 (by decide)
  refine ⟨2 + d₁ + d₂ + d₃,by linarith,?_⟩
  intro d hd hd'
  have := NeZero.ne d
  rcases (show d = 1 ∨ d = 2 ∨ d = 3 by omega) with h | h | h
  · subst d; exact @f₁ (2+d₁+d₂+d₃) (by linarith)
  · subst d; exact @f₂ (2+d₁+d₂+d₃) (by linarith)
  · subst d; exact @f₃ (2+d₁+d₂+d₃) (by linarith)

namespace Rule

variable {A D : ℝ} (h : Rule A D)
include h

theorem two_le (hr : Layout Λ J ℓ δ) (hu : 0 < u) (hu' : u ≤ 1) (hC : 1 ≤ C) :
    2 ≤ multiplier D (atRadius Λ hu) δ C := by
  have hδ := hr.positive
  have h₁ := (rank_enlarge hr.rank hu hu').one_le_price
  have h₂ := Real.one_le_rpow (by norm_num : (1:ℝ) ≤ 4) (by positivity : 0 ≤ δ/2)
  exact h.two.trans ((le_mul_of_one_le_right (zero_le_two.trans h.two) h₁).trans
    (le_mul_of_one_le_right (by have := h.two; positivity)
      (one_le_mul_of_one_le_of_one_le h₂ hC)))

theorem price (B : Column S ↥(slab s w R)) (hΛ : Λ.A = A) (hr : Layout Λ J ℓ δ)
    (hs : Snapshot T B.Q B.site m J Λ k ξ δ C a) (hC : 1 ≤ C)
    (hu : 0 < u) (hu' : u ≤ 1) :
    Pair.Price (One.price B.site m J (atRadius Λ hu) k a)
      (T.responses B.Q k ξ (B.v k ξ)) J (multiplier D (atRadius Λ hu) δ C * B.energy ξ k) :=
  price_rule hs.nonneg
    (mul_nonneg (zero_le_two.trans (h.two_le hr hu hu' hC)) (Real.sqrt_nonneg _)) _
    (fun d _ hd => h.insert d hd B hΛ hr hs hu hu')

end Rule

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.One
end
