module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Matrix.Price

/-! Cost of one covered terminal projection with both marks. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Control

open MeasureTheory Finset Matrix Ladder Endpoint Report


open Schatten (norm Below)
open Ladder.Insert (Pick)
open Ladder.Walk (Entry)
open scoped Classical

variable {K J R L d u r m : ℕ} {s w A v : ℝ} {p : ℤ}

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
    {P : Protocol ↥(slab s w R) K} {ι : Type} {𝒯 : Test i j ν R L J A P ι}
    {g : ℕ → Record K → SpinConfiguration N → ℝ}

namespace Setup

variable {E : Setup 𝒯 g m v}

variable {p₀ ζ C₀ : ℝ} {b : Mode}

/-- The constants depend only on the shape parameter, the power in the row estimate
and its division constants. The price of a tested group can be chosen separately
for every order. -/
theorem applied_of_current (hA : 1 ≤ A) (hζ : 0 < ζ) (hζ' : ζ ≤ 1/1000) (hC : 1 ≤ C₀)
    (hq : 2 ≤ b.order p₀) :
    ∃ U > 0, ∃ Z > 0, ∀ {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
    {K J R L m ℓ : ℕ} {s w v : ℝ} {P : Protocol ↥(slab s w R) K} {ι : Type}
    {𝒯 : Test i j ν R L J A P ι} {g : ℕ → Record K → SpinConfiguration N → ℝ}
    {E : Setup 𝒯 g m v} {S : Low.Stop E.board.T} {act : ℕ → Record K → Prop}
    {δ₀ δ B C D X : ℝ},
      E.Safe act δ₀ D → 0 < δ₀ → δ₀ ≤ 1 → 4+402/δ₀ ≤ A → Layout E.board.Λ J ℓ δ →
      (∀ x, count P.site x K = m) → 0 ≤ C →
      Majorants S E.board.Q P.site m J E.board.Λ p₀ δ B C →
      E.board.Controlled S act p₀ δ B ζ C₀ X b → ∀ (a : Index 𝒯 m) (i₀ : ℕ) (ρ : ℝ),
      Paid D δ v (𝒯.order a.1) ρ → (2:ℝ)^i₀ * ρ ≤ 1 →
      (2:ℝ)^i₀ * (U * (𝒯.order a.1:ℝ)^3 * Lift.price E.board.Λ * ρ * (1+C)^4) ≤ 1 →
      ∀ I I' : Mark R, S.chance.tree.moment (b.order p₀)
        (E.board.portion S I I' (rangeTest 𝒯 m a)) ≤
          (2*Z*X*((2:ℝ)^i₀)^(-(ζ/8000))) * b.size δ B I I' := by
  obtain ⟨U,hU,hu⟩ := Board.jumps hA
  obtain ⟨Z,hZ,hz⟩ := Board.selected_le hζ hζ' hC hq
  refine ⟨U,hU,Z,hZ,fun {N i j ν K J R L m ℓ s w v P ι 𝒯 g E S act δ₀ δ B C D X}
    hs hδ₀ hδ₀' h₀ hl hm hc hmajor h a i₀ ρ hp h₁ h₂ I I' => ?_⟩
  obtain ⟨t,z,hz₁,hz₂,hz₃,hI⟩ := I.within E.radius s w
  have hz₀ : 0 < z := (one_div_pos.mpr (Nat.cast_pos.mpr E.radius)).trans_le hz₁
  have hδ : δ ≤ 1/1000 := hl.small.trans (by norm_num)
  have h₃ : (𝒯.start a.1).val ≤ lo a := le_max_left _ _
  have h₄ : hi a ≤ (𝒯.stop a.1).val := min_le_left _ _
  let T := hs.segment a.1 hI hz₁ hz₂ h₃ h₄
  have hj := hu (P := E.board) h.stop rfl hl (one_le_two.trans h.hp) h.hB hc hp.pos.le hmajor
    h₂ T (fun k ξ hk => hs.suborder_of_current hδ₀ hδ₀' hδ h₀ a.1 hI hz₁ hz₂ hz₀ hz₃ hp h₃ h₄ k ξ
      ((h.stop.live_iff k k.isLt ξ).mp hk)) I'
  obtain ⟨f,hf,hf'⟩ := hj
  have h₅ : (2:ℝ)^i₀ * √(roof D (𝒯.order a.1) z) ≤ I.size^δ := by
    refine (mul_le_mul_of_nonneg_left (hp.full I z hz₀ hz₃) (by positivity)).trans ?_
    rw [← mul_assoc]
    exact mul_le_of_le_one_left (Real.rpow_nonneg I.size_pos.le _) h₁
  have h₆ := hz h (roof_pos D (E.order_pos a.1) hz₀) h₅ T f hf hf'
  exact ((hs.covers a hI hz₁ hz₂ hm).moment h.stop (zero_lt_two.trans_le hq) h₆).trans_eq (by ring)

theorem applied (hA : 1 ≤ A) (hζ : 0 < ζ) (hζ' : ζ ≤ 1/1000) (hC : 1 ≤ C₀)
    (hq : 2 ≤ b.order p₀) :
    ∃ U > 0, ∃ Z > 0, ∀ {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
    {K J R L m ℓ : ℕ} {s w v : ℝ} {P : Protocol ↥(slab s w R) K} {ι : Type}
    {𝒯 : Test i j ν R L J A P ι} {g : ℕ → Record K → SpinConfiguration N → ℝ}
    {E : Setup 𝒯 g m v} {S : Low.Stop E.board.T} {act : ℕ → Record K → Prop}
    {δ B C D X : ℝ},
      E.Safe act δ D → 4+402/δ ≤ A → Layout E.board.Λ J ℓ δ →
      (∀ x, count P.site x K = m) → 0 ≤ C →
      Majorants S E.board.Q P.site m J E.board.Λ p₀ δ B C →
      E.board.Controlled S act p₀ δ B ζ C₀ X b → ∀ (a : Index 𝒯 m) (i₀ : ℕ) (ρ : ℝ),
      Paid D δ v (𝒯.order a.1) ρ → (2:ℝ)^i₀ * ρ ≤ 1 →
      (2:ℝ)^i₀ * (U * (𝒯.order a.1:ℝ)^3 * Lift.price E.board.Λ * ρ * (1+C)^4) ≤ 1 →
      ∀ I I' : Mark R, S.chance.tree.moment (b.order p₀)
        (E.board.portion S I I' (rangeTest 𝒯 m a)) ≤
          (2*Z*X*((2:ℝ)^i₀)^(-(ζ/8000))) * b.size δ B I I' := by
  obtain ⟨U,hU,Z,hZ,h⟩ := applied_of_current hA hζ hζ' hC hq
  exact ⟨U,hU,Z,hZ,fun {_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _} hs h₀ hl =>
    h hs hl.positive (hl.small.trans (by norm_num)) h₀ hl⟩

end Setup

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Control
end
