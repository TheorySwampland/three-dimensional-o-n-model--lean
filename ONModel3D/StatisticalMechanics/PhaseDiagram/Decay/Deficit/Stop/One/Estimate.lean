module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.One.Start

/-! The deterministic form of the column estimates, with constants chosen before the
protocol and the reporting rate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.One

open MeasureTheory Finset Ladder Endpoint
open Ladder.Insert (Scale)
open Report (Record)
open scoped Classical

variable {Ω V ι : Type} [MeasurableSpace Ω] {μ : Measure Ω} {J K m : ℕ}
  {T : Walk μ K} {S : Low.Stop T} [Fintype V] [DecidableEq V] [Fintype ι]
  {Λ : Scale V} {τ : ℝ}


open Column

/-- The constant for the change of a bounded observable. -/
structure Bound (ε C : ℝ) : Prop where
  error : 0 < ε
  pos : 0 < C
  stable : ∀ {Ω V ι : Type} [MeasurableSpace Ω] {μ : Measure Ω} {J K m : ℕ}
      {T : Walk μ K} {S : Low.Stop T} [Fintype V] [DecidableEq V] [Fintype ι]
      {Λ : Scale V} {τ : ℝ} {B : Column S V} {P : Panel B.site m J Λ ι} {I : Option (Set V)}
      {a : Record K → ℝ}, B.Meter P I τ a →
    ∀ q : ℝ, 0 ≤ q → q ≤ ε → strength Λ.v τ ≤ q →
    let w := weight B.site m J Λ I
    (∀ ξ, ‖B.path w 0 ξ‖ ≤ 3) →
    (∀ ξ, a ξ ^ 2 ≤ q * (1 + B.pulse w ξ ^ 2)) →
    S.chance.tree.mean (fun ξ => B.distance w ξ ^ 2) ≤ C * q

theorem bound : ∃ ε C : ℝ, Bound ε C := by
  obtain ⟨ε,hε,C,hC,h₁⟩ := response_stable
  refine ⟨ε,C*(1+(3:ℝ)^2),hε,by positivity,?_⟩
  intro Ω V ι _ μ J K m T S _ _ _ Λ τ B P I a h q hq hq' ht w hz ha
  exact h₁ h q (3^2) hq hq' ht (fun ξ => pow_le_pow_left₀ (norm_nonneg _) (hz ξ) 2) ha

theorem Bound.halted {ε C q α : ℝ} (hc : Bound ε C)
    {B : Column S V} {P : Panel B.site m J Λ ι} {I : Option (Set V)} {a : Record K → ℝ}
    {act : ℕ → Record K → Prop} (ht : ∀ ξ, S.time ξ = Schatten.clock act K ξ)
    (h : B.Meter P I τ (fun ξ => 10 * a ξ)) (hq : 0 ≤ q) (hq' : q ≤ ε)
    (hs : strength Λ.v τ ≤ q) (hα : 200*α^2 ≤ q)
    (hz : ∀ ξ, ‖B.path (weight B.site m J Λ I) 0 ξ‖ ≤ 3)
    (ha : ∀ ξ, a ξ ≤ α * (1 + B.pulse (weight B.site m J Λ I) ξ)) :
    S.chance.tree.mean (Joint.variation Report.final (weight B.site m J Λ I) Report.table act
      (T.single B.Q B.F)) ≤ C*q := by
  refine (B.final_le I ht).trans (hc.stable h q hq hq' hs hz fun ξ => ?_)
  let z := B.pulse (weight B.site m J Λ I) ξ
  have h₁ := pow_le_pow_left₀ (h.nonneg ξ)
    (mul_le_mul_of_nonneg_left (ha ξ) (by norm_num : (0:ℝ) ≤ 10)) 2
  refine h₁.trans ?_
  change (10 * (α * (1+z))) ^ 2 ≤ q * (1+z^2)
  have h₂ := mul_le_mul_of_nonneg_left (sq_nonneg (1-z)) (sq_nonneg α)
  linarith only [h₂,mul_le_mul_of_nonneg_right hα (by positivity : 0 ≤ 1+z^2)]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.One
end
