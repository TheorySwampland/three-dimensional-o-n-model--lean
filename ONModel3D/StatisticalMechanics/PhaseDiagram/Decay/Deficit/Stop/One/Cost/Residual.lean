module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.One.Cost.Principal

/-! Charging all corrections that contain the extra signal to its total predictable energy. -/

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

def shift (B : Column S ↥(slab s w R)) := B.extra + (-B.correction 1) + (-B.correction 2)

structure Residual (A C D : ℝ) : Prop where
  positive : 0 < D
  pay : ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {K J m R ℓ : ℕ}
      {T : Walk μ K} {S : Low.Stop T} {s w p δ b : ℝ}
      {Λ : Scale ↥(slab s w R)} {B : Column S ↥(slab s w R)}, Λ.A = A → Layout Λ J ℓ δ →
      ∀ {u : ℝ} (hu : 0 < u), u ≤ 1 → Λ.v ≤ u → 1 ≤ p → 1 ≤ b →
      Joint.Majorants S B.Q B.site m J Λ p δ b C → ∀ {E : ℝ}, 0 ≤ E → B.Budget E →
      D * Lift.price (atRadius Λ hu) * E ≤ 1/10000 →
      Stack B m J (atRadius Λ hu) p δ b (D * Lift.price (atRadius Λ hu) * E) (shift B) ∧
      Charged B m J (atRadius Λ hu) p δ b (D * Lift.price (atRadius Λ hu) * E) B.pure

theorem residual (hA : 1 ≤ A) (hC : 1 ≤ C) : ∃ D, Residual A C D := by
  obtain ⟨D₁,h₁,f₁⟩ := major_correction hA 1 (by decide)
  obtain ⟨D₂,h₂,f₂⟩ := major_correction hA 2 (by decide)
  obtain ⟨D₃,h₃⟩ := rule hA
  have hC₀ := zero_le_one.trans hC
  have hC' := zero_lt_one.trans_le hC
  have h₃' := zero_lt_two.trans_le h₃.two
  let D := 2*C + 4*C^2*(D₁+D₂+D₃)
  refine ⟨D,by unfold D; positivity,?_⟩
  intro Ω _ μ K J m R ℓ T S s w p δ b Λ B hΛ hr u hu hu' hv hp hb hM E hE he hm
  have hp' := zero_lt_one.trans_le hp
  have hb' := zero_le_one.trans hb
  let Y := atRadius Λ hu
  have hy := (rank_enlarge hr.rank hu hu').one_le_price
  have hy₀ := Lift.price_pos Y
  have hδ : 4^(δ/2) ≤ (4:ℝ) := by linarith [hr.price]
  constructor
  · have hx : Stack B m J Y p δ b (2*E*C) B.extra := B.major_extra hu hv hE he hp' hM
    have h₄ : Stack B m J Y p δ b (D₁ * Lift.price Y * (4^(δ/2)*C*E)*C) (B.correction 1) :=
      f₁ B hΛ hr hu hu' hv hC₀ hE he hp' hM
    have h₅ : Stack B m J Y p δ b (D₂ * Lift.price Y * (4^(δ/2)*C*E)*C) (B.correction 2) :=
      f₂ B hΛ hr hu hu' hv hC₀ hE he hp' hM
    refine ((hx.add (h₄.neg hp'.le) hp).add (h₅.neg hp'.le) hp).mono hb' ?_
    change _ ≤ D * Lift.price Y * E
    change 1 ≤ Lift.price Y at hy
    unfold D
    linarith only [mul_le_mul_of_nonneg_right hy (show 0 ≤ E*C by positivity),
      mul_le_mul_of_nonneg_right hδ (show 0 ≤ (D₁+D₂)*Lift.price Y*C^2*E by positivity),
      show 0 ≤ D₃*Lift.price Y*C^2*E by positivity]
  · let t := multiplier D₃ Y δ C * E
    have ht : 0 ≤ t := mul_nonneg (multiplier_nonneg h₃'.le Y δ hC₀) hE
    have ht' : t*C ≤ D * Lift.price Y * E := by
      unfold t multiplier D
      linarith only [mul_le_mul_of_nonneg_right hδ (show 0 ≤ D₃*Lift.price Y*C^2*E by positivity),
        show 0 ≤ (D₁+D₂)*Lift.price Y*C^2*E by positivity,show 0 ≤ C*Lift.price Y*E by positivity]
    have ht₀ : t ≤ 1/10000 := (le_mul_of_one_le_right ht hC).trans (ht'.trans hm)
    refine (pure_charged B h₃ hΛ hr hM hp' hC hu hu' hv hE he ht₀).mono hb' ?_
    refine le_trans ?_ ht'
    exact mul_le_mul_of_nonneg_right (show 10000*t^2 ≤ t by nlinarith) hC₀

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.One
end
