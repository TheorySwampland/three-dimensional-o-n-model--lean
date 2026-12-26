module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.One.Cost.Algebra

/-! A single low insertion into the raised innovation, with and without a mark on the result. -/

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

theorem linear_marked (hA : 1 ≤ A) (d : ℕ) [NeZero d] (hd : d ≤ 6) :
    ∃ D > 0, ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {K J m R ℓ : ℕ}
      {T : Walk μ K} {S : Low.Stop T} {s w p δ b c : ℝ}
      {Λ : Scale ↥(slab s w R)} {B : Column S ↥(slab s w R)},
      Λ.A = A → Control B m J ℓ Λ p δ b c →
      ∀ {a : ℝ} {ι : Type} [Fintype ι] {P : LowSplit S B.Q B.site m Λ p δ b a},
      (∀ U : Mark R, Nonempty (P.Package ℓ d U ι c)) →
      ∀ {η : ℝ}, 0 ≤ η → Stack B m J Λ p δ b η B.raised →
      Charged B m J Λ p δ b (D * Lift.price Λ * c * η) (B.linear d) := by
  obtain ⟨D,hD,h⟩ := Charge.single hA d hd
  refine ⟨9*D,by positivity,?_⟩
  intro Ω _ μ K J m R ℓ T S s w p δ b c Λ B hΛ hc a ι _ P hP η hη hg U
  obtain ⟨X⟩ := hP U
  have hp : 0 < p := zero_lt_one.trans_le hc.moment
  have hb : 0 ≤ b := zero_le_one.trans hc.bound
  have hc' := hc.nonneg
  have hv := Lift.price_pos Λ
  let D' := 2 * 4^(δ/2) * η
  have hd' : 0 ≤ D' := by unfold D'; positivity
  have hx := (((hg U).scale hp hc').add hc.moment (X.localCost.scale hp hd')).scale hp
    (mul_pos hD hv).le
  have hsize : D * Lift.price Λ * (c * η + D' * c) ≤ 9 * D * Lift.price Λ * c * η := by
    have h₁ := mul_le_mul_of_nonneg_right hc.layout.price hη
    unfold D'
    linarith only [mul_le_mul_of_nonneg_right h₁ (show 0 ≤ D * Lift.price Λ * c by positivity)]
  have he : 2 * power ≤ Λ.A/2 * (δ/2) := by
    linarith [hc.layout.moving,show 0 ≤ power by unfold LowSplit.power; positivity]
  have h₀ := h hΛ hc.layout.rank (by unfold fractionPower; norm_num)
    (by unfold fractionPower; norm_num) (Joint.Layout.speed hd) (by unfold LowSplit.rate; norm_num)
    S.le X.control.parts (B.adds_linear d) B.raised_symmetric B.raised_known
    (fun ξ => hg.bands hc.layout he ξ)
    (η' := fun ξ => norm 4 (Lift.pulse B.site m J Λ (U.label s w) (B.raised ξ)))
    (fun _ => le_rfl)
  refine ⟨_,hx.mono hb hsize,h₀.congr (fun _ _ _ => rfl) (fun ξ => ?_)⟩
  exact mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_right (X.unmarked_le ξ) (norm_nonneg _ _)) (mul_comm _ _).le)
      (mul_pos hD hv).le

theorem linear_plain (hA : 1 ≤ A) (d : ℕ) [NeZero d] (hd : d ≤ 6) :
    ∃ D > 0, ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {K J m R ℓ : ℕ}
      {T : Walk μ K} {S : Low.Stop T} {s w p δ b c : ℝ}
      {Λ : Scale ↥(slab s w R)} {B : Column S ↥(slab s w R)},
      Λ.A = A → Control B m J ℓ Λ p δ b c →
      ∀ {a : ℝ} {ι : Type} [Fintype ι] {P : LowSplit S B.Q B.site m Λ p δ b a},
      (∀ U : Mark R, Nonempty (P.Package ℓ d U ι c)) →
      Charge B.site m J Λ none S.time (B.linear d)
        (fun ξ => D * Lift.price Λ * c * norm 4 (Lift.pulse B.site m J Λ none (B.raised ξ))) := by
  obtain ⟨D,hD,h⟩ := Charge.unmarked hA d hd
  refine ⟨D,hD,?_⟩
  intro Ω _ μ K J m R ℓ T S s w p δ b c Λ B hΛ hc a ι _ P hP
  obtain ⟨X⟩ := hP none
  have h₀ := h hΛ hc.layout.rank (by unfold fractionPower; norm_num)
    (by unfold fractionPower; norm_num) (Joint.Layout.speed hd) (by unfold LowSplit.rate; norm_num)
    S.le X.control.parts (B.adds_linear d) B.raised_symmetric B.raised_known
    (η := fun ξ => norm 4 (Lift.pulse B.site m J Λ none (B.raised ξ)))
    (fun _ => le_rfl)
  refine h₀.congr (fun _ _ _ => rfl) fun ξ => ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (X.unmarked_le ξ) (mul_pos hD (Lift.price_pos Λ)).le)
    (norm_nonneg _ _)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.One
end
