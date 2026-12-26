module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Drift.Cost.Window
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Drift.Single

/-! Pricing the single insertions into the shifted noise and the other-side
observation. These are precisely the linear factors in positive/companion.md (3). -/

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

theorem charged_single (hA : 1 ≤ A) (d : ℕ) [NeZero d] (hd : d ≤ 3) :
    ∃ D > 0, ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {K m J ℓ R : ℕ} {T : Walk μ K}
      {S : Low.Stop T} {s w : ℝ} {Q : ↥(slab s w R) → Ω → ℝ} {site : Fin K → ↥(slab s w R)}
      {Λ : Scale ↥(slab s w R)} {p δ B C E a : ℝ} {P : LowSplit S Q site m Λ p δ B a}
      {v : Fin K → Record K → Ω → ℝ} {g : Fin K → Record K → ℝ}, Λ.A=A → Inputs P J ℓ v g C E →
      ∀ {ι : Type} [Fintype ι] {M : Fin K → Record K → Form ↥(slab s w R)},
      (∀ j ξ, Natural (M j ξ)) → (∀ j : Fin K, Report.Known j.val fun ξ => value (M j ξ)) →
      Stacked S site m J Λ p δ B (C+1) (fun j ξ => value (M j ξ)) →
      ∀ (I I' : Mark R), P.Package ℓ d I ι (40*a) →
      Charged P J I I' (2*Fintype.card ι) (D*price Λ) (1000*a*(C+1))
        (fun j ξ => Pair.single d (T.reports Q j ξ) (M j ξ)) := by
  obtain ⟨D,hD,h₀⟩ := Lift.paid_single hA d (by omega)
  refine ⟨D,hD,fun {Ω} _ {μ K m J ℓ R T S s w Q site Λ p δ B C E a P v g} hΛ h {ι} _ {M} hM hk hY I I' U => ?_⟩
  have hC := h.common
  have ha := h.nonneg
  obtain ⟨y,hy,hB⟩ := hY.bands h.layout h.one (by linarith [h.reserve])
    h.provisional_nonneg (by positivity) I'
  have hs := one_times_old h.moment (by positivity : 0 ≤ 40*a) (by positivity : 0 ≤ 24*(C+1))
    U.plain U.localCost hy (hY I I')
  let G := carry S site m J Λ (I'.label s w) fun j ξ => value (M j ξ)
  let F := carry S site m J Λ (I'.label s w) fun j ξ => Pair.single d (T.reports Q j ξ) (M j ξ)
  have h₁ := h₀ hΛ h.layout.rank (by norm_num [fractionPower] : 0 ≤ fractionPower)
    (by norm_num [fractionPower]) (Layout.speed (by omega : d ≤ 6)) (by norm_num [rate] : rate ≤ 1/3)
    (τ := S.time) (G := G) (F := F) (η := y)
    (η' := stackFee S site m J Λ I I' (fun j ξ => value (M j ξ))) U.control.parts
    (fun j ξ _ => carry_adds (T.natural_reports Q) hM (U := S.reported Q d)
      (fun _ _ hl => S.reported_live hl d) ξ j)
    (carry_symmetric hM) (fun j => carry_known hk j) hB (fun ξ => by
      unfold G
      rw [carry_pulse]
      exact le_rfl)
  refine ⟨_,hs.mono h.provisional_nonneg (le_of_eq (by ring)),
    h₁.congr (fun j ξ hl => ?_) fun _ => le_rfl⟩
  unfold F
  rw [carry_block,ite_eq_left hl]

theorem charged_singles (hA : 1 ≤ A) :
    ∃ D > 0, ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {K m J ℓ R : ℕ} {T : Walk μ K}
      {S : Low.Stop T} {s w : ℝ} {Q : ↥(slab s w R) → Ω → ℝ} {site : Fin K → ↥(slab s w R)}
      {Λ : Scale ↥(slab s w R)} {p δ B C E a : ℝ} {P : LowSplit S Q site m Λ p δ B a}
      {v : Fin K → Record K → Ω → ℝ} {g : Fin K → Record K → ℝ}, Λ.A=A → Inputs P J ℓ v g C E →
      ∀ {M : Fin K → Record K → Form ↥(slab s w R)},
      (∀ j ξ, Natural (M j ξ)) → (∀ j : Fin K, Report.Known j.val fun ξ => value (M j ξ)) →
      Stacked S site m J Λ p δ B (C+1) (fun j ξ => value (M j ξ)) →
      ∀ I I' : Mark R, Charged P J I I' 10 (D*price Λ) (3000*a*(C+1))
        (fun j ξ => Pair.singles (T.reports Q j ξ) (M j ξ)) := by
  obtain ⟨D₁,h₁,r₁⟩ := charged_single hA 1 (by decide)
  obtain ⟨D₂,h₂,r₂⟩ := charged_single hA 2 (by decide)
  obtain ⟨D₃,h₃,r₃⟩ := charged_single hA 3 (by decide)
  let D := D₁+D₂+D₃
  refine ⟨D,by unfold D; positivity,fun {Ω} _ {μ K m J ℓ R T S s w Q site Λ p δ B C E a P v g} hΛ h {M} hM hk hY I I' => ?_⟩
  have hp := Lift.price_pos Λ
  have s₁ := (r₁ hΛ h hM hk hY I I' (h.first I)).weaken (show D₁*price Λ ≤ D*price Λ by
    gcongr; unfold D; linarith)
  have s₂ := (r₂ hΛ h hM hk hY I I' (h.second I)).weaken (show D₂*price Λ ≤ D*price Λ by
    gcongr; unfold D; linarith)
  have s₃ := (r₃ hΛ h hM hk hY I I' (h.third I)).weaken (show D₃*price Λ ≤ D*price Λ by
    gcongr; unfold D; linarith)
  have hs := (s₁.add h.moment s₂).add h.moment s₃
  rw [Fintype.card_bool,Fintype.card_unit] at hs
  exact hs.mono h.provisional_nonneg (le_of_eq (by ring))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint
end
