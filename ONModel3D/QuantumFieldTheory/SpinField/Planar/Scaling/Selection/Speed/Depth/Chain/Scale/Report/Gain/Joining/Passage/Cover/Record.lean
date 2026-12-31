module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Draw.Channel

/-! A canonical disclosure list keeps every remaining private
letter when one more fine letter is revealed. The same list and
floor work throughout calibration. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Cover

open Carrier.Balance History
open Carrier.Tier (Route)
open UniqueCFT.Report (Law)
open scoped Classical

variable {A F U : Type}
    [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype F] [Nonempty F] [MeasurableSpace F] [MeasurableSingletonClass F]
    [Fintype U] [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {K : F → Law U} {b : U → A} {r : Route A F} {G : Book F U}

inductive Canonical (A : Type) [Fintype A] [Nonempty A] [MeasurableSpace A]
    [MeasurableSingletonClass A] :
    ∀ {F U : Type} [Fintype F] [Nonempty F] [MeasurableSpace F] [MeasurableSingletonClass F]
      [Fintype U] [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U],
      Route A F → (F → Law U) → List (Stage (F × U)) → Prop
  | last {F : Type} [Fintype F] [Nonempty F] [MeasurableSpace F] [MeasurableSingletonClass F]
      (K : F → Law A) : Canonical A (.last K) K [History.first F A]
  | next {F C U : Type} [Fintype F] [Nonempty F] [MeasurableSpace F] [MeasurableSingletonClass F]
      [Fintype C] [Nonempty C] [MeasurableSpace C] [MeasurableSingletonClass C]
      [Fintype U] [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
      (K : F → Law C) {r : Route A C} {J : C → Law U} {s : List (Stage (C × U))}
      (h : Canonical A r J s) : Canonical A (.next K r) (extendBy K J) (prior F s)

private theorem stages (t : Carrier.Balance.Track A r K b G) :
    ∃ s : List (Stage (F × U)), Disclosure (b ∘ Prod.snd) s ∧ Matches s K G ∧ Canonical A r K s := by
  induction t with
  | @last F _ _ _ _ K =>
    refine ⟨[History.first F A],History.last F A,?_,.last K⟩
    intro V μ p v x
    rw [History.score,History.fee,History.fee,add_zero,exchange_stage]
  | @next F C U _ _ _ _ _ _ _ _ _ _ _ _ K r J b G _ ih =>
    obtain ⟨s,hd,hs,hc⟩ := ih
    refine ⟨prior F s,hd.prior F,?_,.next K hc⟩
    intro V μ p v x
    rw [score_prior,prepend_change,hs V μ (p.bind (batch K)) v (Prod.snd ∘ x)]

theorem records (t : Carrier.Balance.Track A r K b G) :
    ∃ s : List (Stage (F × U)), Disclosure (b ∘ Prod.snd) s ∧ Matches s K G ∧
      Canonical A r K s ∧ ∃ δ > (0:ℝ), ∀ H : F → Law A,
        (∀ w a, (r.kernel w).mass a / 2 ≤ (H w).mass a) →
        ∀ w u, δ ≤ (retarget t H w).mass u := by
  obtain ⟨s,hd,hm,hc⟩ := stages t
  obtain ⟨_,_,_,hf⟩ := History.uniform_records t
  exact ⟨s,hd,hm,hc,hf⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Cover
end
