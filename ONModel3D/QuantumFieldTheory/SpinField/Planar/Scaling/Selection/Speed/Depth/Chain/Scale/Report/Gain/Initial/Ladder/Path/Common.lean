module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Path.Menu
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Survey.Quiet

/-! Replace the main letter by a projection grid once on the
enclosing cube. The same error allowance works for a switch between
two auxiliary reports, the initial word and the last report. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Path

open MeasureTheory
open Recovery.Letter (Sensor)
open UniqueCFT.Report (Law)
open Carrier.Tier (Masks coarse mix)
open Lookup.Single (Near)
open Survey (Quiet)

variable {W A B C X : Type} [Fintype W] [Fintype A] [Fintype B] [Fintype C] [Fintype X]
    {l : ℕ} {P : Sensor W 0 l} {K : W → Law B} {Y : Sensor C 0 l} {δ ε : ℝ}

def Shows (δ : ℝ) (P : Sensor W 0 l) (K : W → Law B) (Y : Sensor C 0 l) : Prop :=
  ∃ U : Sensor B 0 l, Same Y U ∧ Near δ (coarse P K) U ∧
    ∀ {Z : Type} [Fintype Z] (H : W → Law Z),
      Near δ (Carrier.Tier.pair P K H) (U.pair (coarse P H))

theorem shows {U : Sensor B 0 l} (hδ : 0 ≤ δ) (h : Quiet (δ/2) P K)
    (hu : Near (δ/2) (coarse P K) U) (hy : Same Y U) : Shows δ P K Y := by
  refine ⟨U,hy,Near.mono hu (half_le_self hδ),?_⟩
  intro Z _ H
  exact Near.mono (h.replace hu H) (add_halves _).le

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    [MeasurableSpace B] [MeasurableSingletonClass B] [Nonempty B]
    [MeasurableSpace C] [MeasurableSingletonClass C] [Nonempty C]
    [MeasurableSpace X] [MeasurableSingletonClass X] [Nonempty X]
    (t : Tolerance ε)

omit [Nonempty C] in
theorem switch (h : Shows t.δ P K Y) (H : W → Law A) (J : W → Law X)
    (hp : ∀ S, Everywhere (Y.pair (mix (coarse P H) (coarse P J) S)) (ε/2)) :
    Masks (Carrier.Tier.pair P K H) (Carrier.Tier.pair P K J) ε := by
  obtain ⟨U,hu,_,hv⟩ := h
  intro S
  refine t.choice (Survey.close (hv H)) (Survey.close (hv J)) S ?_
  exact (common _ _ U S).everywhere ((hu.pair (Same.refl _)).everywhere (hp S))

theorem final_step (h : Shows t.δ P K Y) (H : W → Law A)
    (hp : ∀ S, Everywhere (mix (Y.pair (coarse P H)) Y S) (ε/2)) :
    Masks (Carrier.Tier.pair P K H) (coarse P K) ε := by
  obtain ⟨U,hu,hh,hv⟩ := h
  intro S
  refine t.choice (Survey.close (hv H)) (Survey.close hh) S ?_
  exact ((hu.pair (Same.refl _)).choice hu S).everywhere (hp S)

variable [MeasurableSpace W] [MeasurableSingletonClass W] [Nonempty W]

theorem first_step (h : Shows t.δ P K Y) (H : W → Law A) (a : Law C)
    (hp : ∀ S, Everywhere ((masked Y a Sᶜ).pair (mix P (coarse P H) S)) (ε/2)) :
    Masks P (Carrier.Tier.pair P K H) ε := by
  obtain ⟨U,hu,_,hv⟩ := h
  intro S
  refine t.choice (Survey.close (Near.refl P t.positive.le)) (Survey.close (hv H)) S ?_
  exact ((Same.refl P).choice (hu.pair (Same.refl _)) S).everywhere
    ((enter P _ Y a S).everywhere (hp S))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Path
end
