module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Centered.Reading
import Mathlib.Tactic.Ring

/-! Cancel two observed log likelihoods along their common labels.
The denominator can contain additional labels. This allows a whole
intermediate panel to be discarded in a single likelihood bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Centered

open MeasureTheory Finset White
open scoped ENNReal

variable {ν : Channel.State} {X : ℝ} {A B I Z : Finset Label}
    {f g i z : Sample → ℝ}

theorem Reading.glue (ha : Reading ν X A f) (hb : Reading ν X B g)
    (hi : Reading ν X I i) (he : A ∩ B = I) :
    (∫⁻ p, odds (f p - i p) * odds (g p) ∂base) = 1 := by
  have hia : I ⊆ A := he ▸ inter_subset_left
  have hib : I ⊆ B := he ▸ inter_subset_right
  let r := fun p => odds (f p - i p)
  have hm : Measurable r := measurable_odds.comp (ha.meas.sub hi.meas)
  have hu : Reads A r := by
    intro x y h
    exact congrArg odds (congrArg₂ (· - ·) (ha.uses x y h) (hi.uses.mono hia x y h))
  obtain ⟨v,hv,ht,hp⟩ := private_average B hm hu
  rw [he] at ht
  refine (hp (fun p => odds (g p)) (measurable_odds.comp hb.meas) hb.odds_on).trans ?_
  rw [← hb.change v hv (ht.mono hib), hi.change v hv ht]
  refine (hp (fun p => odds (i p)) (measurable_odds.comp hi.meas) (hi.odds_on.mono hib)).symm.trans ?_
  simp only [r, ← odds_add, sub_add_cancel]
  exact ha.mass

def loss (f g i z : Sample → ℝ) (p : Sample) := f p + g p - i p - z p

theorem Reading.cancel (ha : Reading ν X A f) (hb : Reading ν X B g)
    (hi : Reading ν X I i) (hz : Reading ν X Z z)
    (he : A ∩ B = I) (hu : A ∪ B ⊆ Z) :
    (∫⁻ p, odds (loss f g i z p) ∂White.law ν X) = 1 := by
  have hm : Measurable (loss f g i z) := ((ha.meas.add hb.meas).sub hi.meas).sub hz.meas
  have hp : A ⊆ Z := subset_union_left.trans hu
  have hq : B ⊆ Z := subset_union_right.trans hu
  have hr : I ⊆ Z := by rw [← he]; exact inter_subset_left.trans hp
  have ht : Reads Z (fun p => odds (loss f g i z p)) := by
    intro x y e
    dsimp only [loss]
    rw [ha.uses.mono hp x y e, hb.uses.mono hq x y e, hi.uses.mono hr x y e, hz.uses x y e]
  refine (hz.change (fun p => odds (loss f g i z p)) (measurable_odds.comp hm) ht).trans ?_
  apply Eq.trans _ (ha.glue hb hi he)
  refine lintegral_congr fun p => ?_
  rw [← odds_add, ← odds_add]
  unfold loss
  congr 1
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Centered
end
