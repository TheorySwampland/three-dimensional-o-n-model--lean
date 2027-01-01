module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Seed.Partition

/-! Combine the two record expansions on the full domain. The marked chart may carry additional labels and a different terminal price. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical Topology

namespace Activation.Record

open Network Network.Flow MeasureTheory
open Scaling.Selection.Letter.Period.Magnetic (N)
open Scaling.Selection.Letter.Period.Magnetic.Initial (Tested)
open Acceleration.Start (Channel damp damp_bound width_lower width_upper width_zero price_damp)
open Slot (price price_pos)

variable {κ W : Type} [MeasurableSpace W] {F : Frame κ}
    {η θ a b c : Wide} {B : ℝ} {X : Finset Site} {n k m j l : ℕ}
    (D : Record F W η θ B X)

open Translation (Tilt Test)
open Translation.Vacuum (average initial)
open Translation.Attach (marked sheet)
open Reference (entries)
open Metric
variable {A : Type} [MeasurableSpace A] [Fintype A] (Z : Tilt A)
    (f : (↥Z.zone → A) → ℝ) {K δ t : ℝ}

variable [Nonempty A] [MeasurableSingletonClass A]
    (D₀ : Record F W η θ B Z.zone) (sites : W → Finset Site)
    (hs : Measurable sites) (T : Reading W) (x : ℕ → N W)

variable {V : Type} [MeasurableSpace V] {G : Frame κ} {a₀ b₀ : Wide} {C : ℝ}
    (D₁ : Record G V a₀ b₀ C Z.zone) (active : V → Finset Site) (ha : Measurable active)
    (S : Reading V) (y : ℕ → N V) (F₀ : Translation.Test A)

theorem to_input
    (h : ∀ i j : ℕ, N.eval W (D₀.activation x sites hs ∅ i) (T η j) =
      if i = 0 ∧ j = 0 then 1 else 0)
    (hu : D₀.Restored x sites hs T t (average Z (1 * sheet Z t Z.zone)))
    (hm : D₁.Restored y active ha S t (average Z (marked Z F₀ * sheet Z t Z.zone))) :
    Translation.Reversal.Input Z F₀ t (D₀.readPanel x sites hs T t)
      (D₁.readPanel y active ha S t) :=
  input (W := fun _ => W) (V := fun _ => V) Z F₀ h hu hm

theorem reverse_atoms (ξ : Finset Site → (↥Z.zone → A) → N W)
    (ζ : Finset Site → (↥Z.zone → A) → N V)
    (hr : ∀ i u, (Z.u i u t).im = 0)
    (he : ∀ Y ⊆ Z.zone, ∀ w, N.eval W (ξ Y w) (T θ 0) = entries Z.base Z.zone w)
    (he' : ∀ Y ⊆ Z.zone, ∀ w, N.eval V (ζ Y w) (S b₀ 0) = entries Z.base Z.zone w)
    (hu : D₀.Account (atoms Z 1 Z.zone ξ t) sites hs T t)
    (hm : D₁.Account (atoms Z (F₀ ∘ Translation.complete Z.zone) Z.zone ζ t) active ha S t)
    (h : ∀ i j : ℕ, N.eval W (D₀.activation (atoms Z 1 Z.zone ξ t) sites hs ∅ i) (T η j) =
      if i = 0 ∧ j = 0 then 1 else 0) :
    Translation.Reversal.Input Z F₀ t (D₀.readPanel (atoms Z 1 Z.zone ξ t) sites hs T t)
      (D₁.readPanel (atoms Z (F₀ ∘ Translation.complete Z.zone) Z.zone ζ t) active ha S t) := by
  refine to_input Z D₀ sites hs T _ D₁ active ha S _ F₀ h ?_ ?_
  · have he₀ : (fun _ : ↥Z.zone → A => ((1:ℝ):ℂ)) = 1 := by simp; rfl
    exact he₀ ▸ external_entries Z 1 Z.zone ξ D₀ sites hs T hr he hu
  exact external_entries Z (F₀ ∘ Translation.complete Z.zone) Z.zone ζ D₁ active ha S hr he' hm

end Activation.Record

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
