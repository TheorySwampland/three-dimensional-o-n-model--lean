module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Seed.Free

/-! Retain the common vacuum prefactor of the full and free products in a single formula. -/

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
open Translation.Vacuum (average)
open Translation.Attach (marked sheet)
open Reference (entries)
variable {A : Type} [MeasurableSpace A] [Fintype A] [Nonempty A]
    (Z : Tilt A) (P : ∀ Y : Finset Site, (↥Y → A) → N W)
    (D₀ : Record F W η θ B Z.zone) (sites : W → Finset Site)
    (hs : Measurable sites) (T : Reading W) {t : ℝ}

theorem common_vacuum (U : Finset Site) (w : W)
    (h : ∀ V ⊆ U, ∀ i, D₀.activation (atoms Z 1 V (spread Z P) t) sites hs ∅ i =
      if i = 0 then vacuum η w else 0) :
    raw Z P D₀ sites hs T ∅ t ∅ = raw Z P D₀ sites hs T U t ∅ :=
  (raw_empty Z P D₀ sites hs T ∅ w (h ∅ (empty_subset _))).trans
    (raw_empty Z P D₀ sites hs T U w (h U Subset.rfl)).symm

theorem common_free (U : Finset Site) (w : W)
    (hv : ∑ p, P ∅ p = vacuum θ w)
    (h₀ : N.eval W (vacuum θ w) (T θ 0) = 1)
    (h : D₀.Account (atoms Z 1 ∅ (spread Z P) t) sites hs T t)
    (he : ∀ V ⊆ U, ∀ i, D₀.activation (atoms Z 1 V (spread Z P) t) sites hs ∅ i =
      if i = 0 then vacuum η w else 0) :
    Translation.Reversal.evaluate (t:ℂ) (raw Z P D₀ sites hs T ∅ t) Z.zone = 1 ∧
    raw Z P D₀ sites hs T ∅ t ∅ = raw Z P D₀ sites hs T U t ∅ :=
  ⟨raw_free Z P D₀ sites hs T hv h₀ h,common_vacuum Z P D₀ sites hs T U w he⟩

end Activation.Record

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
