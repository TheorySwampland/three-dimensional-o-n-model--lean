module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Seed.Account
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Seed.Source

/-! Recover an arbitrary signed external measurement with a restricted set of microscopic prices. Activation after insertion still runs on the whole domain. -/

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

variable (U : Finset Site) (ξ : Finset Site → (↥Z.zone → A) → N W)
    (D₀ : Record F W η θ B Z.zone) (sites : W → Finset Site)
    (hs : Measurable sites) (T : Reading W) (law : (↥Z.zone → A) → ℝ)

theorem external_expansion (hr : ∀ i u, (Z.u i u t).im = 0)
    (he : ∀ Y ⊆ U, ∀ w, N.eval W (ξ Y w) (T θ 0) = law w)
    (h : D₀.Account (atoms Z f U ξ t) sites hs T t) :
    D₀.Restored (atoms Z f U ξ t) sites hs T t (valueAt Z f U law t) :=
  D₀.restore_all _ sites hs T t h.confined h.natural h.scaled h.velocity h.summed
    (observed_source Z f U law D₀ T ξ hr he)

theorem external (hr : ∀ i u, (Z.u i u t).im = 0)
    (he : ∀ Y ⊆ U, ∀ w, N.eval W (ξ Y w) (T θ 0) = law w)
    (h : D₀.Account (atoms Z 1 U ξ t) sites hs T t) :
    (∑ w, (law w:ℂ) * sheet Z t U w) = Translation.Reversal.evaluate (t:ℂ)
      (D₀.readPanel (atoms Z 1 U ξ t) sites hs T t) Z.zone := by
  have hh := (external_expansion Z 1 U ξ D₀ sites hs T law hr he h).apply
  simpa only [readPanel,valueAt,Pi.one_apply,Complex.ofReal_one,one_mul] using hh

theorem external_entries (hr : ∀ i u, (Z.u i u t).im = 0)
    (he : ∀ Y ⊆ U, ∀ w, N.eval W (ξ Y w) (T θ 0) = entries Z.base Z.zone w)
    (h : D₀.Account (atoms Z f U ξ t) sites hs T t) :
    D₀.Restored (atoms Z f U ξ t) sites hs T t
      (average Z ((fun w => (f w:ℂ)) * sheet Z t U)) :=
  external_expansion Z f U ξ D₀ sites hs T _ hr he h

end Activation.Record

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
