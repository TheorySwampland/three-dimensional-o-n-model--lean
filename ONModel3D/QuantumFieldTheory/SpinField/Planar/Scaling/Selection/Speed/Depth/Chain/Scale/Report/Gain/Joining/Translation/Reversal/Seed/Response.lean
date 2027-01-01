module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Seed.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Seed.External

/-! Only initially selected cells are charged for an outer measurement. The same formula handles the undeleted and partially deleted products. -/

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

variable [Nonempty A] {Y : Finset Site}
    (P : ∀ Y : Finset Site, (↥Y → A) → N W) (law : (↥Z.zone → A) → ℝ)

variable {U : Finset Site} (D₀ : Record F W η θ B Z.zone)
    (sites : W → Finset Site) (hs : Measurable sites) (T : Reading W)

theorem marginal_expansion (hu : U ⊆ Z.zone)
    (hr : ∀ i u, (Z.u i u t).im = 0)
    (hp : ∀ Y ⊆ U, ∀ p, N.eval W (P Y p) (T θ 0) = marginal Z law Y p)
    (h : D₀.Account (atoms Z 1 U (spread Z P) t) sites hs T t) :
    D₀.Restored (atoms Z 1 U (spread Z P) t) sites hs T t (valueAt Z 1 U law t) :=
  D₀.restore_all _ sites hs T t h.confined h.natural h.scaled h.velocity h.summed
    (marginal_source Z P law D₀ T hu hr hp)

theorem response (hu : U ⊆ Z.zone)
    (hr : ∀ i u, (Z.u i u t).im = 0)
    (hp : ∀ Y ⊆ U, ∀ p, N.eval W (P Y p) (T θ 0) = marginal Z law Y p)
    (h : D₀.Account (atoms Z 1 U (spread Z P) t) sites hs T t) :
    (∑ w, (law w:ℂ) * sheet Z t U w) = Translation.Reversal.evaluate (t:ℂ)
      (D₀.readPanel (atoms Z 1 U (spread Z P) t) sites hs T t) Z.zone := by
  have hh := (marginal_expansion Z P law D₀ sites hs T hu hr hp h).apply
  simpa only [readPanel,valueAt,Pi.one_apply,Complex.ofReal_one,one_mul] using hh

end Activation.Record

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
