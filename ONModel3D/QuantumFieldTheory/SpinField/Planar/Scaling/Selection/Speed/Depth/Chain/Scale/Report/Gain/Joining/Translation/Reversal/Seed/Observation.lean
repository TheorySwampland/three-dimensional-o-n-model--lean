module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Seed.Track
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Seed.Response

/-! The initial measurement uses only the selected word graph before price transfer. Its remaining private label is the original one. -/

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

open Route.Trace (State Kernels record tracked measurable_tracked forget measurable_forget)
open Shield.Zoom (Columns)
open Acceleration.Support (unit)
open Translation (Tilt)
open Real (exp)
open UniqueCFT.Report (Law)
variable {A I Z : Type} [Fintype A] [MeasurableSpace A] [Nonempty A]
    [Fintype I] [DecidableEq I] [Fintype Z]
    {u r C K : ℝ} (Z₀ : Tilt A) (b₀ : Columns A F u r θ) (z : Z)
    (P : Kernels I Z F u r Z₀.zone η θ B C K)
    (G : Route.Body I Z F u r Z₀.zone η θ B K)
    (R : Reading (Label.State I Z F u r Z₀.zone))
    {t : ℝ} {U : Finset Site}

open Acceleration.Support (Fiber)

def Observes (U : Finset Site) (law : (↥Z₀.zone → A) → ℝ) :=
  ∀ Y ⊆ U, ∀ p, N.eval _ (b₀.source I z Z₀.zone Y p) (signal Z₀ R θ 0) =
    marginal Z₀ law Y p

def embedWord (I : Type) (z : Z) {X Y : Finset Site} (hy : Y ⊆ X) (w : Fiber F u r Y) :
    Label.State I Z F u r X := (Label.start z,⟨w.val,w.property.enlarge le_rfl hy⟩)

omit [Fintype I] [DecidableEq I] [Fintype Z] in
theorem measurable_embedWord {X Y : Finset Site} (hy : Y ⊆ X) :
    Measurable (embedWord (F := F) (u := u) (r := r) I z hy) :=
  measurable_const.prodMk measurable_subtypeVal.subtype_mk

variable (law : (↥Z₀.zone → A) → ℝ)

theorem observes (f : Table.Map (Label.State I Z F u r Z₀.zone)) (hu : U ⊆ Z₀.zone)
    (he : ∀ Y (hy : Y ⊆ U) (p : ↥Y → A), N.eval _ (b₀.placed Y p)
      (N.pre (embedWord I z (hy.trans hu)) (measurable_embedWord z (hy.trans hu))
        (G.record.seed f θ)) = marginal Z₀ law Y p) :
    Observes Z₀ b₀ z (G.signal f) U law := by
  intro Y hy p
  rw [b₀.evaluate I z (hy.trans hu)]
  refine Eq.trans ?_ (he Y hy p)
  exact congrArg _ (Table.ext fun w => by
    rw [N.pre_apply,signal,N.pre_apply,N.pre_apply,Route.Body.signal,evolution,jet]
    rfl)

theorem measured_read (hu : U ⊆ Z₀.zone)
    (hr : ∀ i u, (Z₀.u i u t).im = 0) (hp : Observes Z₀ b₀ z R U law)
    (ha : η.val < a.val) (hb : a.val < θ.val)
    (h : ((record P).tighten ha hb).Account
      (atoms Z₀ 1 U (spread Z₀ (b₀.source I z Z₀.zone)) t) tracked measurable_tracked
      (signal Z₀ R) t) :
    (∑ w, (law w:ℂ) * Translation.Attach.sheet Z₀ t U w) = Translation.Reversal.evaluate (t:ℂ)
      (trialRead Z₀ b₀ z P R ha hb U t) Z₀.zone :=
  response Z₀ _ law _ _ _ _ hu hr hp h

end Activation.Record

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
