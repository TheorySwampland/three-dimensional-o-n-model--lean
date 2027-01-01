module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Seed.Raw

/-! Record the actual signal on both empty configurations. The unmarked and marked values can differ. -/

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

theorem raw_empty (U : Finset Site) (w : W)
    (h : ∀ i, D₀.activation (atoms Z 1 U (spread Z P) t) sites hs ∅ i =
      if i = 0 then vacuum η w else 0) :
    raw Z P D₀ sites hs T U t ∅ = (series T η (vacuum η w) t : ℂ) :=
  panel_vacuum (W := fun _ => W) (T := fun _ => T)
    (x := D₀.activation (atoms Z 1 U (spread Z P) t) sites hs)
    (by rw [h,ite_eq_left rfl]) (fun k => by rw [h,ite_eq_right (Nat.succ_ne_zero _)]) t

theorem zero_value (T : Reading W) (w : W) :
    series T η (vacuum η w) 0 = N.eval W (vacuum η w) (T η 0) := by
  rw [series,tsum_eq_single 0]
  · simp
  intro i hi
  rw [zero_pow hi,mul_zero]

theorem raw_origin (U : Finset Site) (w : W)
    (h : ∀ i, D₀.activation (atoms Z 1 U (spread Z P) 0) sites hs ∅ i =
      if i = 0 then vacuum η w else 0)
    (hv : N.eval W (vacuum η w) (T η 0) = 1) :
    raw Z P D₀ sites hs T U 0 ∅ = 1 := by
  rw [raw_empty Z P D₀ sites hs T U w h,zero_value,hv,Complex.ofReal_one]

end Activation.Record

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
