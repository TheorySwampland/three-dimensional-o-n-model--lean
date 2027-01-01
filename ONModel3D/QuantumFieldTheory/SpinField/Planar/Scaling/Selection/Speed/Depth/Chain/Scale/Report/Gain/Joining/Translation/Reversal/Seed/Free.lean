module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Seed.Vacuum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Trace.Source

/-! Removing the entire microscopic price still uses the original full chart and its vacuum signal. -/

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

open Route.Trace (atoms_zero atoms_empty)

theorem free_expansion {w : W}
    (hv : ∑ p, P ∅ p = vacuum θ w)
    (h₀ : N.eval W (vacuum θ w) (T θ 0) = 1)
    (h : D₀.Account (atoms Z 1 ∅ (spread Z P) t) sites hs T t) :
    D₀.Restored (atoms Z 1 ∅ (spread Z P) t) sites hs T t 1 := by
  refine D₀.restore_all _ sites hs T t h.confined h.natural h.scaled h.velocity h.summed ?_
  refine (hasSum_ite_eq (0:ℕ) (1:ℂ)).congr_fun fun n => ?_
  change (N.eval W (D₀.physical (atoms Z 1 ∅ (spread Z P) t) t n n 0 0)
    (T (Acceleration.Start.width D₀.room (max n Z.zone.card) 0) 0):ℂ) = _
  simp only [width_zero,physical,history,↓reduceIte]
  cases n with
  | zero =>
    rw [atoms_zero,spread_sum]
    simp only [pow_zero,Pi.one_apply,one_smul,hv,h₀,Complex.ofReal_one,↓reduceIte]
  | succ n =>
    rw [atoms_empty,smul_zero,map_zero,_root_.zero_apply,Complex.ofReal_zero]
    simp

theorem raw_free {w : W}
    (hv : ∑ p, P ∅ p = vacuum θ w)
    (h₀ : N.eval W (vacuum θ w) (T θ 0) = 1)
    (h : D₀.Account (atoms Z 1 ∅ (spread Z P) t) sites hs T t) :
    Translation.Reversal.evaluate (t:ℂ) (raw Z P D₀ sites hs T ∅ t) Z.zone = 1 :=
  (free_expansion Z P D₀ sites hs T hv h₀ h).apply.symm

end Activation.Record

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
