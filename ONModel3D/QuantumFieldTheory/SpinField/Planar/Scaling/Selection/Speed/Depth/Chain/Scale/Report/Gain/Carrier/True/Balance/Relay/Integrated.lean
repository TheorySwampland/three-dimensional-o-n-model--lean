module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Relay.Split
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Prefix.End
import Mathlib.Tactic.Ring

/-! Combine cancellation of the charged drift and telescoping of prefix increments on a common grouped record. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance

open Finset UniqueCFT.Report Reference StatisticalMechanics NonGaussian
open Recovery.Letter (Word)
open Tier (Route)
open Meet.Taylor (table logChange)
open Real (log exp)
open Critical.Cut (box_subset)
open scoped Classical

variable {U A : Type} [Fintype U] [Fintype A]
    [MeasurableSpace U] [MeasurableSingletonClass U] [Nonempty U]
    [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {P : Precision} {m s n N k l j t w a : ℕ} {p q : Marginals (Word A m)} {J : Word A m → Law U}
    {b : U → A} {G : Book (Word A m) U} {μ : Schedule} {r : Route A (Word A m)}
    {B d D : ℝ} {v : Site} {f g : Word (Word A m) s → ℝ}
open Meet.Reading (Hilbert)
open Selection.Speed.Depth.Radial.Magnetic.Actual.Update
variable {q' : Letters A} {hq' : ∀ S x, 0 < entries q' S x}
    {u v' : Law (Word (Word A m) N)} {E : Word (Word A m × U) N → ℝ}
    {H : Word (Word A m × U) s → ℝ}

open Recovery.Letter (Sensor)
variable {L : ℕ} {R : Sensor (Word A m) 0 L} {δ : ℝ}

omit [Fintype U] [MeasurableSpace U] [MeasurableSingletonClass U] [Nonempty U]
  [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A] in
theorem sweep_book (μ : Schedule) (G : Book (Word A m) U) (u v : Law (Word (Word A m) N)) :
    μ.sweep (box N) 0 (fun S x => G (box N) u x (box N) S - G (box N) v x (box N) S) =
      fun x => changeAt G μ u 0 x - changeAt G μ v 0 x := by
  funext x
  rw [Schedule.sweep_apply,change_diff]
  refine congrArg (μ.mean (box N) 0) (funext fun S => ?_)
  unfold maskDiff
  ring

theorem Relay.integrated (h : Relay P μ r J b G p q j s N)
    (hh : Homogeneous q') (hl : s ≤ l) (hn : 8*l+l ≤ N) (hN : N ≤ 128*l)
    (hf : Bulk P (q N) j (8*l) (3*l) 7 11 (logMass (p N)) f)
    (hv : FrameAt P (fun n => tape (q n) J) (b ∘ Prod.snd) hq' k (t+1) s n (8*l) (3*l) N)
    (hu : JetBudget P (t+1)) (hj : Fibre.order (t+1) k ≤ j)
    (he : Tilt P (8*l) (3*l) E (fun z => g (Prod.fst ∘ z)))
    (hd : Moment (tape (q N) J) j (P.err 40) (logChange (tape (p N) J) (tape (q N) J)-E))
    (hc : JetClose P t j (tape (p N) J) (tape (q N) J))
    (hL : ∀ x, |logChange (p N) (q N) x| ≤ P.H)
    (hr : r.Valid R δ)
    (hb : StageBand P (Tier.duo R J) δ (tape (q N) J) k (t+1) s)
    (hx : (Fintype.card (Word A m × U):ℝ) ≤ P.H) :
    Turn P hh hq' k N (24*(t+2)+50+r.length)
      ((Hilbert.tests q').expand (box N)
        (updateWord μ r (p N) (placed f N 0) - updateWord μ r (q N) (placed f N 0)) -
      predictor (tape (q N) J) (b ∘ Prod.snd) hq'
        (markedJet (tape (q N) J) (terminal (b ∘ Prod.snd)) t E
          (placed (fun z => g (Prod.fst ∘ z)) N 0))) := by
  have h₁ := h.update hh hl hn hN hf hv hu hj he hd hc hL
  have h₂ := (h.track.folio hr (p N) (q N)).endpoints he hv hh hu hj hb hx hc
    (fun x => by
      rw [tape_log]
      exact (hL _).trans (by simpa only [pow_one] using P.pow_mono (by decide : 1 ≤ 12)))
    hd (fun x y e => by
      rw [placed_tape,placed_tape]
      exact congrArg (placed g N 0) e) μ
  rw [sweep_book] at h₂
  exact (h₁.chain h₂ hv.layout.order).relax (by omega)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
