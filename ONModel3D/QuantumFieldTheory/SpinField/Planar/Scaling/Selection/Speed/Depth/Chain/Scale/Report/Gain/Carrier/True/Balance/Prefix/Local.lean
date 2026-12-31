module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Prefix.Sweep
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Panel.Tilt

/-! Transport the scheduled response across a restricted prefix, retaining the same reference for both orders of centering. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance

open Finset UniqueCFT.Report
open Recovery.Letter (Word)
open Recovery.Layer.Band (domain)
open Critical.Cut (box_subset)
open Selection.Speed.Depth.Radial.Magnetic.Actual.Update
open Meet.Reading.Orbit.Insertion (Degree)
open scoped Classical

variable {X A B : Type} {s r a m n k N l d t i j : ℕ} {z : Site}
    {f g : Word X s → ℝ} {P : Precision} {R : Finset (Fin (d+1))}
open Meet.Taylor (table)
open MeasureTheory Reference
variable [Fintype X] [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p : Marginals X} {q : Letters A} {hq : ∀ S x, 0 < entries q S x}
    {y : X → A} {b c : Site → X → B} {u : Site}
    {E F G Z : Word X N → ℝ} {w : ℕ}
open Meet.Reading (Hilbert)
open Meet.Restart.Layer (translate)
variable {U V : Word X a → ℝ} {hh : Homogeneous q}
    {v : Site} {W : Word X N → ℝ}

open StatisticalMechanics (mem_move)
variable {M C : Type} {α : X → M} {γ : X → C} {μ : Schedule}

def ActiveBand (P : Precision) (p : Law (Word X N)) (α : X → M) (γ : X → C)
    (k d s : ℕ) : Prop :=
  ∀ S : Finset Site, BarrierBand P p (branch α γ S) (2^d*k) s

def scheduled (p : Law (Word X N)) (α : X → M) (γ : X → C)
    (μ : Schedule) (v : Site) (d : ℕ) (E W : Word X N → ℝ) :=
  μ.sweep (box N) v (fun S => Fibre.response p (chart (branch α γ S)) d E W)

def scheduledReply (p : Law (Word X a)) (α : X → M) (γ : X → C)
    (μ : Schedule) (l d : ℕ) (f : Word X s → ℝ) (V : Word X a → ℝ) :=
  μ.sweep (box a) 0 (fun S => reconstructed p (branch α γ S) f (4*l) d 0 V)

set_option maxHeartbeats 600000 in
omit [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem Schedule.sweep_align (μ : Schedule) (hw : StatisticalMechanics.move z (box a) ⊆ box N)
    (hk : 0 < k) {p : Law (Word X N)} {q : Law (Word X a)}
    {F : Finset Site → Word X N → ℝ} {G : Finset Site → Word X a → ℝ}
    (he : ∀ S, Moment p k (P.err i) (fun x =>
      expect p (terminal y) (F S) x - expect q (terminal y) (G (backset z (box a) S)) (crop hw x))) :
    Moment p k (P.err (i+1)) (fun x =>
      expect p (terminal y) (μ.sweep (box N) z F) x -
      expect q (terminal y) (μ.sweep (box a) 0 G) (crop hw x)) := by
  have h₀ : (0:Site) ∈ box a := Critical.mem_box_norm.mpr (by simp)
  have hz : z ∈ StatisticalMechanics.move z (box a) := by
    simpa only [add_zero] using (mem_move z 0).mpr h₀
  rw [μ.sweep_expect (hw hz),μ.sweep_expect h₀]
  let H := fun S => expect q (terminal y) (G S) ∘ (crop hw : Word X N → Word X a)
  have ht := μ.sweep_close (hw hz) hk (p := p) (i := i) (P := P)
    (f := fun S => expect p (terminal y) (F S)) (g := fun S => H (backset z (box a) S)) he
  rw [μ.sweep_back hw hz h₀] at ht
  simpa only [Schedule.sweep_apply,H,Function.comp_apply] using ht

theorem Tilt.scheduled_align (he : Tilt P a w E f) (h : FrameAt P p y hq k d s l a w N)
    (hb : ActiveBand P (p N) α γ k d s) (μ : Schedule) (hz : z ∈ box l)
    (hv : ∀ x, |V x| ≤ P.H^12) (hV : ReadsOn (fun i : ↥(box a) => i.val ∈ box (4*l)) V) :
    Moment (p N) k (P.err (24*(d+1)+5)) (fun x =>
      expect (p N) (terminal y) (scheduled (p N) α γ μ z d E (V ∘ crop (h.layout.near_move hz))) x -
      expect (p a) (terminal y) (scheduledReply (p a) α γ μ l d f V)
        (crop (h.layout.near_move hz) x)) := by
  unfold scheduled scheduledReply
  refine μ.sweep_align (i := 24*(d+1)+4) _ h.layout.order fun S => ?_
  have hm := ViewMatch.branch α γ (S := S) (n := a) (z := z) (T := backset z (box a) S)
    (fun _ hv => backset_member hv z S)
  have ht := he.align h (hb S) hz hm (U := 0)
    (fun _ => by rw [Pi.zero_apply,abs_zero]; exact (P.pow_pos _).le) (fun _ _ _ => rfl)
    hv hV (α := 1) (by rw [abs_one]; exact P.one)
  simpa only [one_smul,show (0 : Word X a → ℝ) ∘ crop (h.layout.near_move hz) =
    (0 : Word X N → ℝ) from rfl,add_zero] using ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
