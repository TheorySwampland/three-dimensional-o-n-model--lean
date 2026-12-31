module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Turn.Known

/-! The posterior contribution of a charged left input vanishes modulo finite translation differences in every positive order. -/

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

theorem Tilt.cancel (he : Tilt P a w E f)
    (h : FrameAt P p y hq k (d+1) s l a w N) (hh : Homogeneous q)
    (hj : Fibre.order (d+1) k ≤ j) (hb : Bulk P (p N) j a w 8 12 G g)
    (hG : Sees (terminal y) G) :
    Turn P hh hq k N (24*(d+2)+46)
      (predictor (p N) y hq (Fibre.response (p N) (terminal y) (d+1) E (placed g N 0))) := by
  have hk := h.layout.order
  have ht := he.trade h hh hb.cell
  have hc := Turn.small (hq := hq) (N := N) (hh := hh) ((h.send N).prediction hk (he.column h hj hb hG))
  have ha := ht.add hc hk
  rw [sub_add_cancel] at ha
  obtain ⟨Z,hZ,hz,hE⟩ := he.split
  have hw := placed_bound (g := g) (P.pow_pos 12).le
    (fun x => (hb.cell x).trans (P.pow_mono (by decide))) N 0
  have hm := he.disjoint h (Z := Z) (fun x => (hz x).trans (P.pow_mono (by decide))) hw
    (.inl ⟨hZ.lower h.layout.levels.2.2.2.2.1,central_read g⟩)
  have hl := (h.send N).turn_direct (hh := hh) hk (F := singleSlot (p N) (terminal y) d E E
      (placed g N 0)) (G := singleSlot (p N) (terminal y) d E (bulk a f) (placed g N 0))
      (P := P) (i := 24*(d+2)+4) (by
        rw [hE,singleSlot_add]
        rw [hE] at hm
        simpa only [Pi.add_apply,add_sub_cancel_left] using hm)
  have hs := hl.add ha hk
  rw [sub_add_cancel,singleSlot_diagonal] at hs
  exact hs.relax (by omega)

theorem Tilt.cancel_actual (he : Tilt P a w E f)
    (h : FrameAt P p y hq k (d+1) s l a w N) (hh : Homogeneous q)
    (hj : Fibre.order (d+1) k ≤ j) (hb : Bulk P (p N) j a w 8 12 G g)
    (hG : Sees (terminal y) G)
    (hF : ∀ x, |F x| ≤ P.H^12) (hd : Moment (p N) j (P.err 40) (F-E))
    (hw : Moment (p N) j (P.err 40) (W-placed g N 0)) :
    Turn P hh hq k N (24*(d+2)+47)
      (predictor (p N) y hq (Fibre.response (p N) (terminal y) (d+1) F W)) := by
  have hk := h.layout.order
  have hc := Moment.response_diff (terminal y) hk h.layout.price hj hF
    (fun x => (he.bound h.layout.room x).trans (P.pow_mono (by decide)))
    (placed_bound (P.pow_pos 12).le (g := g)
      (fun x => (hb.cell x).trans (P.pow_mono (by decide))) N 0) hd hw
  have ht := ((h.send N).turn_direct (hh := hh) hk hc).add (he.cancel h hh hj hb hG) hk
  rw [sub_add_cancel] at ht
  exact ht.relax (by omega)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
