module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Turn.Trade
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Turn.Change

/-! A charged observable differs from a known output by an exterior and a small error. Both vanish in a marked response up to the required precision. -/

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

theorem Tilt.nearly_known (he : Tilt P a w E f)
    (h : FrameAt P p y hq k (d+1) s l a w N)
    (hj : Fibre.order (d+1) k ≤ j) (hz : ∀ x, |Z x| ≤ P.H^11)
    (hg : ∀ x, |G x| ≤ P.H^12) (hG : Sees (terminal y) G)
    (hw : Moment (p N) j (P.err 40) (W-G)) :
    Moment (p N) k (P.err (12*(d+2)+43))
      (singleSlot (p N) (terminal y) d E Z W) := by
  have hk := h.layout.order
  have hi (L : Word X N → ℝ) (hl : ∀ x, |L x| ≤ P.H^12) :
      Moment (p N) k (P.err (12*(d+2)+41)) (Fibre.response (p N) (terminal y) (d+1) L W) := by
    have ht := Moment.response_diff (terminal y) hk h.layout.price hj hl hl hg
      (Moment.error_zero _ _ _ _ _) hw
    simpa only [response_known _ hG,Pi.zero_apply,sub_zero] using ht
  rw [singleSlot_eq]
  refine Moment.polar (i := 12*(d+2)+42) hk (h.layout.powers (Nat.le_succ _)) fun u hu => ?_
  have hs := scale_cap (h.layout.weight hu) (he.bound h.layout.room)
  exact ((hi ((u:ℝ) • E + Z) (fun x => P.abs_add (hs x) (hz x))).diff
    (hi ((u:ℝ) • E) (fun x => (hs x).trans (P.pow_mono (by decide)))) hk).relax (by omega)

theorem Tilt.column (he : Tilt P a w E f)
    (h : FrameAt P p y hq k (d+1) s l a w N)
    (hj : Fibre.order (d+1) k ≤ j) (hb : Bulk P (p N) j a w 8 12 G g)
    (hG : Sees (terminal y) G) :
    Moment (p N) k (P.err (24*(d+2)+44))
      (singleSlot (p N) (terminal y) d E (placed f N 0) (bulk a g)) := by
  obtain ⟨Z,hZ,hz,hw⟩ := hb.split
  have hf := placed_bound (g := f) (P.pow_pos 11).le
    (fun x => (he.cell x).trans (P.pow_mono (by decide))) N 0
  have ht : Moment (p N) j (P.err 40) ((bulk a g + Z)-G) := by
    refine ((hw.relax (j := 40) (by decide)).dom fun x => le_of_eq ?_)
    simp only [Pi.sub_apply,Pi.add_apply,sub_sub]
    exact abs_sub_comm ..
  have ha := he.nearly_known h hj hf (fun x => (hb.whole x).trans (P.pow_mono (by decide))) hG ht
  have hc := he.disjoint h hf (fun x => (hz x).trans (P.pow_mono (by decide : 8 ≤ 12)))
    (.inr ⟨central_read f,hZ.lower h.layout.levels.2.2.2.2.1⟩)
  rw [singleSlot_test] at ha
  refine ((ha.diff hc h.layout.order).relax (j := 24*(d+2)+44) (by omega)).dom ?_
  intro x
  rw [Pi.add_apply,add_sub_cancel_right]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
