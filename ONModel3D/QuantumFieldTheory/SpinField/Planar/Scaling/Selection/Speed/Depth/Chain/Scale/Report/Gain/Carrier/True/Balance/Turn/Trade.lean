module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Turn.Adjacent

/-! Exchange a polarized insertion with the test after summing their translates over the common bulk. -/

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

omit [Fintype X] in
theorem Layout.outside (h : Layout P k d s l a w N) (hv : v ∉ box l)
    (f : Word X s → ℝ) : Outside (7*Ring.radius (4*s) d) (placed f N v) := by
  have h₁ := h.close
  have h₂ := Ring.radius_le (4*s) d
  exact placed_outside f fun hi => hv (box_subset (by omega) hi)

omit [Fintype X] in
theorem central_read (f : Word X s → ℝ) :
    ReadsOn (fun i : ↥(box N) => i.val ∈ box (4*s)) (placed f N 0) :=
  placed_reads (Critical.mem_box_norm.mpr (by simp) : (0:Site) ∈ box s) (by omega) f

theorem Tilt.trade (he : Tilt P a w E f)
    (h : FrameAt P p y hq k (d+1) s l a w N) (hh : Homogeneous q)
    (hg : ∀ x, |g x| ≤ P.H^8) :
    Turn P hh hq k N (24*(d+2)+10) (
      predictor (p N) y hq (singleSlot (p N) (terminal y) d E (bulk a f) (placed g N 0)) -
      predictor (p N) y hq (singleSlot (p N) (terminal y) d E (placed f N 0) (bulk a g))) := by
  let R := fun v => singleSlot (p N) (terminal y) d E (placed f N v) (placed g N 0)
  let C := fun v => singleSlot (p N) (terminal y) d E (placed f N 0) (placed g N v)
  have hf (u : Site) := placed_bound (P.pow_pos 11).le (g := f)
    (fun x => (he.cell x).trans (P.pow_mono (by decide))) N u
  have hb (u : Site) := placed_bound (P.pow_pos 12).le (g := g)
    (fun x => (hg x).trans (P.pow_mono (by decide))) N u
  have hk := h.layout.order
  have h₁ := h.layout.levels.2.2.1
  have h₂ := h.layout.cover
  rw [show (bulk a f : Word X N → ℝ) = fun x => ∑ v ∈ box a, placed f N v x from rfl,
      show (bulk a g : Word X N → ℝ) = fun x => ∑ v ∈ box a, placed g N v x from rfl,
      singleSlot_left_sum,singleSlot_right_sum]
  refine (h.send N).exchange (R := R) (C := C) (l := l) hh hk (by omega)
    (by omega) (by omega) h.layout.room h.layout.room ?_ ?_ ?_ (fun v hv => he.adjacent h hh hg hv)
  · exact fun v _ x => (he.marked_bound h.layout (p N) (terminal y)
      (hf v) (hb 0) x).trans (P.pow_mono (by omega))
  · intro v _ hv
    exact ((he.disjoint h (hf v) (hb 0)
      (.inl ⟨h.layout.outside hv _,central_read g⟩)).post hk (terminal y)).relax (by omega)
  intro v _ hv
  exact ((he.disjoint h (hf 0) (hb v)
    (.inr ⟨central_read f,h.layout.outside hv _⟩)).post hk (terminal y)).relax (by omega)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
