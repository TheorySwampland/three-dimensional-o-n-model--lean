module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Chord.Clock
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Tip.Order.Panel
import Mathlib.Tactic.Linarith

/-! The two finite buffers and the ordered active strip. The same
panel tests all histories with a prescribed local circular boundary. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Chord

open Set Real
open Loop.Probe.Tip.Chart
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep UniqueCFT.Entropy.Sweep.Anchor
open Loop.Probe

variable {p N t : ℝ} {j : End} {z : ℂ} {A : Set ℂ}

def panel (hp : Small p) (hb : p ≤ 1/100000) (hN : 0 < N) (j : End) : Tip.Panel where
  active := band p N j
  lower := Strip.lower (span p N) (roof p N (left p j))
  upper := Strip.upper (span p N) (roof p N (right p j))
  time := clock p N j
  clock := measurable_clock hp hb hN j
  ha := Strip.window_active (span_pos hp hN) (roof_measurable ..) (roof_measurable ..)
  hb := Strip.window_lower (span_pos hp hN) (roof_measurable ..)
  hd := Strip.window_upper (span_pos hp hN) (roof_measurable ..)
  ab := disjoint_left.mpr fun _ hx hy => hy.2.not_ge hx.2.1
  ad := disjoint_left.mpr fun _ hx hy => hy.2.not_ge hx.2.2
  bd := by
    refine disjoint_left.mpr fun w hx hy => ?_
    have h := (ordered p j).le
    exact hy.2.not_ge (hx.2.le.trans (roof_mono hp hb hN (j := j)
      (left_mem_Icc.mpr h) (right_mem_Icc.mpr h) h (Ioo_subset_Icc_self hx.1.1)))

theorem in_band (hp : Small p) (hb : p ≤ 1/100000) (hN : 0 < N)
    (ht : t ∈ range p j) (hx : z.re ∈ Ioo 0 (span p N))
    (hz : roof p N t z.re = z.im) : z ∈ band p N j := by
  have hm := Ioo_subset_Icc_self hx
  have h := (ordered p j).le
  have hh := (roof_smooth hp hb hN ht).height z.re hm
  rw [hz] at hh
  exact ⟨⟨hx,hh.trans_lt (by linarith only [span_pos hp hN])⟩,
    (roof_mono hp hb hN (left_mem_Icc.mpr h) ht ht.1 hm).trans_eq hz,
    hz.symm.trans_le (roof_mono hp hb hN ht (right_mem_Icc.mpr h) ht.2 hm)⟩

/-- No boundary convention is needed on the instantaneous graph. -/
structure Matches (p N t : ℝ) (A : Set ℂ) : Prop where
  measurable : MeasurableSet A
  below : ∀ z ∈ Strip.window (span p N), z.im < roof p N t z.re → z ∈ A
  above : ∀ z ∈ Strip.window (span p N), z ∈ A → z.im ≤ roof p N t z.re

theorem Matches.fits (h : Matches p N t A) (hp : Small p) (hb : p ≤ 1/100000)
    (hN : 0 < N) (ht : t ∈ range p j) (hz : z ∈ band p N j)
    (he : roof p N t z.re = z.im) : (panel hp hb hN j).FitsAt A z := by
  have ho := (ordered p j).le
  have hc := reading_time hp hb hN hz ht he
  change Fits (band p N j) (Strip.lower (span p N) (roof p N (left p j)))
    (Strip.upper (span p N) (roof p N (right p j))) A (clock p N j) z
  refine ⟨h.measurable,?_,?_,?_,?_⟩
  · intro w hw
    exact h.below w hw.1 (hw.2.trans_le (roof_mono hp hb hN
      (left_mem_Icc.mpr ho) ht ht.1 (Ioo_subset_Icc_self hw.1.1)))
  · intro w hw h'
    exact hw.2.not_ge ((h.above w hw.1 h').trans (roof_mono hp hb hN ht
      (right_mem_Icc.mpr ho) ht.2 (Ioo_subset_Icc_self hw.1.1)))
  · intro w hw hw'
    have hh := hit hp hw
    exact h.below w hw.1 (hh.2.symm.trans_lt
      (roof_strict hp hb hN j hw.1.1 hh.1 ht (hw'.trans_eq hc)))
  intro w hw hw' h'
  have hh := hit hp hw
  exact (roof_strict hp hb hN j hw.1.1 ht hh.1 (hc.symm.trans_lt hw')).not_ge
    (hh.2.trans_le (h.above w hw.1 h'))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Chord
end
