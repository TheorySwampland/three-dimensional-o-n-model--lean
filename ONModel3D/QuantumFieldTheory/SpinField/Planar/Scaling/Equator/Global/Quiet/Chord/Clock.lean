module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Chord.Scale
import Mathlib.Topology.Order.IntermediateValue

/-! Every site in the swept strip has a unique radius of entry.
The clock includes the two limiting graphs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Chord

open Set Real
open Loop.Probe.Tip.Chart

open Strip (active window)

variable {p N t : ℝ} {j : End} {z : ℂ}

def band (p N : ℝ) (j : End) :=
  active (span p N) (roof p N (left p j)) (roof p N (right p j))

open Classical in
def clock (p N : ℝ) (j : End) (z : ℂ) : ℝ :=
  if h : z ∈ band p N j ∧ ∃ t ∈ range p j, roof p N t z.re = z.im
  then h.2.choose else 0

theorem hit (hp : Small p) (hz : z ∈ band p N j) :
    clock p N j z ∈ range p j ∧ roof p N (clock p N j z) z.re = z.im := by
  have he : ∃ t ∈ range p j, roof p N t z.re = z.im :=
    intermediate_value_Icc (ordered p j).le (roof_continuous hp j N z.re) hz.2
  rw [clock,dite_eq_left (And.intro hz he)]
  exact he.choose_spec

theorem reading_time (hp : Small p) (hb : p ≤ 1/100000) (hN : 0 < N)
    (hz : z ∈ band p N j) (ht : t ∈ range p j) (he : roof p N t z.re = z.im) :
    clock p N j z = t := by
  have h := hit hp hz
  exact (roof_strict hp hb hN j hz.1.1).injOn h.1 ht (h.2.trans he.symm)

theorem measurable_clock (hp : Small p) (hb : p ≤ 1/100000) (hN : 0 < N) (j : End) :
    Measurable (clock p N j) := by
  have hm : MeasurableSet (band p N j) := (Strip.window_active (span_pos hp hN)
    (roof_measurable ..) (roof_measurable ..)).measurable
  apply measurable_of_Iio
  intro u
  have hi : MeasurableSet {z ∈ band p N j | clock p N j z < u} := by
    rcases le_or_gt u (left p j) with hl|hl
    · rw [show {z ∈ band p N j | clock p N j z < u} = ∅ from
        eq_empty_of_forall_notMem fun _ hz => (hl.trans (hit hp hz.1).1.1).not_gt hz.2]
      exact MeasurableSet.empty
    rcases lt_or_ge (right p j) u with hu|hu
    · rw [show {z ∈ band p N j | clock p N j z < u} = band p N j by
        ext z
        exact ⟨And.left,fun hz => ⟨hz,(hit hp hz).1.2.trans_lt hu⟩⟩]
      exact hm
    have he : {z ∈ band p N j | clock p N j z < u} =
        band p N j ∩ {z | z.im < roof p N u z.re} := by
      ext z
      refine and_congr_right fun hz => ?_
      change clock p N j z < u ↔ z.im < roof p N u z.re
      rw [← (hit hp hz).2]
      exact ((roof_strict hp hb hN j hz.1.1).lt_iff_lt (hit hp hz).1 ⟨hl.le,hu⟩).symm
    rw [he]
    exact hm.inter (measurableSet_lt Complex.measurable_im
      ((roof_measurable ..).comp Complex.measurable_re))
  have he : clock p N j ⁻¹' Iio u =
      {z ∈ band p N j | clock p N j z < u} ∪ ((band p N j)ᶜ ∩ {z | (0:ℝ) < u}) := by
    ext z
    by_cases hz : z ∈ band p N j
    · simp [hz]
    simp [hz,clock]
  rw [he]
  exact hi.union (hm.compl.inter (MeasurableSet.const (0 < u)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Chord
end
