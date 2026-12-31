module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Cylinder.Point
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Cylinder.Arrival
import Mathlib.Tactic.Positivity

/-! Shift a fixed offset by one step without transporting vectors
between nonidentical Hilbert spaces. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Cylinder

open Filter Finset MeasureTheory Reference Critical
open Meet.Reading (Hilbert positive)
open Meet.Reading.Orbit
open LocalTest (regular)
open Chain.Scale.Report.Gain.Carrier (Decays canon)
open Chain.Scale.Report.Gain.Carrier.Contact (Words Follows model_positive)
open Letter.Packet.Field (Model)
open scoped Classical Topology RealInnerProductSpace

variable {A X : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {Q : FieldLaw 2} {Δ : ℝ} {m : ℕ} {v : Model Q Δ m A}
    {D : Detector A X} {x : X} {U : Ultrafilter ℕ}

open Update.Power (Pair extract)
open Meet.Restart.Layer (average)
variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {η : ℝ} {T : Axis.Kernel v}
    {w : Data v D x U}

open Chain.Scale.Report.Gain.Carrier.Contact (norm_budget)
open Chain.Scale.Report.Gain.Carrier (advance)
open Chain.Scale.Report.Gain.Carrier.Feedback (summed)

def Data.arrival (w : Data v D x U) (n : ℕ) (j : ℤ) (i : ℕ) : Hilbert (w.next j i) :=
  w.Y i n (index w.R j i + 1)

theorem Profile.next_field (z : Profile w) (n : ℕ) (j : ℤ) :
    Follows U (w.next j) v.q (w.arrival n j) (z.h n (j+1)).val.val := by
  intro ε hε
  obtain ⟨S,L,R,h₁,h₂,h₃⟩ := z.field n (j+1) ε hε
  refine ⟨S,L,R,h₁,?_,h₃⟩
  filter_upwards [h₂,inside w.time j] with i hi hi'
  unfold Data.vec Data.base at hi
  rw [hi'.next] at hi
  exact hi

theorem Data.next_price (w : Data v D x U) (n : ℕ) (j : ℤ) :
    ∃ d > (0:ℝ), ∃ C, ∀ᶠ i in U, Decays (w.next j i) 2 d C
      (canon ((w.next_base j).positive i) (w.arrival n j i)) := by
  obtain ⟨d,hd,h⟩ := w.forward n 2 le_rfl
  obtain ⟨C,_,hC⟩ := h 1 one_pos
  refine ⟨d/2,half_pos hd,Source.factor d * (C * Axis.growth 1 (j+1)),?_⟩
  filter_upwards [hC (j+1),inside w.time j] with i hi hi'
  unfold Data.vec Data.base at hi
  rw [hi'.next] at hi
  exact (hi.canonical ((w.next_base j).positive i) (by decide) hd).mono (by decide) le_rfl le_rfl

omit [Nonempty A] in
theorem source_norm {q : Letters A} (hq : ∀ S x, 0 < entries q S x)
    {V : Hilbert q} {d D : ℝ} (hd : 0 < d) (h : Source.Bound q 2 d D V) :
    ‖V‖ ≤ Source.factor d * D :=
  norm_budget hq (k := 2) (by decide) (half_pos hd) (h.canonical hq (by decide) hd)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Cylinder
end
