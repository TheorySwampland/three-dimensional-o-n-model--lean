module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Inner.Event
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Plate.Split

/-! # Independent translations of the east and north groups of events -/

@[expose] public section
noncomputable section

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Inner

open UniqueCFT.Entropy
open Plate (Pose Event)

def xs : Finset Chess.Slot := Finset.univ.filter fun i => i.2.1 = 1

def ys : Finset Chess.Slot := Finset.univ.filter fun i => i.1 = 1

namespace Family

variable {n : ℕ} (F : Family n)

/-- Move the east group in time and x and the north group in time and y. -/
def events (h : ℕ) (u : Chess.Slot → ℤ) (v w : ℤ) : Chess.Slot → Event n :=
  Plate.north (Plate.east (fun i => F.event h i (u i)) xs v) ys w

theorem events_time (h : ℕ) (u : Chess.Slot → ℤ) (v w : ℤ) (i : Chess.Slot) :
    (F.events h u v w i).time =
      F.start i.2 (u i) + (if i.2.1 = 1 then v else 0) + (if i.1 = 1 then w else 0) := by
  by_cases hx : i.2.1 = 1 <;> by_cases hy : i.1 = 1 <;>
    simp [events, Plate.east, Plate.north, xs, ys, hx, hy, Event.move, event_time]

theorem events_x (h : ℕ) (u : Chess.Slot → ℤ) (v w : ℤ) (i : Chess.Slot) (z : Sweep.Site) :
    (F.events h u v w i).pose.atSite z 0 =
      (F.event h i (u i)).pose.atSite z 0 + (if i.2.1 = 1 then v else 0) := by
  by_cases hx : i.2.1 = 1 <;> by_cases hy : i.1 = 1 <;>
    simp [events, Plate.east, Plate.north, xs, ys, hx, hy, Event.move, Pose.atSite_move]
  rfl

theorem events_y (h : ℕ) (u : Chess.Slot → ℤ) (v w : ℤ) (i : Chess.Slot) (z : Sweep.Site) :
    (F.events h u v w i).pose.atSite z 1 =
      (F.event h i (u i)).pose.atSite z 1 + (if i.1 = 1 then w else 0) := by
  by_cases hx : i.2.1 = 1 <;> by_cases hy : i.1 = 1 <;>
    simp [events, Plate.east, Plate.north, xs, ys, hx, hy, Event.move, Pose.atSite_move]
  rfl

theorem events_region (h : ℕ) (u : Chess.Slot → ℤ) (v w : ℤ) (i : Chess.Slot) :
    (F.events h u v w i).probe.region = (F.probe i.2).region := by
  by_cases hx : i.2.1 = 1 <;> by_cases hy : i.1 = 1 <;>
    simp [events, Plate.east, Plate.north, xs, ys, hx, hy, Event.move, event_region]

end Family
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Inner
end
