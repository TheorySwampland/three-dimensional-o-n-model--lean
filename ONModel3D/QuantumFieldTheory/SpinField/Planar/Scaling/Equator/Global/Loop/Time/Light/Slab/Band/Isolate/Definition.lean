module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Band.Separate.Marker

/-! # The two angled displacements of the reflected band markings -/

@[expose] public section
noncomputable section

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Band

open UniqueCFT.Entropy

/-- The reflection label of the selected spatial axis. -/
def axis (j : Fin 2) (i : Mark) : ZMod 2 :=
  if j = 0 then i.1.1 else i.1.2.1

/-- The marks in the moving first tilted strip. -/
def main (j : Fin 2) (i : Mark) : Bool :=
  decide ((axis j i = 0 ↔ i.1.2.2 = 0) ∧ i.2 = decide (axis j i = 0))

/-- The marks in the moving perpendicular tilted strip. -/
def cross (j : Fin 2) (i : Mark) : Bool :=
  decide (axis (Equiv.swap 0 1 j) i ≠ 0 ∧ i.1.2.2 ≠ 0)

def dt (j : Fin 2) (v w : ℤ) (i : Mark) : ℤ :=
  (if main j i then v else 0)+(if cross j i then w else 0)

def dx (j : Fin 2) (v w : ℤ) (i : Mark) (k : Fin 2) : ℤ :=
  if k = j then (if main j i then v else 0) else (if cross j i then w else 0)

namespace Marks

variable {n : ℕ}

def events (M : Marks n) (L : ℕ) (a : Sweep.Site) (j : Fin 2)
    (u : Chess.Slot → ℤ) (v w : ℤ) : Mark → Plate.Event n :=
  M.shifted L a u (dt j v w) (dx j v w)

theorem events_time (M : Marks n) (L : ℕ) (a : Sweep.Site) (j : Fin 2)
    (u : Chess.Slot → ℤ) (v w : ℤ) (i : Mark) :
    (M.events L a j u v w i).time = markerTime L u i + dt j v w i :=
  rfl

theorem events_region (M : Marks n) (L : ℕ) (a : Sweep.Site) (j : Fin 2)
    (u : Chess.Slot → ℤ) (v w : ℤ) (i : Mark) :
    (M.events L a j u v w i).probe.region = (M.probe i.2).region :=
  M.event_region L a u i

theorem events_atSite (M : Marks n) (L : ℕ) (a : Sweep.Site) (j : Fin 2)
    (u : Chess.Slot → ℤ) (v w : ℤ) (i : Mark) (z : Sweep.Site) (k : Fin 2) :
    (M.events L a j u v w i).pose.atSite z k =
      markerCoordinate L (axis k i) (z k+a k) + dx j v w i k := by
  change ((M.event L a u i).pose.move ![dx j v w i 0, dx j v w i 1]).atSite z k = _
  rw [Plate.Pose.atSite_move, event_pose, Pi.add_apply, markerPose_atSite]
  fin_cases k <;> rfl

end Marks
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Band
end
