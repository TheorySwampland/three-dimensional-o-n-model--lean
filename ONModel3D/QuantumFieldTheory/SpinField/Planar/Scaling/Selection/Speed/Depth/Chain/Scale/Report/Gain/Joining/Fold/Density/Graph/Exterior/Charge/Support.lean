module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Charge.Pattern
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Distant
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Core
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Hull
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Sound

/-! The annular input to the density lies in the measured domain, including the empty diagram. The price of each full ring is paid relative to the unit weight. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Charge

open Filter MeasureTheory Network
open Network.Flow (Frame Wide Tuning Sphere Hulled)
open QFTInfra.Foundation (Point radius)
open Real (exp log)
open scoped Topology Classical

variable {κ : Type} {F : Frame κ} {N : Tuning κ}
    {c : Option (Fin F.ends.count)} {j : ℕ} {y : Point 2} {δ : ℝ}

open Flow.Room (Ample Region UnitCharge unit_power)
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 2048

variable (a : Ample F N F.bound) (hf : Flow.Fit F) (hp : Flow.Slot.Placement F (1/3))

include a hf in
theorem paid (c : Option (Fin F.ends.count)) (j : ℕ) :
    UnitCharge F F.bound (F.puff j) (Flow.pad (scene F c Frame.unit j) Frame.unit) := by
  cases c with
  | none => exact a.shells_price hf Frame.unit j
  | some i => exact a.core_price hf i Frame.unit j

include a hf hp

theorem prepared (c : Option (Fin F.ends.count)) (j : ℕ) :
    let v := scene F c Frame.unit j
    Region F N F.bound v (Flow.pad v Frame.unit) (region F N c j) 1 := by
  cases c with
  | none => exact a.shells_region hf hp (unit_power F) Flow.vacant j
  | some i => exact a.core_region hf hp (unit_power F) i j

theorem avoids (hy : y ∈ region F N c j) :
    Flow.Room.Avoids F N (scene F c Frame.unit j) y := by
  cases c with
  | none => exact Flow.Room.avoid_ring F N Frame.unit j y
  | some i =>
    have h : ((Frame.unit,j),y) ∈ F.beyond N id 1 := hy
    exact (Flow.Room.beyond_one h).avoids a.margins hf
      ((Flow.Room.core_enclosure hf hp (unit_power F) i).local_at hf j)

theorem covered (hy : y ∈ region F N c j) :
    let p := hull F N c j y
    Flow.Room.SoundAt F N F.bound p ∧ F.touched (Flow.Room.tag p) ≤ N.depth := by
  have h := prepared a hf hp c j
  have he := a.margins.entry hf h.proper.legal (avoids a hf hp hy)
  obtain ⟨S,hg,hn⟩ := a.margins.grid
  exact ⟨h.sound y hy,(he.count hg (Flow.Room.of_fit hf)).trans_eq hn.symm⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Charge
end
