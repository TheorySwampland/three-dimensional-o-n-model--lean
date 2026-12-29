module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Band.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Plate.Event.Basic

/-! # Ordinary time events for the reflected band experiment -/

@[expose] public section
noncomputable section

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Band

open UniqueCFT.Entropy
open Equator.Plane (Bit)
open Equator.Plane.Bridge (Row)
open Plate (Event Pose Probe)
open scoped Matrix.Norms.L2Operator

/-- Each reflected cell contains the displaced mark (false) and the fixed mark (true). -/
abbrev Mark := Chess.Slot × Bool

structure Marks (n : ℕ) where
  X : Probe n
  Y : Probe n

abbrev markerPeriod (L : ℕ) : ℕ+ := Chess.period 2 (4*L-1)

theorem markerPeriod_val {L : ℕ} (hL : 0 < L) : (markerPeriod L).val = 8*L := by
  change 2*(4*L-1+1) = 8*L
  omega

/-- Each ordinary coordinate is either translated to the second cell or
reflected within the first cell. -/
def markerCoordinate (L : ℕ) (r : ZMod 2) (z : ℤ) : ℤ :=
  if r = 0 then 4*(L:ℤ)-1-z else 4*(L:ℤ)+z

def markerPose (L : ℕ) (a : Sweep.Site) (i : Chess.Slot) : Pose where
  e := Equiv.refl _
  σ := fun k => decide ((if k = 0 then i.1 else i.2.1) = 0)
  a := fun k => markerCoordinate L (if k = 0 then i.1 else i.2.1) (a k)

theorem markerPose_atSite (L : ℕ) (a : Sweep.Site) (i : Chess.Slot) (z : Sweep.Site) (k : Fin 2) :
    (markerPose L a i).atSite z k = markerCoordinate L (if k = 0 then i.1 else i.2.1) (z k+a k) := by
  let r : ZMod 2 := if k = 0 then i.1 else i.2.1
  change (if decide (r = 0) then -(z k) else z k) + markerCoordinate L r (a k) = _
  by_cases hr : r = 0 <;> simp [markerCoordinate, hr, r] <;> omega

theorem markerPose_x (L : ℕ) (a : Sweep.Site) (i : Chess.Slot) (z : Sweep.Site) :
    (markerPose L a i).atSite z 0 = markerCoordinate L i.1 (z 0+a 0) := by
  rw [markerPose_atSite, ite_eq_left rfl]

theorem markerPose_y (L : ℕ) (a : Sweep.Site) (i : Chess.Slot) (z : Sweep.Site) :
    (markerPose L a i).atSite z 1 = markerCoordinate L i.2.1 (z 1+a 1) := by
  rw [markerPose_atSite, ite_eq_right (by decide : (1:Fin 2) ≠ 0)]

/-- Choose the lower endpoint of the ordinary time edge after reflection. -/
def markerTime (L : ℕ) (u : Chess.Slot → ℤ) (i : Mark) : ℤ :=
  let t := if i.2 then 0 else u i.1
  if i.1.2.2 = 0 then 2*(L:ℤ)-1+2*t else 6*(L:ℤ)-1-2*t

namespace Marks

variable {n : ℕ}

def ofMatrix {s t : Finset Bit} (X : Matrix (Row s) (Row s) ℂ) (Y : Matrix (Row t) (Row t) ℂ)
    (hX : ‖X‖ ≤ 1) (hY : ‖Y‖ ≤ 1) (hs : ∀ j ∈ s, j.2 < n) (ht : ∀ j ∈ t, j.2 < n) : Marks n :=
  ⟨⟨s,X,hs,hX,false⟩, ⟨t,Y,ht,hY,false⟩⟩

def probe (M : Marks n) (c : Bool) : Probe n := if c then M.Y else M.X

/-- Apply one scalar conjugation for each reflected coordinate. -/
def reflected (P : Probe n) (i : Chess.Slot) : Probe n :=
  let t := if i.2.2 = 0 then P.conjugate else P
  let y := if i.2.1 = 0 then t.conjugate else t
  if i.1 = 0 then y.conjugate else y

theorem reflected_region (P : Probe n) (i : Chess.Slot) : (reflected P i).region = P.region := by
  unfold reflected
  split <;> split <;> split <;> rfl

def event (M : Marks n) (L : ℕ) (a : Sweep.Site) (u : Chess.Slot → ℤ) (i : Mark) : Event n :=
  ⟨reflected (M.probe i.2) i.1, markerPose L a i.1, markerTime L u i, decide (i.1.2.2 = 0)⟩

theorem event_region (M : Marks n) (L : ℕ) (a : Sweep.Site) (u : Chess.Slot → ℤ) (i : Mark) :
    (M.event L a u i).probe.region = (M.probe i.2).region :=
  reflected_region _ _

theorem event_pose (M : Marks n) (L : ℕ) (a : Sweep.Site) (u : Chess.Slot → ℤ) (i : Mark) :
    (M.event L a u i).pose = markerPose L a i.1 := rfl

theorem event_time (M : Marks n) (L : ℕ) (a : Sweep.Site) (u : Chess.Slot → ℤ) (i : Mark) :
    (M.event L a u i).time = markerTime L u i := rfl

end Marks
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Band
end
