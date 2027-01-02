module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Vacuum.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Mirror.Pack

/-! Restrict the real trial to any collection of activated sites. Inactive sites retain the original unit. The scale, placement and graph map stay fixed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Vacuum

open Finset Network Network.Flow Spherical
open Spherical.Projection.Registration (Model vacuum)
open Spherical.Mixed (Graph)
open Spherical.Pressure.Convolution
open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic.Initial (Separate Tested product_tested)
open Letter.Period.Magnetic.Initial.Place (blank)
open Letter.Period.Magnetic.Placement (Layout stack place)
open Slot (Mass Local point)
open scoped Classical

variable {κ : Type} {F G : Frame κ}
    {u b s r c : ℝ} {θ : Wide} {k : ℕ} {V : Finset Site} {M : Model F}

local notation "north₀" => Graph.single Atlas.north Atlas.north_norm
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 150000

open Acceleration.Support (toSlot unit)
open Slot (scale)
variable (ℓ : ℕ) (hA : 1 ≤ G.protect) (hu : (scale G ℓ).val/2 < 1/2)
    (L : Layout G ((scale G ℓ).val/2) b V.card)
    (D : Mass G b →L[ℝ] N Graph)
local notation "r₀" => Subtype.val (scale G ℓ)
local notation "E₀" => Acceleration.Support.Space G (r₀/2) r₀ {0}
local notation "empty₀" => Acceleration.Support.point θ (unit G (r₀/2) r₀ {0})
local notation "Q₀" => Mirror.pack ℓ θ hA hu L

def indices (V X : Finset Site) := univ.filter fun i : Fin V.card => (V.equivFin.symm i).val ∈ X

theorem indices_union (V X Y : Finset Site) :
    indices V (X ∪ Y) = indices V X ∪ indices V Y := by
  ext i
  simp [indices]

theorem indices_disjoint (V : Finset Site) {X Y : Finset Site} (h : Disjoint X Y) :
    Disjoint (indices V X) (indices V Y) :=
  disjoint_left.mpr fun _ hi hj => disjoint_left.mp h (mem_filter.mp hi).2 (mem_filter.mp hj).2

def active_row (X : Finset Site) (Y : ↥V → E₀) (i : ↥V) :=
  if i.val ∈ X then Y i else empty₀

theorem inactive_row {X : Finset Site} (Y : ↥V → E₀) {i : ↥V} (hi : i.val ∉ X) :
    toSlot r₀ (active_row (θ := θ) ℓ X Y i) = point θ (blank G (r₀/2)) := by
  rw [active_row,ite_eq_right hi]
  exact Acceleration.Support.origin_point θ _

theorem pack_row (X : Finset Site) (Y : ↥V → E₀) :
    Q₀ (active_row (θ := θ) ℓ X Y) = L.product θ hA hu (mask θ (indices V X)
      (fun j => toSlot r₀ (Y (V.equivFin.symm j)))) := by
  refine congrArg (L.product θ hA hu) (funext fun i => ?_)
  change toSlot r₀ (active_row (θ := θ) ℓ X Y (V.equivFin.symm i)) = _
  have he : i ∈ indices V X ↔ (V.equivFin.symm i).val ∈ X := by simp [indices]
  by_cases hi : i ∈ indices V X
  · rw [active_row,ite_eq_left (he.mp hi),mask,ite_eq_left hi]
  rw [inactive_row ℓ Y (mt he.mpr hi),mask,ite_eq_right hi]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Vacuum
end
