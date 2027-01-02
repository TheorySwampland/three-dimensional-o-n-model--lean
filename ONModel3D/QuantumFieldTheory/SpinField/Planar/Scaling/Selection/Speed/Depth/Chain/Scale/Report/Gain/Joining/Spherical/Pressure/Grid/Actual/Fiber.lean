module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Orbit.Fiber
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Orbit.Sign
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Orbit.Anchor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Natural
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.State

/-! The physical compatibility subspace is stable for every support.
On a singleton this uses both oriented charts and the naturality of their
low-coordinate maps. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Actual

open Finset Network.Flow
open Atlas (Cell)
open Spherical.Projection
open Registration (Model)
open Mixed (Graph)
open Letter.Period.Magnetic (N)
open Mark (negative)
open Mark.Orbit (push)
open Slot (Mass)
open Critical (Spacing)
open Coupling
open scoped Classical

variable {κ : Type} {F F' : Frame κ} {M : Model F} {u a δ : ℝ} {η : Wide} {ρ : Spacing}
    {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    {n : ℕ} {i : Cell n} {T : Finset (Cell n)}
    (S : U →L[ℝ] Mass F' u) (P : Finset (Cell n) → N Graph →L[ℝ] U)

local notation "σ" => (1/(n:ℝ))
local notation "W" => Carrier.Common (Mass F' u)
local notation "turn" => Reflected.change Reflected.action
set_option maxHeartbeats 620000
set_option synthInstance.maxHeartbeats 140000

variable (h : Natural S P)

include h in
theorem flipped {v : Carrier.Common (Mass F' u)}
    (hv : v ∈ compatible M a δ η ρ S P T) :
    turn v ∈ compatible M a δ η ρ S P (Grid.Orbit.mirror T) := by
  by_cases ht : ∃ i, T = {i}
  · obtain ⟨i,rfl⟩ := ht
    rw [Grid.Orbit.mirror_singleton]
    have hl : Linked M a δ η ρ (Orientation.choose i.mirror)
        (toFace S P i.mirror (turn v)) := by
      rw [h.toFace_mirror,Orientation.choose_mirror]
      exact linked S P hv
    have hr := from_linked S P (i := i.mirror) hl
    rwa [fromFace_toFace] at hr
  refine ⟨?_,?_⟩
  · rw [Reflected.change_total]
    exact (Reflected.project_reflect M σ T _).trans
      (congrArg Reflected.reflect (supported_total S P hv))
  intro i hi
  have he := congrArg Grid.Orbit.mirror hi
  rw [Grid.Orbit.mirror_twice,Grid.Orbit.mirror_singleton] at he
  exact (ht ⟨_,he⟩).elim

def fiber (M : Model F) (a δ : ℝ) (η : Wide) (ρ : Spacing)
    (S : U →L[ℝ] Mass F' u) (P : Finset (Cell n) → N Graph →L[ℝ] U)
    (h : Natural S P) : Grid.Orbit.Fiber M (Mass F' u) n where
  space := compatible M a δ η ρ S P
  support _ _ hv := Convolution.Carried.of_fixed (supported_total S P hv)
  flip _ _ hv := flipped S P h hv

open Spherical.Projection.Carrier (enter place)

include h in
theorem offered_spin (T : Finset (Cell n)) : Grid.Orbit.Sign.Packet spin S (P T) := by
  intro z
  change ((push negative (0 + S (P T z)),Polarity.neg 0),Polarity.neg z) =
    ((0 + S (P T (Polarity.neg z)),0),Polarity.neg z)
  rw [zero_add,zero_add,h.sign,map_zero]

include h in
theorem offered_mirror (T : Finset (Cell n)) (z : N Graph) :
    turn (enter S (P T) (place z)) =
      enter S (P (Grid.Orbit.mirror T)) (place (Reflected.reflect z)) := by
  change ((0 + S (P T z),Reflected.reflect 0),Reflected.reflect z) =
    ((0 + S (P (T.image Cell.mirror) (Reflected.reflect z)),0),Reflected.reflect z)
  rw [h.mirror,map_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Actual
end
