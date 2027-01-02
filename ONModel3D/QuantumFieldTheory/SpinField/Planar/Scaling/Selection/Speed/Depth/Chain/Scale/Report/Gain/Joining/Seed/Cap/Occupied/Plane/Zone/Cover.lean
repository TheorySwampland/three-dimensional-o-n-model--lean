module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Zone.Cover
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Registration.Pick
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Cover
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Subdivision.Neighbor
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! At the vacuum the blocked region is exactly the polar cap. Its enlargement by the registration radius covers the cap and excludes all remaining cells. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Plane

open Finset Network Network.Flow Spherical
open Spherical.Projection.Registration (Model vacuum)
open QFTInfra.Foundation (Point)
open scoped Classical

variable {κ : Type} {F : Frame κ} {c : Point 2} {r U : ℝ} {v : Lens.View F c r}
    {n : ℕ} {M : Model F} {side : Bool}

def poleSet (v : Lens.View F c r) (U : ℝ) (n : ℕ) : Finset (Atlas.Cell n) :=
  Atlas.patch n (-v.axis) (Lens.depth F U*r + 24*(1/(n:ℝ)))

theorem near_center {p : Atlas.Space} (hn : 0 < n) (hp : ‖p‖ = 1) :
    ∃ i : Atlas.Cell n, dist p i.center ≤ 2/(n:ℝ) := by
  obtain ⟨i,hi⟩ := Atlas.cover hn hp
  refine ⟨i,hi.trans_eq ?_⟩
  rw [Atlas.gap]
  ring

private theorem polar {p : Atlas.Space} (hp : p ∈ Zone.obstacle v M U side vacuum) :
    dist p (-v.axis) ≤ Lens.depth F U*r := by
  rcases hp.2 with h | ⟨i,_⟩
  · exact h
  exact Fin.elim0 i

theorem pole_cover (v : Lens.View F c r) (M : Model F) (U : ℝ) (side : Bool) (hn : 0 < n) :
    Zone.Covers (Zone.obstacle v M U side vacuum) (poleSet v U n) := by
  intro p hp
  obtain ⟨i,hi⟩ := near_center hn hp.1
  rw [dist_comm] at hi
  refine ⟨i,mem_filter.mpr ⟨mem_univ _,?_⟩,
    hi.trans (div_le_div_of_nonneg_right (by norm_num) (Nat.cast_nonneg _))⟩
  have h : 2/(n:ℝ) ≤ 24*(1/(n:ℝ)) := by
    rw [mul_one_div]
    exact div_le_div_of_nonneg_right (by norm_num) (Nat.cast_nonneg _)
  exact (dist_triangle _ p _).trans ((add_le_add (hi.trans h) (polar hp)).trans_eq (add_comm ..))

theorem pole_distant (side : Bool) (hM : M.radius = 24) {T : Finset (Atlas.Cell n)}
    (h : Disjoint T (poleSet v U n)) :
    Zone.Distant M (Zone.obstacle v M U side vacuum) (1/(n:ℝ)) T := by
  intro i hi p hp
  apply lt_of_not_ge
  intro he
  rw [hM] at he
  apply disjoint_left.mp h hi
  exact mem_filter.mpr ⟨mem_univ _,(dist_triangle _ p _).trans
    ((add_le_add he (polar hp)).trans_eq (add_comm ..))⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Plane
end
