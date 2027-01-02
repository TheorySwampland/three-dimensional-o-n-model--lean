module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Start
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Chamber.Canvas
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Orientation.Low
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Orbit.Spatial

/-! Weight, spatial reflection and spin on the actual singleton input agree with their cellwise actions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling

open Network Network.Flow
open Registration
open Registration.Arm (Anchor)
open Atlas (Cell)
open Mixed (Graph)
open Critical (Spacing)
open Letter.Period.Magnetic
open Footprint (realize SeedPair)
open Network.Flow.Slot (Mass Local)
open Mark (negative)
open Mark.Orbit (polarity push)
open scoped Classical Topology
open Filter

variable {κ : Type} {F F' : Frame κ} {M : Model F}
    {K u s C ε : ℝ} {ρ : Spacing} {n : ℕ} {v : Atlas.Space}

set_option maxRecDepth 4096
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

open Network.Eliminate (low)
open Calibration.High (Supply)

variable [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d : ℝ} {η : Wide} [FiniteDimensional ℝ (low Q Δ p)]
    {X : Supply κ Q Δ p d u η} {k : Atlas.Column.Kit X.F u Δ η}
    {c : Atlas.Column.Selected X k} {sp : Spectrum Q Δ}
    (j : SeedPair M sp c s) (g : Arm.Geometry M K) (he : K = 4*M.radius)
    (l : Patch.Mesh M K n) (i : Cell n)

local notation "W" => Carrier.Common (Mass X.F u)
local notation "E" => Mass X.F u
local notation "U" => low Q Δ p
local notation "i₀" => Orientation.choose i

open Pressure.Grid (canvas put Body)
open Finset

variable (δ : ℝ) {a : ℝ} (ha : 0 ≤ a)

open Pressure.Grid.Orbit (spatial)
open Chamber (each each_at)
open Reference.Locality (weight)

local notation "fresh" => start j g he l δ ha
local notation "sheet" => (fun _ : Finset (Cell n) => W)

theorem start_spin (h : Visible j g he δ) (x : Cell n → U) :
    each (canvas n ha) (spin (F' := X.F) (u := u)).toContinuousLinearEquiv.toContinuousLinearMap (fresh x) =
      fresh (Projection.bundle (fun _ => Coordinate.spin sp p) x) := by
  refine (canvas n ha).equal ℝ sheet fun T hT => ?_
  rw [each_at _ _ _ hT]
  by_cases hh : ∃ i, T = {i}
  · obtain ⟨i,rfl⟩ := hh
    rw [start_single,start_single]
    exact h.internal _ l i (x i)
  rw [start_many _ _ _ _ _ _ _ (not_exists.mp hh),start_many _ _ _ _ _ _ _ (not_exists.mp hh),
    map_zero]

theorem start_weight (w : Cell n → ℝ) (x : Cell n → U) :
    (canvas n ha).change sheet w (fresh x) = fresh (Reference.Locality.weight (V := fun _ => U) w x) := by
  refine (canvas n ha).equal ℝ sheet fun T _ => ?_
  rw [Canvas.change_apply]
  by_cases hh : ∃ i, T = {i}
  · obtain ⟨i,rfl⟩ := hh
    rw [start_single,start_single,Canvas.one_height]
    exact (map_smul (initial j g he l i δ) (Real.exp (w i)) (x i)).symm
  rw [start_many _ _ _ _ _ _ _ (not_exists.mp hh),start_many _ _ _ _ _ _ _ (not_exists.mp hh),
    smul_zero]

theorem start_mirror (x : Cell n → U) :
    (spatial n ha E).isometry (fresh x) = fresh (Orientation.low n U x) := by
  refine (canvas n ha).equal ℝ sheet fun T hT => ?_
  refine (Pressure.Grid.Orbit.spatial_at (fresh x) (t := T) hT).trans ?_
  by_cases hh : ∃ i, T = {i}
  · obtain ⟨i,rfl⟩ := hh
    change Reflected.change Reflected.action
      ((canvas n ha).atSet ℝ sheet (({i} : Finset _).image Cell.mirror) (fresh x)) = _
    rw [image_singleton,start_single,start_single]
    have h := initial_mirror j g he l i.mirror (δ := δ) (x i.mirror)
    rw [Cell.mirror_mirror] at h
    exact h.symm
  have image_image_mirror (Y : Finset (Cell n)) : (Y.image Cell.mirror).image Cell.mirror = Y :=
    Pressure.Grid.Orbit.mirror_twice Y
  have hm : ∀ i, T.image Cell.mirror ≠ {i} := by
    intro i hi
    refine hh ⟨i.mirror,?_⟩
    rw [← image_image_mirror T,hi,image_singleton]
  change Reflected.change Reflected.action
    ((canvas n ha).atSet ℝ sheet (T.image Cell.mirror) (fresh x)) = _
  rw [start_many _ _ _ _ _ _ _ hm,start_many _ _ _ _ _ _ _ (not_exists.mp hh),map_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling
end
