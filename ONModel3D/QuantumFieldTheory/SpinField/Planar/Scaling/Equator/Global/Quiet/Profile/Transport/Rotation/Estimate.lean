module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Rotation.System

/-! Uniform contact rules with the original smoothed point,
including support on the first surrounding cube. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport

open Critical NonGaussian MeasureTheory Filter Stress.Fixed Stress.Fixed.Construction
open Selection.Observation.Estimate.Discrete (Raw vector tensor diff)
open Selection.Speed (spacing)
open QFTInfra.LatticeMaximalCorrelation (shift)
open QFTInfra.Foundation (Point)
open Insertion (Frame Entries Rate Edge SensorWall)
open Rigid.Special.WallFilter
open Rigid.Special.WallFilter.Lattice (pair)
open Rigid.Special.Source.Flux (position_cubic clip_cubic sites_add)
open Mesh.Grid.Cube (sites direction_unit)
open Selection.Observation.Estimate.Single (spin gain)
open Equator.Window.Ramp.Budget.Plan.Scale (State leg leg_pos)
open Real (exp)

variable {F : Frame} {ν : State} {u P K H L α C : ℝ} {U : Raw}
    {i j : Fin 3} {X : Observable}
open Rigid.Special.Source.Flux (layer_price layer_support speed speed_bound)
open Rigid.Special.Source.Insertion (point_bounded)
open Thermal.Exclusion.Wall.Prediction (Pin pin)
open Real Set
variable {v D B N : ℝ} {x : Point 2} {r : ℕ} {Y : Observable}

def localized (F : Frame) (u : ℝ) (X : Observable) :=
  IsBoundedObservable X ∧ DependsOn X (box (4096 * core F u) : Set Site)

variable {c : Costs F.ν}

theorem Slab.local_point (h : Slab F u c.rate.E.α X L) (hp : Place F u c)
    (hx : ‖x‖ ≤ F.ρ) (b : ℝ) :
    localized F u (X * F.point x - b • F.point x) := by
  have hy := point_bounded hp.smooth x
  have hs := dependsOn_box_mono (by omega : core F u ≤ 4096 * core F u)
    (Frame.point_support hp.smooth (hp.gap hx).1)
  exact ⟨(h.localize.scalar.bounded.mul hy).sub (hy.smul b),fun _ _ e =>
    congrArg₂ (· - ·) (congrArg₂ (· * ·) (h.localize.support e) (hs e))
      (congrArg (b • ·) (hs e))⟩

structure Affine (F : Frame) (u : ℝ) (c : Costs F.ν) (L b : ℝ) (X : Observable) : Prop where
  coefficient : |b| ≤ L
  bounded : IsBoundedObservable X
  support : DependsOn X (box (4096 * core F u) : Set Site)
  localize : ∀ x : Point 2, ‖x‖ ≤ F.ρ → localized F u (X * F.point x - b • F.point x)
  outer : ∀ v ∈ Ioc (0:ℝ) 1, 64*(c.rate.E.c:ℝ)*u ≤ v →
    ∀ x : Point 2, ‖x‖ ≤ F.ρ →
    prediction (X * F.point x - b • F.point x) ⌊v*exp F.t⌋₊ ≤ L * c.remainder u v

theorem Slab.affine (h : Slab F u c.rate.E.α X L) (hp : Place F u c) :
    Affine F u c L (Count.beta F.ν X) X :=
  ⟨h.localize.bound,h.localize.scalar.bounded,h.localize.support,
    fun _ hx => h.local_point hp hx _,fun _ hv hc _ hx => h.transfer hp hv hc hx⟩

theorem Laws.count (h : Laws F u U P c) :
    Affine F u c (c.first P) (F.count u) (F.flux u) := h.dilation.affine h.place

theorem Laws.rotate (h : Laws F u U P c) (i j : Fin 3) :
    Affine F u c (c.first P) 0 (rotation F u i j) := by
  obtain ⟨hl,he⟩ := h.angular i j
  exact he ▸ hl.affine h.place

theorem Laws.special_local (h : Laws F u U P c) (hx : ‖x‖ ≤ F.ρ) (i : Fin 3) :
    localized F u (surface F u U (speed F i) * F.point x) := by
  simpa only [zero_smul,sub_zero] using (h.special i).local_point h.place hx 0

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport
end
