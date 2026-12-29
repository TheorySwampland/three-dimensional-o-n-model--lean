module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Seam.Geometry.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Identify.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Guard.Definition
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Hole.Reduce

open Critical Scaling Filter Set StatisticalMechanics
open Footprint (planeLift)
open QFTInfra.Foundation (Point)
open Scaling.Equator.Arm.Opening.Guard (Flat)
open scoped Topology

def center (a : Spacing) (u v : ℂ) (δ : ℝ) : Set Site :=
  location a ⁻¹' (planeLift '' Seam.inner u v δ)

def exterior (a : Spacing) (M : ℝ) : Set Site :=
  location a ⁻¹' (planeLift '' Seam.far M)

theorem base_eq (a : Spacing) (u v : ℂ) (δ M : ℝ) :
    Seam.Geometry.base a u v δ M = center a u v δ ∪ exterior a M := by
  rw [Seam.Geometry.base,image_union,preimage_union]
  rfl

theorem finite_center (a : Spacing) (u v : ℂ) (δ : ℝ) : (center a u v δ).Finite := by
  rw [center,Seam.inner,Local.image_rectangle]
  exact Current.Lattice.Identify.location_finite isCompact_Icc a

theorem flat_center (a : Spacing) (u v : ℂ) (δ : ℝ) :
    Flat (finite_center a u v δ).toFinset := by
  intro x hx
  have h : x ∈ center a u v δ := (Set.Finite.mem_toFinset _).mp hx
  exact (Seam.Geometry.mem_plane_image.mp h).1

def lower (u : ℂ) (n : ℕ) : Point 2 := fun j => planeLift u j + -Local.width n

def upper (v : ℂ) (n : ℕ) : Point 2 := fun j => planeLift v j - -Local.width n

theorem finite_window (a : Spacing) (u v : ℂ) (n : ℕ) :
    (location a ⁻¹' Local.neighborhood u v n).Finite := by
  refine (Current.Lattice.Identify.location_finite
    (isCompact_Icc (a := lower u n) (b := upper v n)) a).subset ?_
  exact fun _ h => ⟨fun j => (h j).1.le, fun j => (h j).2.le⟩

theorem window_band {a : Spacing} {u v : ℂ} {n : ℕ} {δ : ℝ}
    (hn : Local.width n ≤ δ / 2) {x : Site}
    (hx : x ∈ location a ⁻¹' Local.neighborhood u v n) :
    u.im - δ/2 ≤ a.val * (x 2 : ℝ) ∧ a.val * (x 2 : ℝ) ≤ v.im + δ/2 := by
  have h : u.im + -Local.width n < a.val * (x 2 : ℝ) ∧
      a.val * (x 2 : ℝ) < v.im - -Local.width n := hx 2
  constructor <;> linarith only [h.1,h.2,hn]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Hole.Reduce
end
