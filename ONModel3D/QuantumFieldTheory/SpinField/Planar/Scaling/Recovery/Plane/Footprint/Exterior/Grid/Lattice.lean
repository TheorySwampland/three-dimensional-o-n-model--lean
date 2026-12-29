module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Footprint.Exterior.Grid.Cell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Contact.Collar.Lattice
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Seam.Geometry.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Identify.Window
import Mathlib.Tactic.FinCases

/-! Exact sampled sites for the original plane and finite retained and
missing records on the grid. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Footprint.Exterior.Grid

open Critical Set UniqueCFT.Entropy
open Scaling.Equator.Plane (place)
open Footprint (planeLift)
open Hole.Seam.Geometry (mem_plane_image)

def sites (a : Spacing) (E : Set ℂ) : Set Site := place '' (Contact.planePosition a ⁻¹' E)

def position (a : Spacing) (x : Site) : ℂ := ⟨location a x 1,location a x 2⟩

theorem sites_eq (a : Spacing) (E : Set ℂ) :
    sites a E = location a ⁻¹' (planeLift '' E) := by
  ext x
  constructor
  · rintro ⟨j,hj,rfl⟩
    exact ⟨Contact.planePosition a j,hj,(Contact.location_place a j).symm⟩
  · intro hx
    obtain ⟨h₀,hx'⟩ := mem_plane_image.mp hx
    let j : Sweep.Site := ![x 1,x 2]
    refine ⟨j,hx',?_⟩
    funext k
    fin_cases k <;> simp [place, j, h₀]

theorem mem_sites {a : Spacing} {E : Set ℂ} {x : Site} :
    x ∈ sites a E ↔ x 0 = 0 ∧ position a x ∈ E := by
  rw [sites_eq]
  exact mem_plane_image

theorem coord_position (a : Spacing) (x : Site) (q : Fin 2) :
    Hole.Rectangle.coord (position a x) q = location a x q.succ := by
  fin_cases q <;> rfl

theorem finite_sites (a : Spacing) {E : Set ℂ} (hE : Bornology.IsBounded E) :
    (sites a E).Finite := by
  have hc : Continuous planeLift := by
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_const
    · exact Complex.continuous_re
    · exact Complex.continuous_im
  rw [sites_eq]
  exact (Current.Lattice.Identify.location_finite (hE.isCompact_closure.image hc) a).subset
    (preimage_mono (image_mono subset_closure))

variable {D : Set ℂ}

theorem finite_patch_sites (a : Spacing) (g : Cover D) (w : ℝ) :
    (sites a (patch g w)).Finite := by
  rw [sites_eq,patch,image_iUnion]
  apply Current.Lattice.Identify.location_finite _ a
  apply isCompact_iUnion
  intro p
  rw [piece,inset,Local.image_rectangle]
  exact isCompact_Icc

def retained (a : Spacing) (g : Cover D) (w : ℝ) : Finset Site :=
  (finite_patch_sites a g w).toFinset

def missing (a : Spacing) (g : Cover D) (w : ℝ) (hD : Bornology.IsBounded D) : Finset Site :=
  (finite_sites a hD).toFinset \ retained a g w

theorem mem_retained {a : Spacing} {g : Cover D} {w : ℝ} {x : Site} :
    x ∈ retained a g w ↔ x ∈ sites a (patch g w) :=
  Set.Finite.mem_toFinset _

theorem mem_missing {a : Spacing} {g : Cover D} {w : ℝ} {hD : Bornology.IsBounded D} {x : Site} :
    x ∈ missing a g w hD ↔ x ∈ sites a D ∧ x ∉ sites a (patch g w) := by
  rw [missing,Finset.mem_sdiff,Set.Finite.mem_toFinset,mem_retained]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Footprint.Exterior.Grid
end
