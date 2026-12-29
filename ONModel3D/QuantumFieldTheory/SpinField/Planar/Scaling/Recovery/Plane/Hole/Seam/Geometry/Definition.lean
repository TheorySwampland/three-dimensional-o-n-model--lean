module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Seam
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! The retained inner and far records, the two strip interiors and the
eight pieces near their endpoints are sets of sites on the original grid. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Hole.Seam.Geometry

open Critical Set
open Footprint (planeLift)

def height (u v : ℂ) (δ : ℝ) (b : Fin 2) : ℝ := ![u.im-δ, v.im+δ] b

def edge (u v : ℂ) (δ M : ℝ) (e : Fin 4) : ℝ :=
  ![-(M-1), u.re-2*δ, v.re+2*δ, M-1] e

def base (a : Spacing) (u v : ℂ) (δ M : ℝ) : Set Site :=
  location a ⁻¹' (planeLift '' (inner u v δ ∪ far M))

/-- The part of a horizontal strip outside the inner and far records. -/
def band (a : Spacing) (u v : ℂ) (δ M w : ℝ) (b : Fin 2) : Set Site :=
  {x | x 0 = 0 ∧ |location a x 2-height u v δ b| ≤ 2*w ∧ x ∉ base a u v δ M}

def subject (a : Spacing) (u v : ℂ) (δ M w d : ℝ) (b : Fin 2) : Set Site :=
  {x ∈ band a u v δ M w b | ∀ e : Fin 4, d ≤ |location a x 1-edge u v δ M e|}

def endpoint (a : Spacing) (u v : ℂ) (δ M w d : ℝ) (b : Fin 2) (e : Fin 4) : Set Site :=
  {x ∈ band a u v δ M w b | |location a x 1-edge u v δ M e| ≤ d}

variable {a : Spacing} {u v : ℂ} {δ M w d : ℝ} {x : Site} {b : Fin 2} {e : Fin 4}

theorem mem_plane_image {A : Set ℂ} :
    location a x ∈ planeLift '' A ↔
      x 0 = 0 ∧ Complex.mk (location a x 1) (location a x 2) ∈ A := by
  constructor
  · rintro ⟨z,hz,he⟩
    have ht : a.val * (x 0 : ℝ) = 0 := by
      simpa [planeLift, location] using (congrFun he 0).symm
    have hx₀ := (mul_eq_zero.mp ht).resolve_left (ne_of_gt a.property)
    have hz' : Complex.mk (location a x 1) (location a x 2) = z := by
      apply Complex.ext
      · exact (congrFun he 1).symm
      · exact (congrFun he 2).symm
    exact ⟨by exact_mod_cast hx₀, hz' ▸ hz⟩
  · rintro ⟨hx₀,hx⟩
    refine ⟨_,hx,?_⟩
    funext j
    fin_cases j <;> simp [planeLift, location, hx₀]

theorem mem_base_iff :
    x ∈ base a u v δ M ↔ x 0 = 0 ∧
      Complex.mk (location a x 1) (location a x 2) ∈ inner u v δ ∪ far M :=
  mem_plane_image

theorem band_frame (hx : x ∈ band a u v δ M w b) :
    |location a x 1| ≤ M-1 ∧ |location a x 2| ≤ M-1 := by
  have hn : Complex.mk (location a x 1) (location a x 2) ∉ far M :=
    fun h => hx.2.2 (mem_base_iff.mpr ⟨hx.1, Or.inr h⟩)
  have h := not_not.mp hn
  exact ⟨abs_le.mpr h.1, abs_le.mpr h.2⟩

theorem subject_geometry (hx : x ∈ subject a u v δ M w d b) :
    x 0 = 0 ∧ |a.val * (x 2 : ℝ)-height u v δ b| ≤ 2*w ∧ |a.val * (x 1 : ℝ)| ≤ M :=
  ⟨hx.1.1, hx.1.2.1, (band_frame hx.1).1.trans (by linarith)⟩

theorem endpoint_flat (hx : x ∈ endpoint a u v δ M w d b e) : x 0 = 0 := hx.1.1

/-- Split each row of the exterior cover into the base, the two strip
interiors and the four endpoint pieces of each strip. -/
theorem lattice_subset (a : ℕ → Spacing) (u v : ℂ) (δ M w d : ℝ) (i : ℕ) :
    lattice a u v δ M w i ⊆
      base (a i) u v δ M ∪ (⋃ b : Fin 2, subject (a i) u v δ M w d b) ∪
        (⋃ b : Fin 2, ⋃ e : Fin 4, endpoint (a i) u v δ M w d b e) := by
  intro x hx
  have h : location (a i) x ∈ planeLift '' cover u v δ M w := hx
  obtain ⟨h₀,h⟩ := mem_plane_image.mp h
  rcases h with hJ | hB
  · exact Or.inl (Or.inl (mem_base_iff.mpr ⟨h₀,hJ⟩))
  by_cases hJ : x ∈ base (a i) u v δ M
  · exact Or.inl (Or.inl hJ)
  have hb : ∃ b : Fin 2, x ∈ band (a i) u v δ M w b := by
    rcases hB with hl | hu
    · exact ⟨0,h₀,hl,hJ⟩
    · exact ⟨1,h₀,hu,hJ⟩
  obtain ⟨b,hb⟩ := hb
  by_cases hd : ∀ e : Fin 4, d ≤ |location (a i) x 1-edge u v δ M e|
  · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨b,hb,hd⟩))
  obtain ⟨e,he⟩ := not_forall.mp hd
  exact Or.inr (mem_iUnion.mpr ⟨b,mem_iUnion.mpr ⟨e,hb,(lt_of_not_ge he).le⟩⟩)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Hole.Seam.Geometry
end
