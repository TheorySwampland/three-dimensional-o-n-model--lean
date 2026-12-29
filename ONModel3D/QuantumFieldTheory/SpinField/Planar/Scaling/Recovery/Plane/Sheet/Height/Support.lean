module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Height.Round
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Footprint.Approximation.Tube
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! A shrinking positive-time tube reads a finite-height lattice
slab, and its spatial support retains any strict coordinate margin. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Sheet.Height

open Critical Set Metric QFTInfra.Foundation
open Footprint (planeLift)
open Footprint.Approximation (positiveTube)

def spaceCoordinate (i : Fin 2) (z : ℂ) : ℝ := ![z.re,z.im] i

theorem lift_coordinate (z : ℂ) (i : Fin 2) :
    planeLift z i.succ = spaceCoordinate i z := by
  fin_cases i <;> rfl

/-- The available lattice layers and the permitted planar coordinates. -/
def slab (a : Spacing) (w : ℕ) (K : Set ℂ) (d : ℝ) : Set Site :=
  {p | 0 ≤ p 0 ∧ p 0 ≤ (w:ℤ) ∧ ∃ z ∈ K, ∀ i : Fin 2,
    |location a p i.succ - spaceCoordinate i z| < d}

theorem tube_sites {a : Spacing} {w : ℕ} {K : Set ℂ} {d : ℝ}
    (hd : d ≤ (w:ℝ)*a.val) : location a ⁻¹' positiveTube K d ⊆ slab a w K d := by
  intro p hp
  have hp' : location a p ∈ positiveTube K d := hp
  obtain ⟨_,⟨z,hz,rfl⟩,hclose⟩ := mem_thickening_iff.mp hp'.1
  have hpos : 0 < a.val*(p 0:ℝ) := hp'.2
  have hcoord := (dist_le_pi_dist (location a p) (planeLift z) 0).trans_lt hclose
  change dist (a.val*(p 0:ℝ)) 0 < d at hcoord
  rw [Real.dist_eq,sub_zero] at hcoord
  have hlo : (0:ℝ) < (p 0:ℝ) := pos_of_mul_pos_right hpos a.property.le
  have hup : (p 0:ℝ) ≤ w := le_of_mul_le_mul_left
    ((le_abs_self _).trans (hcoord.le.trans (hd.trans_eq (mul_comm _ _)))) a.property
  refine ⟨by exact_mod_cast hlo.le,by exact_mod_cast hup,z,hz,fun i => ?_⟩
  have h := (dist_le_pi_dist (location a p) (planeLift z) i.succ).trans_lt hclose
  simpa only [Real.dist_eq,lift_coordinate] using h

/-- The physical point formed by the two spatial coordinates of a site. -/
def spatialPoint (a : Spacing) (p : Site) : ℂ :=
  ⟨location a p 1,location a p 2⟩

theorem slab_spatial {a : Spacing} {w : ℕ} {K : Set ℂ} {d : ℝ} {p : Site}
    (hp : p ∈ slab a w K d) : spatialPoint a p ∈ thickening (2*d) K := by
  obtain ⟨_,_,z,hz,hclose⟩ := hp
  have h₁ : |location a p 1-z.re| < d := hclose 0
  have h₂ : |location a p 2-z.im| < d := hclose 1
  refine mem_thickening_iff.mpr ⟨z,hz,?_⟩
  rw [dist_eq_norm]
  refine (Complex.norm_le_abs_re_add_abs_im (spatialPoint a p-z)).trans_lt ?_
  rw [Complex.sub_re,Complex.sub_im]
  change |location a p 1-z.re|+|location a p 2-z.im| < 2*d
  linarith only [h₁,h₂]

/-- A strict spatial separator can be oriented along either sign of
either coordinate. The time height places no restriction on this test. -/
theorem slab_halfspace {K : Set ℂ} {a : Spacing} {w : ℕ} {d e c s : ℝ}
    (i : Fin 2) (hs : |s| = 1) (hd : d ≤ e)
    (hK : ∀ z ∈ K, s*spaceCoordinate i z ≤ c-e) :
    slab a w K d ⊆ {p | s*location a p i.succ < c} := by
  intro p hp
  obtain ⟨_,_,z,hz,hclose⟩ := hp
  have hh := hclose i
  have he : s*(location a p i.succ-spaceCoordinate i z) < d := by
    refine (le_abs_self _).trans_lt ?_
    rwa [abs_mul,hs,one_mul]
  change s*location a p i.succ < c
  linarith only [he,hd,hK z hz]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Sheet.Height
end
