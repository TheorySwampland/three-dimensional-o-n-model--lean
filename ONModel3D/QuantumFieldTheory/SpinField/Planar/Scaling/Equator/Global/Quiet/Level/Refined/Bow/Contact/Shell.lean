module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Contact.Base
import Mathlib.Tactic.Linarith

/-! The full circles bounding the orbit are added as polar
supports. Each moving centre is separated from both by its distance
to the pole. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Contact

open Real Set Metric
open Bow.Fan (Data offset size post)
open Latitude (widths)
open scoped Classical

def large (θ d r : ℝ) : Mark := (0,Fan.size θ d r+offset θ d r)
def small (θ d r : ℝ) : Mark := (0,Fan.size θ d r-offset θ d r)
def shell (θ d r b u : ℝ) :=
  insert (large θ d r) (insert (small θ d r) (base θ d r b u))

variable {θ d r u β w l : ℝ}

theorem large_good (h : Data θ d r) : Good (large θ d r) := by
  simp only [large,Good,norm_zero]
  exact ⟨zero_le_one,by linarith only [h.range.1,h.offset_bounds.1],
    by linarith only [h.range.2,h.offset_bounds.2]⟩

theorem small_good (h : Data θ d r) : Good (small θ d r) := by
  simp only [small,Good,norm_zero]
  exact ⟨zero_le_one,by linarith only [h.range.1,h.offset_bounds.2],
    by linarith only [h.range.2,h.offset_bounds.1]⟩

namespace Panel

theorem pole (p : Panel θ d u β w l) (hr : r ∈ widths) (b ρ : ℝ) :
    ∀ i ∈ base θ d r b u, Split w (0,ρ) i := by
  have h := p.scene.view hr
  intro i hi
  apply Split.by_center
  simp only [base,Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with rfl|rfl|rfl <;>
    simp only [capMark,dist_zero_left,h.norm] <;>
    linarith only [p.separate hr,pow_pos p.pos 3]

theorem shell_set (p : Panel θ d u β w l) (hr : r ∈ widths) (b : ℝ) :
    Basis w 5 (shell θ d r b u) := by
  have h := p.scene.view hr
  have hh := (p.base_set hr b).add (small_good h) (p.pole hr b _)
  refine hh.add (large_good h) ?_
  intro i hi
  rcases Finset.mem_insert.mp hi with rfl|hi
  · apply Split.symm
    apply Split.by_size
    dsimp only [small,large]
    linarith only [p.separate hr,pow_pos p.pos 3]
  exact p.pole hr b _ i hi

theorem line_base (p : Panel θ d u β w l) (hr : r ∈ widths) (b ρ γ : ℝ)
    (h : γ ≤ offset θ d r - w^3) (hu : u ≤ π/2) :
    ∀ i ∈ base θ d r b u, Split w (γ • Fan.unit b,ρ) i := by
  intro i hi
  apply Split.symm
  apply Split.by_center
  simp only [base,Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with rfl|rfl|rfl
  · exact (aside p hr hu).1
  · exact (aside p hr hu).2
  simp only [capMark,post,Fan.dist_line]
  exact (show w^3 ≤ offset θ d r - γ by linarith only [h]).trans (le_abs_self _)

end Panel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Contact
end
