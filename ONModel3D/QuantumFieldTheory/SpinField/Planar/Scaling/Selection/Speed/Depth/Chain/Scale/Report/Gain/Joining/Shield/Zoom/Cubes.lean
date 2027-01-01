module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom.Interior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Branch.Cubes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! A concrete family of odd-width grids for the occupied-register
bound. The selected grid cells may extend beyond the live chart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom

open Finset
open scoped Classical
open Frontier.Letter.Physical (daughter below below_self below_closed indexDecidable stopDecidable)
open Frontier.Letter.Physical.TreeLaw (live first_live child_live nodeDecidable)
attribute [local instance 2000] indexDecidable stopDecidable nodeDecidable

variable {m r j l : ℕ} {L : Experiment.Layout m} {A : Finset L.Index}
    {i u : ↥L.nodes} {d : ↥(box m)}

open Shield.Lattice (Space axis_dist lattice_gap Regular)
open Stress.Fixed.Construction.Mesh.Root.Block (width index)
open Frontier.Letter (Register Placement Mesh Cubes)
variable {M : Type} {P : Register Site} {π : Placement P M}
    {w : ℕ → ℝ} {W : ℕ → Finset Site} {b s : ℝ}

def grid (W : Finset Site) (s b : ℝ) (hs : 0 < s) (hb : 2 ≤ b) : Mesh Site where
  cells := W
  center := Shield.Lattice.axis s
  unit := s/4
  radius := b*s
  positive := by positivity
  nonneg := by positivity
  spaced := by
    intro x _ y _ hd
    rw [axis_dist hs] at hd
    by_contra hn
    linarith only [hd,hs,mul_le_mul_of_nonneg_left (lattice_gap hn) hs.le]

def capacity (b : ℝ) := ⌈(2*(1+b*4))^3⌉₊

theorem enough (W : Finset Site) (hs : 0 < s) (hb : 2 ≤ b) :
    (grid W s b hs hb).Capacity (capacity b) := by
  change (2*(1+b*s/(s/4)))^3 ≤ _
  rw [show b*s/(s/4) = b*4 by field_simp]
  exact Nat.le_ceil _

def cubes (hm : 0 < m) (hr : 0 < r) (hl : Regular L)
    (ht : ∀ j, P.stops j = targets A j)
    (hp : ∀ j x, P.parent j x = index 0 m x)
    (hw : ∀ j, 0 < w j) (hg : ∀ j, w (j+1) = w j * width m) (hb : 2 ≤ b)
    (hc : ∀ j, needed A r j ⊆ W j)
    (hs : ∀ j x, dist (π.pos x) (Shield.Lattice.axis (w j) (π.cell j x)) ≤ w j/2) :
    Cubes π (needed A r) (capacity b) where
  grid j := grid (W j) (w j) b (hw j) hb
  radius j := w j/2
  scale := w
  positive := hw
  grows j := by
    rw [hg,mul_comm]
    exact mul_le_mul_of_nonneg_left (show 2 ≤ (width m:ℝ) by exact_mod_cast (show 2 ≤ width m by unfold width; omega)) (hw j).le
  size j := enough _ (hw j) hb
  thick j := by
    change w j + w j/2 ≤ b*w j
    linarith only [mul_le_mul_of_nonneg_right hb (hw j).le,hw j]
  covers j _ h := hc j h
  inside := hs
  spacing := by
    intro j x y he
    change _ ≤ dist (Shield.Lattice.axis (w j) x) (Shield.Lattice.axis (w j) y)
    rw [axis_dist (hw j)]
    linarith only [mul_le_mul_of_nonneg_left (lattice_gap he) (hw j).le]
  top := finished A r
  support := by
    intro j x hx hn
    rw [ht] at hn
    obtain ⟨d,hd,he,hp'⟩ := parent_needed hl hx hn
    rw [hp]
    refine ⟨hp',?_⟩
    change dist (Shield.Lattice.axis (w j) x) (Shield.Lattice.axis (w (j+1)) _)
      + w j/2 + w j ≤ w (j+1)/2
    rw [hg]
    exact (congrArg (fun u => dist (Shield.Lattice.axis (w j) u)
      (Shield.Lattice.axis (w j*width m) (index 0 m x)) + w j/2 + w j) he).trans_le
        (strictly_inside hm hr (hw j) hd _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom
end
